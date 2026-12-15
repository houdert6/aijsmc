const WebSocket = require('ws');
const fs = require('fs');
const vm = require('vm');
const { spawn } = require('child_process');

const disableVersionCheck = process.argv.includes('--novercheck');
const SERVER_VERSION = '2.0.0';

const portArg = process.argv.filter(v => v.startsWith("--port:"))[0];
const port = parseInt((portArg ?? ':25565').split(':')[1]);
console.log(port);

// Optional logfile flag: --anomaly-log (defaults to mysterious_door.log) or --anomaly-log:path/to/file.log
const anomalyLogArg = process.argv.find(v => v === '--anomaly-log' || v.startsWith('--anomaly-log:'));
const anomalyLogPath = anomalyLogArg
    ? (anomalyLogArg.startsWith('--anomaly-log:') ? (anomalyLogArg.slice('--anomaly-log:'.length) || 'mysterious_door.log') : 'mysterious_door.log')
    : null;
if (anomalyLogPath) console.log(`Mysterious Door logging enabled -> ${anomalyLogPath}`);

// Optional Spotify Client Credentials (--spotifyClientId: / --spotifyClientSecret:, --spotifyClient:<json>, or spotify_client.json)
let spotifyClientId = null;
let spotifyClientSecret = null;
(() => {
    const idArg = process.argv.find(v => v.startsWith('--spotifyClientId:'));
    const secretArg = process.argv.find(v => v.startsWith('--spotifyClientSecret:'));
    const fileArg = process.argv.find(v => v.startsWith('--spotifyClient:'));

    if (idArg && secretArg) {
        spotifyClientId = idArg.slice('--spotifyClientId:'.length).trim();
        spotifyClientSecret = secretArg.slice('--spotifyClientSecret:'.length).trim();
        if (spotifyClientId && spotifyClientSecret) {
            console.log('Spotify Client Credentials loaded from CLI arguments.');
            return;
        }
    }

    const configPath = fileArg ? fileArg.slice('--spotifyClient:'.length).trim() : (fs.existsSync('spotify_client.json') ? 'spotify_client.json' : null);
    if (configPath) {
        try {
            const parsed = JSON.parse(fs.readFileSync(configPath, 'utf8'));
            if (parsed && typeof parsed.clientId === 'string' && typeof parsed.clientSecret === 'string' && parsed.clientId.trim() && parsed.clientSecret.trim()) {
                spotifyClientId = parsed.clientId.trim();
                spotifyClientSecret = parsed.clientSecret.trim();
                console.log(`Spotify Client Credentials loaded from ${configPath}.`);
            } else {
                console.warn(`Spotify config at ${configPath} is missing clientId/clientSecret.`);
            }
        } catch (e) {
            console.warn(`Failed to load Spotify client config from ${configPath}:`, e.message);
        }
    }
})();

const wss = new WebSocket.Server({host: '0.0.0.0', port: port });

// --- SERVER WORLD STATE ---
// players: id -> {id, x, y, z, dim, username, mode, health, maxHealth, inventory: { type: count }, lastDamageTime: 0}
const players = new Map(); 
const mobs = [];
// worldBlocks: "x,y,z,dim" -> { type: string, state: object }
const worldBlocks = new Map(); 
const villagePOIs = []; // Store interesting locations {x, y, z, type}
const projectiles = []; // { id, type, x, y, z, vx, vy, vz, dim, ownerId, ownerType, damage, isCrit, life }
let lastProjectileBroadcastCount = 0;
const ARROW_GRAVITY = 135.0;
const droppedItems = []; // { id, item, count, x, y, z, vx, vy, vz, dim, pickupDelay, life }
let lastDroppedBroadcastCount = 0;
const spawners = []; // { x, y, z, dim, timer, mobType }
let hostId = null;

// Anomaly State Tracking
let hostHTMLSnapshot = null;
let hostCoreClientCode = null;
let pendingSessions = new Map(); // sessionId -> Saved Player Data
let hostSessionId = null;

// Timing & Day/Night Cycle
let prevTime = performance.now();
let worldTime = 0;
const DAY_DURATION = 600; // Seconds for a full day/night cycle

// TPS Tracking
let currentTPS = 20.0;
let ticksThisSecond = 0;
let lastTpsTime = performance.now();
let lastTickDuration = 0;

// Config
const WORLD_SIZE = 40;
const BLOCK_SIZE = 5;
const FLUID_MIN_Y = -600;

// Helper
const getKey = (x, y, z, dim) => Math.round(x) + ',' + Math.round(y) + ',' + Math.round(z) + ',' + dim;
const isFluidBlockType = (t) => t === 'water' || t === 'lava' || t === 'garden_cyan_water';

function mergeStarterInventory(inv) {
    const merged = (inv && typeof inv === 'object') ? inv : {};
    const starter = getStarterInventory();
    for (const [item, defaultCount] of Object.entries(starter)) {
        if (!(item in merged) || merged[item] === undefined) {
            merged[item] = defaultCount;
        }
    }
    return merged;
}

// Fluid Queue
const fluidQueue = new Set(); // Stores keys "x,y,z,dim" of blocks to update

function base32tohex(base32) {
    let base32chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
    let bits = "";
    let hex = "";
    for (let i = 0; i < base32.length; i++) {
        let val = base32chars.indexOf(base32.charAt(i).toUpperCase());
        if (val === -1) throw new Error("Invalid base32");
        bits += val.toString(2).padStart(5, '0');
    }
    for (let i = 0; i+4 <= bits.length; i+=4) {
        let chunk = bits.substr(i, 4);
        hex += parseInt(chunk, 2).toString(16);
    }
    return hex;
}

function getTOTP(secret, window = 0) {
    try {
        const crypto = require('crypto');
        let key = Buffer.from(base32tohex(secret), 'hex');
        let epoch = Math.floor(Date.now() / 1000);
        let time = Buffer.alloc(8);
        time.writeUInt32BE(Math.floor(epoch / 30) + window, 4);
        let hmac = crypto.createHmac('sha1', key).update(time).digest();
        let offset = hmac[hmac.length - 1] & 0xf;
        let otp = (
            ((hmac[offset] & 0x7f) << 24) |
            ((hmac[offset + 1] & 0xff) << 16) |
            ((hmac[offset + 2] & 0xff) << 8) |
            (hmac[offset + 3] & 0xff)
        ) % 1000000;
        return otp.toString().padStart(6, '0');
    } catch(e) { return null; }
}

function verifyTOTP(secret, token) {
    return getTOTP(secret, 0) === token || getTOTP(secret, -1) === token || getTOTP(secret, 1) === token;
}

function generateBase32Secret() {
    const chars = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567';
    let secret = '';
    for(let i=0; i<16; i++) secret += chars[Math.floor(Math.random() * chars.length)];
    return secret;
}

// Unbreakable blocks in Survival (nether_portal panes can be broken so Chest Desert portals can be deactivated; chest_desert_portal is unbreakable)
const UNBREAKABLE_BLOCKS = ['bedrock', 'end_frame', 'end_frame_filled', 'portal', 'chest_desert_portal', 'network_block', '2fa_block', 'wool_chest', 'dark_brick', 'piston_head', 'save_point', 'giant_chest', 'unbreakable_stone', 'mysterious_statue', 'great_hammer', 'glitch_block'];
const UNPLACEABLE_SERVER_ITEMS = new Set(['gold_nugget', 'quartz', 'blaze_rod', 'network_wand', 'hammer', 'feather', 'petal_feather', 'iron_ingot', 'iron_sword', 'iron_pickaxe', 'emerald_token', 'bow', 'arrow', 'bone', 'weakness_flask', 'jumpless_flask', 'pain_flask', 'empty_flask', 'lapis', 'void_shard', 'void_flask', 'void_compass']);

// --- ENCHANTMENT REGISTRY (SERVER) ---
const ENCHANTMENTS_SERVER = {
    sharpness:  { id: 'sharpness',  name: 'Sharpness',  maxLevel: 3, lapisCost: 2, conflicts: ['smite'] },
    smite:      { id: 'smite',      name: 'Smite',      maxLevel: 3, lapisCost: 2, conflicts: ['sharpness'] },
    efficiency: { id: 'efficiency', name: 'Efficiency', maxLevel: 3, lapisCost: 2, conflicts: [] },
    power:      { id: 'power',      name: 'Power',      maxLevel: 3, lapisCost: 2, conflicts: [] },
    punch:      { id: 'punch',      name: 'Punch',      maxLevel: 2, lapisCost: 3, conflicts: [] },
    brittle:    { id: 'brittle',    name: 'Brittle',    maxLevel: 1, lapisCost: 1, conflicts: [] }
};
const UNDEAD_MOB_TYPES_SERVER = new Set(['zombie', 'skeleton', 'parched', 'pigman', 'frostbound']);
const REGISTERED_ENCHANT_ITEMS_SERVER = {};
const ENCHANTABLE_BASE_ITEMS_SERVER = {};

function makeEnchantItemIdServer(baseItem, enchMap) {
    const parts = Object.keys(ENCHANTMENTS_SERVER)
        .filter(id => (enchMap[id] || 0) > 0)
        .map(id => `${id}_${enchMap[id]}`);
    return parts.length > 0 ? `${baseItem}__${parts.join('__')}` : baseItem;
}

function registerEnchantsServer(baseItem, acceptedEnchants) {
    const list = Array.isArray(acceptedEnchants) ? acceptedEnchants : [acceptedEnchants];
    const ordered = list.filter(Boolean);
    ENCHANTABLE_BASE_ITEMS_SERVER[baseItem] = { baseItem, accepted: ordered };
    const variants = [];

    function recurse(idx, current) {
        if (idx === ordered.length) {
            const keys = Object.keys(current);
            if (keys.length === 0) return;
            const variantId = makeEnchantItemIdServer(baseItem, current);
            const totalLevel = keys.reduce((s, k) => s + current[k], 0);
            REGISTERED_ENCHANT_ITEMS_SERVER[variantId] = {
                id: variantId,
                baseItem,
                enchants: { ...current },
                enchantCount: keys.length,
                totalLevel
            };
            if (UNPLACEABLE_SERVER_ITEMS.has(baseItem)) {
                UNPLACEABLE_SERVER_ITEMS.add(variantId);
            }
            variants.push(variantId);
            return;
        }
        const ench = ordered[idx];
        recurse(idx + 1, current);
        const hasConflict = (ench.conflicts || []).some(cid => (current[cid] || 0) > 0);
        if (!hasConflict) {
            for (let lvl = 1; lvl <= ench.maxLevel; lvl++) {
                current[ench.id] = lvl;
                recurse(idx + 1, current);
            }
            delete current[ench.id];
        }
    }

    recurse(0, {});
    return variants;
}

registerEnchantsServer('stone', ENCHANTMENTS_SERVER.brittle);
registerEnchantsServer('bedrock', ENCHANTMENTS_SERVER.brittle);
registerEnchantsServer('wood', ENCHANTMENTS_SERVER.brittle);
registerEnchantsServer('hammer', [ENCHANTMENTS_SERVER.sharpness, ENCHANTMENTS_SERVER.smite]);
registerEnchantsServer('ice_knife', [ENCHANTMENTS_SERVER.sharpness, ENCHANTMENTS_SERVER.smite]);
registerEnchantsServer('iron_sword', [ENCHANTMENTS_SERVER.sharpness, ENCHANTMENTS_SERVER.smite]);
registerEnchantsServer('void_shard', [ENCHANTMENTS_SERVER.sharpness, ENCHANTMENTS_SERVER.smite]);
registerEnchantsServer('iron_pickaxe', ENCHANTMENTS_SERVER.efficiency);
registerEnchantsServer('bow', [ENCHANTMENTS_SERVER.power, ENCHANTMENTS_SERVER.punch]);

function getBaseItemTypeServer(type) {
    return REGISTERED_ENCHANT_ITEMS_SERVER[type]?.baseItem || type;
}

function getItemEnchantsServer(type) {
    return REGISTERED_ENCHANT_ITEMS_SERVER[type]?.enchants || {};
}

function getMeleeWeaponDamageServer(weapon, targetMobType = null) {
    const base = getBaseItemTypeServer(weapon);
    const ench = getItemEnchantsServer(weapon);
    let dmg = base === 'void_shard' ? 10 : (base === 'hammer' ? 5 : (base === 'iron_sword' ? 4 : (base === 'ice_knife' ? 3 : 1)));
    if (ench.sharpness) dmg += ench.sharpness * 2;
    if (ench.smite && targetMobType && UNDEAD_MOB_TYPES_SERVER.has(targetMobType)) dmg += ench.smite * 3;
    return dmg;
}

function maybeBreakVoidShardServer(player, weapon, ws) {
    if (!player || player.mode !== 'survival') return;
    if (getBaseItemTypeServer(weapon) !== 'void_shard') return;
    if ((player.inventory[weapon] || 0) <= 0) return;
    if (Math.random() < 0.09) {
        player.inventory[weapon] = Math.max(0, player.inventory[weapon] - 1);
        if (ws) {
            ws.send(JSON.stringify({ type: 'inventory_update', inventory: player.inventory }));
            ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'Your Void Shard shattered!' }));
        }
    }
}

function findBestDepositItemServer(reqItem, heldItem, inv, isCreative) {
    if (reqItem !== 'iron_pickaxe') {
        return (isCreative || (inv[reqItem] || 0) > 0) ? reqItem : null;
    }
    if (heldItem && getBaseItemTypeServer(heldItem) === 'iron_pickaxe' && (isCreative || (inv[heldItem] || 0) > 0)) {
        return heldItem;
    }
    const candidates = ['iron_pickaxe', ...Object.keys(REGISTERED_ENCHANT_ITEMS_SERVER).filter(k => REGISTERED_ENCHANT_ITEMS_SERVER[k].baseItem === 'iron_pickaxe')];
    const available = candidates.filter(it => isCreative || (inv[it] || 0) > 0);
    if (available.length === 0) return null;
    available.sort((a, b) => {
        const ra = REGISTERED_ENCHANT_ITEMS_SERVER[a];
        const rb = REGISTERED_ENCHANT_ITEMS_SERVER[b];
        const cDiff = (ra ? ra.enchantCount : 0) - (rb ? rb.enchantCount : 0);
        if (cDiff !== 0) return cDiff;
        return (ra ? ra.totalLevel : 0) - (rb ? rb.totalLevel : 0);
    });
    return available[0];
}

function getCh5RespawnPos(player) {
    if (player && player.ch5SavePoint && typeof player.ch5SavePoint.x === 'number') {
        return { x: player.ch5SavePoint.x, y: player.ch5SavePoint.y, z: player.ch5SavePoint.z };
    }
    return { x: 0, y: 15, z: 0 };
}
const CONTAINER_BLOCKS = ['dispenser'];
const pendingRedstone = new Set();
const redstoneRegistry = new Set();
const DOOR_TYPES = new Set(['door', 'mysterious_door', 'iron_door', 'ivory_door']);
const REDSTONE_BLOCK_TYPES = new Set([
    'redstone_wire', 'redstone_block', 'button', 'lever', 'redstone_torch',
    'door', 'mysterious_door', 'iron_door', 'ivory_door', 'observer', 'pressure_plate', 'auth_plate',
    'daylight_detector', 'target_block', 'chat_detector', 'kromer_toll',
    'fluid_sensor', 'void_sensor', 'midas_plate', 'corruption_sensor',
    'redstone_lamp_amber', 'redstone_lamp_cyan', 'redstone_lamp_magenta',
    'piston', 'fluid_drainer', 'jump_pad', 'note_synth', 'physics_normalizer', 'dispenser', 'spotify_block'
]);
const REDSTONE_OUTPUT_TYPES = new Set([
    'door', 'mysterious_door', 'iron_door', 'ivory_door',
    'redstone_lamp_amber', 'redstone_lamp_cyan', 'redstone_lamp_magenta',
    'piston', 'fluid_drainer', 'jump_pad', 'note_synth', 'physics_normalizer', 'dispenser', 'spotify_block'
]);
const NOTE_NAMES = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];

// --- TRADING CONFIG ---
const TRADE_POOL = {
    buys: [ 
        { costItem: 'dirt', costCount: 12, rewardItem: 'emerald', rewardCount: 1 },
        { costItem: 'sand', costCount: 12, rewardItem: 'emerald', rewardCount: 1 },
        { costItem: 'wood', costCount: 8, rewardItem: 'emerald', rewardCount: 1 },
        { costItem: 'stone', costCount: 16, rewardItem: 'emerald', rewardCount: 1 },
        { costItem: 'cactus', costCount: 6, rewardItem: 'emerald', rewardCount: 2 },
        // --- NEW: COLD BIOME TRADES (High Value) ---
        { costItem: 'snow_block', costCount: 4, rewardItem: 'emerald', rewardCount: 1 }, 
        { costItem: 'packed_ice', costCount: 2, rewardItem: 'emerald', rewardCount: 1 } 
    ],
    sells: [ 
        // ... existing sell trades ...
        { costItem: 'emerald', costCount: 1, rewardItem: 'wood', rewardCount: 6 },
        { costItem: 'emerald', costCount: 3, rewardItem: 'obsidian', rewardCount: 2 },
        { costItem: 'emerald', costCount: 5, rewardItem: 'eye_of_ender', rewardCount: 1 },
        { costItem: 'emerald', costCount: 8, rewardItem: 'end_frame', rewardCount: 1 },
        { costItem: 'emerald', costCount: 2, rewardItem: 'end_stone', rewardCount: 4 }
    ]
};

function generateVillagerTrades() {
    const trades = [];
    // Pick 3 random Buy trades
    for(let i=0; i<3; i++) {
        trades.push(TRADE_POOL.buys[Math.floor(Math.random() * TRADE_POOL.buys.length)]);
    }
    // Pick 2 random Sell trades
    for(let i=0; i<2; i++) {
        trades.push(TRADE_POOL.sells[Math.floor(Math.random() * TRADE_POOL.sells.length)]);
    }
    return trades;
}

// --- WORLD GENERATION ---
function simpleNoise(x, z) { return Math.abs(Math.sin(x*0.1) + Math.cos(z*0.1)) * 2; }

function generateSulfurCave(dim) {
    const cx = 0;
    const cy = -105 * BLOCK_SIZE; // Directly beneath the Abyss floor
    const cz = 0;
    const radius = 15;

    for (let x = -radius; x <= radius; x++) {
        for (let y = -radius; y <= radius; y++) {
            for (let z = -radius; z <= radius; z++) {
                const dist = Math.sqrt(x*x + y*y + z*z);
                if (dist > radius) continue;
                
                const wx = cx + x * BLOCK_SIZE;
                const wy = cy + y * BLOCK_SIZE;
                const wz = cz + z * BLOCK_SIZE;
                
                if (dist > radius - 2) {
                    addBlock(wx, wy, wz, 'cinnabar', dim);
                } else if (y < -radius + 4) {
                    if (Math.random() < 0.1) addBlock(wx, wy, wz, 'potent_sulfur', dim);
                    else addBlock(wx, wy, wz, 'sulfur_block', dim);
                } else {
                    const k = getKey(wx, wy, wz, dim);
                    if (worldBlocks.has(k)) worldBlocks.delete(k);
                }
            }
        }
    }
}

function generateAbyss(dim) {
    const bottomY = -80; // Sink deep into the world
    const rawStaircase = [];
    const rawWall = [];
    for (let y = 2; y >= bottomY; y--) {
        for (let x = -20; x <= 20; x++) {
            for (let z = -20; z <= 20; z++) {
                const dist = Math.sqrt(x*x + z*z);
                if (dist > 20) continue;

                const blockX = x * BLOCK_SIZE;
                const blockY = y * BLOCK_SIZE;
                const blockZ = z * BLOCK_SIZE;

                // Massive outer cylindrical cave wall
                if (dist >= 18) {
                    if (Math.random() > 0.1) {
                        addBlock(blockX, blockY, blockZ, 'stone', dim);
                        if (y <= -35 && y >= -75) rawWall.push({ x: blockX, y: blockY, z: blockZ });
                    } else if (Math.random() > 0.95) {
                        addBlock(blockX, blockY, blockZ, 'glowstone', dim);
                    }
                } else {
                    if (y === bottomY) {
                        // Bottom floor: Safe water landing in center, lava everywhere else
                        if (dist < 5) addBlock(blockX, blockY, blockZ, 'water', dim, {level: 8});
                        else if (dist < 17) addBlock(blockX, blockY, blockZ, 'lava', dim);
                    } else if (y < -5 && y > bottomY) {
                        // Sweeping spiral staircase into the deep
                        const angle = Math.atan2(z, x);
                        const spiral = (y * 0.3) % (Math.PI * 2);
                        let diff = Math.abs(angle - spiral);
                        if (diff > Math.PI) diff = Math.PI * 2 - diff;
                        
                        if (diff < 0.6 && dist > 5) {
                            addBlock(blockX, blockY, blockZ, 'stone', dim);
                            if (y <= -15 && y >= -75) rawStaircase.push({ x: blockX, y: blockY, z: blockZ, gy: y });
                            if (Math.random() < 0.2) {
                                addBlock(blockX, blockY - BLOCK_SIZE, blockZ, 'stone', dim);
                                if (y - 1 <= -15 && y - 1 >= -75) rawStaircase.push({ x: blockX, y: blockY - BLOCK_SIZE, z: blockZ, gy: y - 1 });
                            }
                            if (Math.random() < 0.05) addBlock(blockX, blockY + BLOCK_SIZE, blockZ, 'red_mushroom', dim);
                        }
                    }
                }
            }
        }
    }

    // Filter to guaranteed inner-exposed Redstone Block candidates
    const isEmpty = (bx, by, bz) => {
        const b = worldBlocks.get(getKey(bx, by, bz, dim));
        return !b || b.type === 'air';
    };
    const groundCandidates = [];
    const ceilingCandidates = [];
    const wallCandidates = [];

    for (const p of rawStaircase) {
        const b = worldBlocks.get(getKey(p.x, p.y, p.z, dim));
        if (!b || b.type !== 'stone') continue;
        if (p.gy <= -20 && p.gy >= -75 && isEmpty(p.x, p.y + BLOCK_SIZE, p.z)) {
            groundCandidates.push(p);
        }
        if (p.gy <= -15 && p.gy >= -70 && isEmpty(p.x, p.y - BLOCK_SIZE, p.z)) {
            ceilingCandidates.push(p);
        }
    }

    const horizOffsets = [[BLOCK_SIZE, 0], [-BLOCK_SIZE, 0], [0, BLOCK_SIZE], [0, -BLOCK_SIZE]];
    for (const p of rawWall) {
        const b = worldBlocks.get(getKey(p.x, p.y, p.z, dim));
        if (!b || b.type !== 'stone') continue;
        const exposedInward = horizOffsets.some(([ox, oz]) => {
            const nx = p.x + ox, nz = p.z + oz;
            const nDist = Math.hypot(nx / BLOCK_SIZE, nz / BLOCK_SIZE);
            return nDist < 18 && isEmpty(nx, p.y, nz);
        });
        if (exposedInward) wallCandidates.push(p);
    }

    // Guarantee 4-6 exposed Redstone Blocks (at least 1 in staircase ground)
    const redstoneCount = 4 + Math.floor(Math.random() * 3);
    const usedKeys = new Set();
    const placeFromPool = (pool) => {
        while (pool.length > 0) {
            const idx = Math.floor(Math.random() * pool.length);
            const pos = pool.splice(idx, 1)[0];
            const k = getKey(pos.x, pos.y, pos.z, dim);
            if (usedKeys.has(k)) continue;
            usedKeys.add(k);
            addBlock(pos.x, pos.y, pos.z, 'redstone_block', dim);
            return true;
        }
        return false;
    };

    let placed = 0;
    if (placeFromPool(groundCandidates)) placed++;
    const allPools = [groundCandidates, ceilingCandidates, wallCandidates];
    while (placed < redstoneCount) {
        const activePools = allPools.filter(pool => pool.length > 0);
        if (activePools.length === 0) break;
        const chosenPool = activePools[Math.floor(Math.random() * activePools.length)];
        if (placeFromPool(chosenPool)) placed++;
    }

    const altarY = Math.floor(bottomY / 2) * BLOCK_SIZE;
    addBlock(0, altarY - BLOCK_SIZE, 0, 'stone', dim);
    addBlock(0, altarY, 0, 'wool_chest', dim);
}

function generateSkyIslandsServer(dim) {
    const cx = 20000;
    const cz = 20000;
    const cy = 120 * BLOCK_SIZE; 
    
    buildIslandServer(cx, cy, cz, 16, dim, true);
    buildIslandServer(cx + 40 * BLOCK_SIZE, cy + 6 * BLOCK_SIZE, cz + 10 * BLOCK_SIZE, 12, dim, false);
    buildSuspensionBridgeServer(cx + 12*BLOCK_SIZE, cy + BLOCK_SIZE, cz, cx + 30*BLOCK_SIZE, cy + 7*BLOCK_SIZE, cz + 8*BLOCK_SIZE, dim);
}

function buildIslandServer(x, y, z, r, dim, isPicnic) {
    for(let dx = -r; dx <= r; dx++) {
        for(let dy = -r; dy <= 2; dy++) {
            for(let dz = -r; dz <= r; dz++) {
                const dist = Math.sqrt(dx*dx + dy*dy + dz*dz);
                if (dist > r) continue;
                if (dy > 0 && Math.random() > 0.4) continue;
                
                const wx = x + dx*BLOCK_SIZE; const wy = y + dy*BLOCK_SIZE; const wz = z + dz*BLOCK_SIZE;
                
                if (dy === 0 || dy === 1 || dy === 2) {
                    if (isPicnic && dx > -5 && dx < 5 && dz > -5 && dz < 5) {
                        if (dy === 0) addBlock(wx, wy, wz, 'sand', dim);
                        else if (dy === 1) {
                            addBlock(wx, wy, wz, 'water', dim, {level: 8});
                            if (dx === 0 && dz === 0) addBlock(wx, wy+BLOCK_SIZE, wz, 'lily_pad', dim, { isSkyLift: true });
                            else if (Math.random() < 0.15) addBlock(wx, wy+BLOCK_SIZE, wz, 'lily_pad', dim);
                        }
                    } else {
                        if (!worldBlocks.has(getKey(wx, wy, wz, dim))) {
                            addBlock(wx, wy, wz, 'grass', dim);
                            if (Math.random() < 0.08) addBlock(wx, wy+BLOCK_SIZE, wz, Math.random() > 0.5 ? 'flower_pink' : 'flower_white', dim);
                            else if (Math.random() < 0.02 && dist > 5) buildCustomTreeServer(wx, wy+BLOCK_SIZE, wz, dim, Math.random() > 0.4 ? 'cherry_leaves' : 'leaves');
                        }
                    }
                } else if (dy === -1 || dy === -2) { addBlock(wx, wy, wz, 'dirt', dim); } 
                else { addBlock(wx, wy, wz, 'stone', dim); }
                
                if (dy === -Math.floor(r) && Math.random() < 0.15) {
                    const len = Math.floor(Math.random() * 6) + 2;
                    for(let v = 1; v <= len; v++) addBlock(wx, wy - v*BLOCK_SIZE, wz, 'vine', dim);
                }
            }
        }
    }
    if (isPicnic) {
        for(let cx = 6; cx <= 9; cx++) {
            for(let cz = 6; cz <= 9; cz++) { addBlock(x + cx*BLOCK_SIZE, y + BLOCK_SIZE, z + cz*BLOCK_SIZE, 'red_carpet', dim); }
        }
        addBlock(x - 6*BLOCK_SIZE, y + BLOCK_SIZE, z, 'wood', dim);
        addBlock(x - 6*BLOCK_SIZE, y + 2*BLOCK_SIZE, z, 'wood', dim);
        addBlock(x - 6*BLOCK_SIZE, y + 3*BLOCK_SIZE, z, 'wood', dim);
        addBlock(x - 5*BLOCK_SIZE, y + 2*BLOCK_SIZE, z, 'void_sign', dim, { text: "The Void Sea\nI am here\n-Tork" });
        buildCustomTreeServer(x - 6*BLOCK_SIZE, y + 4*BLOCK_SIZE, z, dim, 'cherry_leaves', 3);
        
        spawnMob('tork', x - 4*BLOCK_SIZE, y + 1.5*BLOCK_SIZE, z, dim);
    }
}

function generateFrostedTaigaServer(dim) {
    const offset = -300;
    const size = 180;
    
    // Phase 1: Solid Terrain
    for (let x = 0; x < size; x++) {
        for (let z = -size/2; z < size/2; z++) {
            const worldX = (x + offset) * BLOCK_SIZE;
            const worldZ = z * BLOCK_SIZE;

            const h = Math.sin(x * 0.05) * 2 + Math.cos(z * 0.05) * 2;
            const yHeight = Math.floor(h);

            addBlock(worldX, yHeight * BLOCK_SIZE, worldZ, 'snow_block', dim);
            addBlock(worldX, (yHeight - 1) * BLOCK_SIZE, worldZ, 'dirt', dim);
            
            for (let dy = yHeight - 2; dy >= -20; dy--) {
                addBlock(worldX, dy * BLOCK_SIZE, worldZ, 'stone', dim);
            }
            addBlock(worldX, -21 * BLOCK_SIZE, worldZ, 'obsidian', dim);
        }
    }
    
    // Phase 2: Procedural Cave Carvers (Worms)
    const numWorms = 40; 
    for(let w = 0; w < numWorms; w++) {
        let cx = (Math.random() * size + offset) * BLOCK_SIZE;
        let cz = (Math.random() * size - size/2) * BLOCK_SIZE;
        let cy = (Math.random() * 15 - 5) * BLOCK_SIZE; 
        
        let yaw = Math.random() * Math.PI * 2;
        let pitch = (Math.random() - 0.5) * 0.8;
        let radius = 1.5 + Math.random() * 2.5; 
        const length = 40 + Math.random() * 80; 
        
        for(let i = 0; i < length; i++) {
            const rInt = Math.ceil(radius);
            for(let dx = -rInt; dx <= rInt; dx++) {
                for(let dy = -rInt; dy <= rInt; dy++) {
                    for(let dz = -rInt; dz <= rInt; dz++) {
                        if (dx*dx + dy*dy + dz*dz <= radius*radius) {
                            const bx = Math.round((cx + dx*BLOCK_SIZE)/BLOCK_SIZE)*BLOCK_SIZE;
                            const by = Math.round((cy + dy*BLOCK_SIZE)/BLOCK_SIZE)*BLOCK_SIZE;
                            const bz = Math.round((cz + dz*BLOCK_SIZE)/BLOCK_SIZE)*BLOCK_SIZE;
                            
                            const k = getKey(bx, by, bz, dim);
                            if (worldBlocks.has(k)) {
                                const b = worldBlocks.get(k);
                                if (b.type !== 'obsidian') worldBlocks.delete(k);
                            }
                        }
                    }
                }
            }
            
            cx += Math.cos(yaw) * Math.cos(pitch) * BLOCK_SIZE;
            cy += Math.sin(pitch) * BLOCK_SIZE;
            cz += Math.sin(yaw) * Math.cos(pitch) * BLOCK_SIZE;
            
            yaw += (Math.random() - 0.5) * 0.8;
            pitch += (Math.random() - 0.5) * 0.6;
            if (pitch > 0.8) pitch = 0.8;
            if (pitch < -0.9) pitch = -0.9; 
            
            radius += (Math.random() - 0.5) * 0.5;
            if (radius < 1.5) radius = 1.5;
            if (radius > 4.5) radius = 4.5;
        }
    }
    
    // Phase 3: Surface Trees & Shrines
    for (let x = 0; x < size; x++) {
        for (let z = -size/2; z < size/2; z++) {
            const worldX = (x + offset) * BLOCK_SIZE;
            const worldZ = z * BLOCK_SIZE;
            const h = Math.sin(x * 0.05) * 2 + Math.cos(z * 0.05) * 2;
            const yHeight = Math.floor(h);

            const k = getKey(worldX, yHeight * BLOCK_SIZE, worldZ, dim);
            if (worldBlocks.has(k) && Math.random() > 0.96) {
                buildTaigaTreeServer(worldX, (yHeight + 1) * BLOCK_SIZE, worldZ, dim);
            }
            
            if (Math.random() < 0.0003) {
                const shrineY = (-15 + Math.floor(Math.random() * 10)) * BLOCK_SIZE;
                buildIceShrineServer(worldX, shrineY, worldZ, dim);
            }
            
            for (let dy = yHeight - 2; dy >= -20; dy--) {
                const k = getKey(worldX, dy * BLOCK_SIZE, worldZ, dim);
                const b = worldBlocks.get(k);
                if (b && b.type === 'stone') {
                    const upK = getKey(worldX, (dy+1)*BLOCK_SIZE, worldZ, dim);
                    const upM = worldBlocks.get(upK);
                    const isExposed = !upM || upM.type === 'air';
                    const chance = isExposed ? 0.08 : 0.005;
                    if (Math.random() < chance) {
                        worldBlocks.delete(k);
                        addBlock(worldX, dy * BLOCK_SIZE, worldZ, 'ice_shard', dim);
                    }
                }
            }
        }
    }
}

function buildIceShrineServer(x, y, z, dim) {
    for (let dx = -3; dx <= 3; dx++) {
        for (let dy = -1; dy <= 4; dy++) {
            for (let dz = -3; dz <= 3; dz++) {
                const wx = x + dx * BLOCK_SIZE; 
                const wy = y + dy * BLOCK_SIZE; 
                const wz = z + dz * BLOCK_SIZE;
                
                const k = getKey(wx, wy, wz, dim);
                if (worldBlocks.has(k)) worldBlocks.delete(k);
                
                if (Math.abs(dx) < 3 && Math.abs(dz) < 3 && dy > -1 && dy < 4) continue; 
                const isCorner = Math.abs(dx) === 3 && Math.abs(dz) === 3;
                addBlock(wx, wy, wz, isCorner ? 'packed_ice' : 'cobblestone', dim);
            }
        }
    }
    addBlock(x, y, z, 'frozen_chest', dim);
    addBlock(x, y, z + 2*BLOCK_SIZE, 'spawner', dim, { type: 'frostbound' });
    spawners.push({ x: x, y: y, z: z + 2*BLOCK_SIZE, dim: dim, timer: 0, mobType: 'frostbound' });
    if (Math.random() > 0.5) addBlock(x - 2*BLOCK_SIZE, y + 2*BLOCK_SIZE, z, 'lantern', dim);
}

function buildTaigaTreeServer(x, y, z, dim) {
    const height = 5 + Math.floor(Math.random() * 3);
    for(let i=0; i<height; i++) addBlock(x, y + i*BLOCK_SIZE, z, 'wood', dim);
    
    for(let ly = 1; ly < height + 2; ly++) {
        const radius = Math.max(0, Math.floor((height - ly) / 2) + 1);
        if (radius === 0 && ly < height + 1) continue;
        for(let lx = -radius; lx <= radius; lx++) {
            for(let lz = -radius; lz <= radius; lz++) {
                if (lx === 0 && lz === 0 && ly < height) continue; 
                if (Math.abs(lx) === radius && Math.abs(lz) === radius && radius > 1 && Math.random() > 0.5) continue; 
                addBlock(x + lx*BLOCK_SIZE, y + ly*BLOCK_SIZE, z + lz*BLOCK_SIZE, 'leaves', dim);
            }
        }
    }
}

function buildCustomTreeServer(x, y, z, dim, leafType, radius=2) {
    for(let i=0; i<4; i++) addBlock(x, y + (i*BLOCK_SIZE), z, 'wood', dim);
    const topY = y + (4*BLOCK_SIZE);
    for(let lx=-radius; lx<=radius; lx++) {
        for(let lz=-radius; lz<=radius; lz++) {
            for(let ly=0; ly<=1; ly++) {
                if(Math.abs(lx)===radius && Math.abs(lz)===radius) continue; 
                if(lx===0 && lz===0 && ly===0) continue;
                addBlock(x + (lx*BLOCK_SIZE), topY + (ly*BLOCK_SIZE), z + (lz*BLOCK_SIZE), leafType, dim);
            }
        }
    }
    addBlock(x, topY + (2*BLOCK_SIZE), z, leafType, dim);
}

function buildSuspensionBridgeServer(x1, y1, z1, x2, y2, z2, dim) {
    const dx = x2 - x1; const dy = y2 - y1; const dz = z2 - z1;
    const dist = Math.sqrt(dx*dx + dz*dz); 
    const steps = Math.floor(dist / BLOCK_SIZE);
    
    for (let i = 0; i <= steps; i++) {
        const t = i / steps;
        const px = Math.round((x1 + dx * t) / BLOCK_SIZE) * BLOCK_SIZE;
        const pz = Math.round((z1 + dz * t) / BLOCK_SIZE) * BLOCK_SIZE;
        const droop = Math.sin(t * Math.PI) * 3 * BLOCK_SIZE;
        const py = Math.round((y1 + dy * t - droop) / BLOCK_SIZE) * BLOCK_SIZE;
        
        const pathBlock = i % 2 === 0 ? 'wooden_slab' : 'wood';
        addBlock(px, py, pz, pathBlock, dim);
        addBlock(px + BLOCK_SIZE, py, pz, pathBlock, dim);
        addBlock(px - BLOCK_SIZE, py, pz, pathBlock, dim);
        
        if (i % 3 === 0) {
            addBlock(px + 2*BLOCK_SIZE, py + BLOCK_SIZE, pz, 'fence', dim);
            addBlock(px - 2*BLOCK_SIZE, py + BLOCK_SIZE, pz, 'fence', dim);
            if (Math.random() < 0.4) addBlock(px + 2*BLOCK_SIZE, py + 2*BLOCK_SIZE, pz, 'lantern', dim);
        }
        if (Math.random() < 0.25) {
            const len = Math.floor(Math.random() * 4) + 1;
            for (let c = 1; c <= len; c++) addBlock(px + BLOCK_SIZE, py - c*BLOCK_SIZE, pz, Math.random() > 0.5 ? 'chain' : 'vine', dim);
            if (Math.random() < 0.3) addBlock(px + BLOCK_SIZE, py - (len+1)*BLOCK_SIZE, pz, 'lantern', dim);
        }
    }
}

function generateOverworld() {
    for (let x = -WORLD_SIZE/2; x < WORLD_SIZE/2; x++) {
        for (let z = -WORLD_SIZE/2; z < WORLD_SIZE/2; z++) {
            const distToCenter = Math.sqrt(x*x + z*z);
            if (distToCenter < 7) continue; // Punch a massive hole in the center of the map

            const xp = x * BLOCK_SIZE;
            const zp = z * BLOCK_SIZE;
            const yHeight = Math.floor(simpleNoise(x, z));
            addBlock(xp, yHeight * BLOCK_SIZE, zp, 'grass', 'overworld');
            for(let d=1; d<=2; d++) addBlock(xp, (yHeight - d) * BLOCK_SIZE, zp, 'dirt', 'overworld');
            
            if (x > -10 && x < 10 && z > -10 && z < 10) { 
                if (Math.random() > 0.96) createTree(xp, (yHeight + 1) * BLOCK_SIZE, zp, 'overworld');
            }

            if (Math.random() < 0.02) {
                const type = Math.random() > 0.6 ? 'zombie' : 'villager';
                spawnMob(type, xp, (yHeight + 2) * BLOCK_SIZE, zp, 'overworld');
            }
        }
    }
    generateAbyss('overworld');
    generateSulfurCave('overworld');
    generateDesert();
    generateLake('overworld');
    generateIceSpikesBiome();
}

function generateDesert() {
    const offset = 30; 
    const size = 60;
    for (let x = 0; x < size; x++) {
        for (let z = -size/2; z < size/2; z++) {
            const worldX = (x + offset) * BLOCK_SIZE;
            const worldZ = z * BLOCK_SIZE;
            const h = Math.sin(x * 0.1) * 1.5 + Math.cos(z * 0.1) * 1.5;
            const yHeight = Math.floor(h);
            addBlock(worldX, yHeight * BLOCK_SIZE, worldZ, 'sand', 'overworld');
            addBlock(worldX, (yHeight - 1) * BLOCK_SIZE, worldZ, 'sand', 'overworld');
            addBlock(worldX, (yHeight - 2) * BLOCK_SIZE, worldZ, 'stone', 'overworld');
            if (Math.random() > 0.99) {
                const ch = Math.floor(Math.random() * 2) + 2; 
                for(let cy=1; cy<=ch; cy++) addBlock(worldX, (yHeight + cy) * BLOCK_SIZE, worldZ, 'cactus', 'overworld');
            }
        }
    }
    generateVillage((offset + size/2) * BLOCK_SIZE, 0 * BLOCK_SIZE);
}

function generateIgloo(cx, cy, cz, dim) {
    // Dome
    for(let dx=-2; dx<=2; dx++) {
        for(let dz=-2; dz<=2; dz++) {
            for(let dy=0; dy<=3; dy++) {
                const wx = cx + dx*BLOCK_SIZE; const wy = cy + dy*BLOCK_SIZE; const wz = cz + dz*BLOCK_SIZE;
                if (dy === 3 && (Math.abs(dx)===2 || Math.abs(dz)===2)) continue;
                if (dy > 0 && dy < 3 && Math.abs(dx) < 2 && Math.abs(dz) < 2) continue;
                if (dy > 0 && dy < 3 && dx === 2 && dz === 0) continue; 
                
                const k = getKey(wx, wy, wz, dim);
                if (worldBlocks.has(k)) worldBlocks.delete(k);
                addBlock(wx, wy, wz, 'snow_block', dim);
            }
        }
    }

    // Shaft
    for(let dy=0; dy>=-12; dy--) {
        const wy = cy + dy*BLOCK_SIZE;
        const k = getKey(cx, wy, cz, dim);
        if (worldBlocks.has(k)) worldBlocks.delete(k);
    }

    // Permafrost Labyrinth Generation
    const by = cy - 12*BLOCK_SIZE;
    const mazeSize = 15;
    const grid = [];
    for(let x=0; x<mazeSize; x++) { grid[x] = []; for(let z=0; z<mazeSize; z++) grid[x][z] = 1; }
    
    const stack = [[7, 7]]; grid[7][7] = 0; // Shaft landing at center
    grid[7][6] = 0; stack.push([7, 6]); // Force a path out of the landing
    while(stack.length > 0) {
        const [mx, mz] = stack[stack.length - 1];
        const dirs = [[0,-2],[0,2],[-2,0],[2,0]].sort(() => Math.random()-0.5);
        let carved = false;
        for(let d of dirs) {
            const nx = mx + d[0]; const nz = mz + d[1];
            if(nx>0 && nx<mazeSize-1 && nz>0 && nz<mazeSize-1 && grid[nx][nz] === 1) {
                grid[mx + d[0]/2][mz + d[1]/2] = 0; 
                grid[nx][nz] = 0;
                stack.push([nx, nz]); carved = true; break;
            }
        }
        if(!carved) stack.pop();
    }

    // Pick one guaranteed dead-end (or farthest open tile) for the singular Enchanting Table
    const deadEnds = [];
    const openTiles = [];
    for (let x = 0; x < mazeSize; x++) {
        for (let z = 0; z < mazeSize; z++) {
            if (grid[x][z] !== 0 || (x === 7 && (z === 7 || z === 6))) continue;
            let n = 0;
            if (x > 0) n += grid[x - 1][z];
            if (x < mazeSize - 1) n += grid[x + 1][z];
            if (z > 0) n += grid[x][z - 1];
            if (z < mazeSize - 1) n += grid[x][z + 1];
            const entry = { x, z, d: Math.hypot(x - 7, z - 7) };
            openTiles.push(entry);
            if (n >= 3) deadEnds.push(entry);
        }
    }
    const enchantPool = deadEnds.length > 0 ? deadEnds : openTiles;
    enchantPool.sort((a, b) => b.d - a.d);
    const enchantCell = enchantPool[0] || { x: 7, z: 5 };

    // Build Maze
    for(let x=0; x<mazeSize; x++) {
        for(let z=0; z<mazeSize; z++) {
            const wx = cx + (x - 7) * BLOCK_SIZE;
            const wz = cz + (z - 7) * BLOCK_SIZE;
            
            for(let dy=0; dy<=3; dy++) {
                const k = getKey(wx, by + dy*BLOCK_SIZE, wz, dim);
                if (worldBlocks.has(k)) worldBlocks.delete(k);
            }

            if (x === 7 && z === 7) addBlock(wx, by - BLOCK_SIZE, wz, '2fa_block', dim);
            else addBlock(wx, by - BLOCK_SIZE, wz, 'snow_block', dim);
            addBlock(wx, by + 4*BLOCK_SIZE, wz, 'stone', dim);

            if (grid[x][z] === 1) {
                for(let dy=0; dy<=3; dy++) addBlock(wx, by + dy*BLOCK_SIZE, wz, 'packed_ice', dim);
            } else {
                if (x === 7 && z === 7) {
                    addBlock(wx, by, wz, 'water', dim, {level: 8});
                } else if (x === 7 && z === 6) {
                    addBlock(wx, by, wz, 'mysterious_door', dim, { open: false });
                } else if (x === enchantCell.x && z === enchantCell.z) {
                    addBlock(wx, by, wz, 'enchanting_table', dim);
                } else {
                    let neighbors = 0;
                    if(x>0) neighbors += grid[x-1][z];
                    if(x<mazeSize-1) neighbors += grid[x+1][z];
                    if(z>0) neighbors += grid[x][z-1];
                    if(z<mazeSize-1) neighbors += grid[x][z+1];
                    
                    if (neighbors >= 3) {
                        if (Math.random() < 0.4) {
                            addBlock(wx, by, wz, 'frozen_chest', dim);
                        } else if (Math.random() < 0.5) {
                            spawnMob('frostbound', wx, by, wz, dim);
                        }
                    } else if (Math.random() < 0.05) {
                        spawnMob('frostbound', wx, by, wz, dim);
                    }
                }
            }
        }
    }
}

function generateIceSpikesBiome() {
    const offset = -100; // Moved further away (was -40)
    const size = 60;
    let iglooGenerated = false;
    
    for (let x = 0; x < size; x++) {
        for (let z = -size/2; z < size/2; z++) {
            const worldX = (x + offset) * BLOCK_SIZE;
            const worldZ = z * BLOCK_SIZE;
            
            // Smoother, flatter terrain for ice plains
            const h = Math.abs(Math.sin(x * 0.05) + Math.cos(z * 0.05)); 
            const yHeight = Math.floor(h);

            // Ground: Snow Block on top, Dirt below
            addBlock(worldX, yHeight * BLOCK_SIZE, worldZ, 'snow_block', 'overworld');
            addBlock(worldX, (yHeight - 1) * BLOCK_SIZE, worldZ, 'dirt', 'overworld');
            addBlock(worldX, (yHeight - 2) * BLOCK_SIZE, worldZ, 'stone', 'overworld');

            // Ice Spikes & Igloo Generation
            if (Math.random() > 0.985) {
                if (!iglooGenerated && Math.random() > 0.8) {
                    generateIgloo(worldX, yHeight * BLOCK_SIZE, worldZ, 'overworld');
                    iglooGenerated = true;
                } else {
                const height = 10 + Math.floor(Math.random() * 15); // Tall spikes
                const isThick = Math.random() > 0.7; // 30% chance for thick spike

                for (let i = 1; i <= height; i++) {
                    const py = (yHeight + i) * BLOCK_SIZE;
                    
                    // Thin Spike
                    addBlock(worldX, py, worldZ, 'packed_ice', 'overworld');
                    
                    // Thick Spike Base (Tapers off near top)
                    if (isThick && i < height * 0.7) {
                        addBlock(worldX + BLOCK_SIZE, py, worldZ, 'packed_ice', 'overworld');
                        addBlock(worldX, py, worldZ + BLOCK_SIZE, 'packed_ice', 'overworld');
                        addBlock(worldX + BLOCK_SIZE, py, worldZ + BLOCK_SIZE, 'packed_ice', 'overworld');
                        }
                    }
                }
            }
        }
    }
}

// --- RANDOMIZED VILLAGE GENERATION ---
function generateVillage(cx, cz) {
    const dim = 'overworld';
    const villageY = 2 * BLOCK_SIZE; 
    
    // REDUCED Street Length to ensure it stays inside the generated Desert biome
    const streetLength = 25;
    
    for(let z = -streetLength; z <= streetLength; z+=BLOCK_SIZE) {
        for(let x = -5; x <= 5; x+=BLOCK_SIZE) {
             addBlock(cx + x, villageY, cz + z, 'stone', dim);
        }
    }
    
    const step = 20; 
    // Constrain loop to new street length
    let farmGenerated = false;
    for(let z = -streetLength + 10; z <= streetLength - 10; z += step) {
        // Left Side
        if (Math.random() > 0.3 || !farmGenerated) { 
            const type = (Math.random() > 0.7 || !farmGenerated) ? 'farm' : 'house'; 
            if (type === 'farm') farmGenerated = true; 
            const px = cx - 15 * BLOCK_SIZE;
            const pz = cz + z * BLOCK_SIZE;
            
            if (type === 'house') {
                buildHouse(px, villageY + BLOCK_SIZE, pz, dim);
                villagePOIs.push({ x: px, y: villageY + BLOCK_SIZE, z: pz, type: 'house' });
            } else {
                buildFarm(px - 10*BLOCK_SIZE, villageY, pz, dim);
                villagePOIs.push({ x: px, y: villageY + BLOCK_SIZE, z: pz, type: 'farm' });
            }
        }

        // Right Side
        if (Math.random() > 0.3) {
            const type = Math.random() > 0.7 ? 'farm' : 'house';
            const px = cx + 15 * BLOCK_SIZE;
            const pz = cz + z * BLOCK_SIZE;
            
            if (type === 'house') {
                buildHouse(px, villageY + BLOCK_SIZE, pz, dim);
                villagePOIs.push({ x: px, y: villageY + BLOCK_SIZE, z: pz, type: 'house' });
            } else {
                buildFarm(px + 10*BLOCK_SIZE, villageY, pz, dim);
                villagePOIs.push({ x: px, y: villageY + BLOCK_SIZE, z: pz, type: 'farm' });
            }
        }
    }
    
    // Secret Pedestals for the Market Quest (Placed after buildings to prevent overwriting)
    addBlock(cx + 15, villageY, cz + 15, 'snow_block', dim);
    addBlock(cx - 15, villageY, cz + 15, 'netherrack', dim);
    addBlock(cx, villageY, cz - 15, 'obsidian', dim);

    // Secret Radio Chest exactly under the village center
    addBlock(cx, villageY - BLOCK_SIZE, cz, 'radio_chest', dim);

    // Radio Antenna Indicator
    addBlock(cx, villageY + BLOCK_SIZE, cz, 'fence', dim);
    addBlock(cx, villageY + 2*BLOCK_SIZE, cz, 'fence', dim);
    addBlock(cx, villageY + 3*BLOCK_SIZE, cz, 'lantern', dim);

    // Spawn villagers closer to center
    const count = 5 + Math.floor(Math.random() * 8);
    global.villageInitialCap = count;
    for(let i=0; i<count; i++) {
        // Tighter spawn radius
        const vx = cx + (Math.random() - 0.5) * 20 * BLOCK_SIZE;
        const vz = cz + (Math.random() - 0.5) * 40 * BLOCK_SIZE;
        // Handle Server vs Client spawn syntax
        if (typeof spawnMob === 'function') {
            // Client
            if (typeof isConnected !== 'undefined') {
                 // index.html version
                 spawnMob(vx, villageY + 5 * BLOCK_SIZE, vz, 'villager', dim, 'clientMob');
            } else {
                 // server.js version
                 spawnMob('villager', vx, villageY + 5 * BLOCK_SIZE, vz, dim);
            }
        }
    }
}

function buildHouse(x, y, z, dim) {
    for(let i=0; i<5; i++) {
        for(let k=0; k<5; k++) {
            const bx = x + (i-2)*BLOCK_SIZE;
            const bz = z + (k-2)*BLOCK_SIZE;
            
            // Foundation Logic
            for(let fy = y - BLOCK_SIZE; fy > -50; fy -= BLOCK_SIZE) {
                const kKey = getKey(bx, fy, bz, dim);
                if (worldBlocks.has(kKey)) break;
                addBlock(bx, fy, bz, 'stone', dim);
            }

            for(let j=0; j<4; j++) {
                const by = y + j*BLOCK_SIZE;
                if (i===0 || i===4 || k===0 || k===4 || j===0) {
                    if (j===0) addBlock(bx, by, bz, 'stone', dim);
                    else {
                        // Door Logic: Front wall (k==0), center (i==2), height 0 & 1
                        if (i===2 && k===0 && j < 2) {
                            // Default door state: closed
                            addBlock(bx, by, bz, 'door', dim, { open: false });
                            continue;
                        }
                        
                        if (j < 3 && i===2 && k===0) continue;
                        if (j===2 && (i===0 || i===4 || k===4)) { continue; }
                        addBlock(bx, by, bz, 'sand', dim);
                    }
                }
            }
            const topY = y + 4*BLOCK_SIZE;
            addBlock(bx, topY, bz, 'wood', dim);
        }
    }
}

function buildFarm(x, y, z, dim) {
    for(let i=0; i<7; i++) {
        for(let k=0; k<7; k++) {
            const bx = x + (i-3)*BLOCK_SIZE;
            const bz = z + (k-3)*BLOCK_SIZE;
            
            // Foundation Logic
            for(let fy = y - BLOCK_SIZE; fy > -50; fy -= BLOCK_SIZE) {
                const kKey = getKey(bx, fy, bz, dim);
                if (worldBlocks.has(kKey)) break;
                addBlock(bx, fy, bz, 'stone', dim);
            }

            if (i===0 || i===6 || k===0 || k===6) {
                addBlock(bx, y+BLOCK_SIZE, bz, 'wood', dim);
            } else {
                if (i===3) {
                    addBlock(bx, y, bz, 'water', dim);
                } else {
                    addBlock(bx, y, bz, 'dirt', dim);
                    addBlock(bx, y+BLOCK_SIZE, bz, 'crop', dim);
                }
            }
        }
    }
}

function generateNether() {
    const size = 40;
    const dim = 'the_nether';
    
    // Generate Terrain
    for (let x = -size; x < size; x++) {
        for (let z = -size; z < size; z++) {
            const xp = x * BLOCK_SIZE; const zp = z * BLOCK_SIZE;
            addBlock(xp, 30*BLOCK_SIZE, zp, 'bedrock', dim);
            const h = Math.floor(Math.abs(Math.sin(x*0.1) + Math.cos(z*0.1)) * 2);
            for(let y=0; y<=h; y++) {
                let type = 'netherrack';
                if (Math.random() < 0.05) type = 'quartz_ore';
                addBlock(xp, y*BLOCK_SIZE, zp, type, dim);
            }

            // Magma & Lava
            if (h < 2) {
                addBlock(xp, 2*BLOCK_SIZE, zp, 'lava', dim);
            }
            
            // Surface Magma Patches
            if (Math.random() < 0.03) {
                addBlock(xp, h*BLOCK_SIZE, zp, 'magma', dim);
            }

            if (Math.random() < 0.02) addBlock(xp, 28*BLOCK_SIZE, zp, 'glowstone', dim);
            if (h > 2 && Math.random() < 0.03) addBlock(xp, (h+1)*BLOCK_SIZE, zp, 'red_mushroom', dim);
            
            // Pigmen
            if (Math.random() < 0.01 && h > 2) {
                 spawnMob('pigman', xp, (h+1)*BLOCK_SIZE, zp, dim);
            }
        }
    }

    // Generate Blaze Citadels
    // We'll place 4 citadels at cardinal directions
    const citadelOffsets = [
        {x: 20, z: 20}, {x: -20, z: -20}, {x: 20, z: -20}, {x: -20, z: 20}
    ];

    citadelOffsets.forEach(offset => {
        generateCitadel(offset.x * BLOCK_SIZE, 10 * BLOCK_SIZE, offset.z * BLOCK_SIZE, dim);
    });
}

function generateDesertMarketServer(dim) {
    const cx = 50000;
    const cz = 50000;
    const size = 25;
    let mercatorCount = 0;
    
    const layout = [];
    for(let x=0; x<=size*2; x++) {
        layout[x] = [];
        for(let z=0; z<=size*2; z++) {
            if (x % 6 < 2 || z % 6 < 2) layout[x][z] = 1;
            else layout[x][z] = 0;
            if (layout[x][z] === 1 && Math.random() < 0.08) layout[x][z] = 0;
        }
    }

    for(let x = -size; x <= size; x++) {
        for(let z = -size; z <= size; z++) {
            const gridX = x + size;
            const gridZ = z + size;
            const isPath = layout[gridX][gridZ] === 1;
            
            const wx = cx + x * BLOCK_SIZE;
            const wz = cz + z * BLOCK_SIZE;

            addBlock(wx, 0, wz, isPath ? 'cobblestone' : 'sandstone', dim);
            addBlock(wx, -BLOCK_SIZE, wz, 'sandstone', dim);

            if (isPath) {
                if (Math.random() < 0.85) addBlock(wx, 12 * BLOCK_SIZE, wz, 'stick_roof', dim);
                if (Math.random() < 0.02) addBlock(wx, 7 * BLOCK_SIZE, wz, 'market_sign', dim);
            } else {
                let adjPath = false;
                if (gridX > 0 && layout[gridX-1][gridZ] === 1) adjPath = true;
                if (gridX < size*2 && layout[gridX+1][gridZ] === 1) adjPath = true;
                if (gridZ > 0 && layout[gridX][gridZ-1] === 1) adjPath = true;
                if (gridZ < size*2 && layout[gridX][gridZ+1] === 1) adjPath = true;

                if (adjPath) {
                    addBlock(wx, BLOCK_SIZE, wz, 'wood', dim);
                    
                    if (Math.random() < 0.25) {
                        let mobType = 'merchant';
                        if (mercatorCount < 4 && (Math.random() < 0.1 || mercatorCount === 0)) {
                            mobType = 'mercator';
                            mercatorCount++;
                        }
                        spawnMob(mobType, wx, 1.5 * BLOCK_SIZE, wz, dim);
                    } else {
                        const displays = ['market_carpet_1', 'market_carpet_2', 'wood', 'sandstone', 'leaves', 'cactus'];
                        const disp = displays[Math.floor(Math.random() * displays.length)];
                        addBlock(wx, 2 * BLOCK_SIZE, wz, disp, dim);
                    }

                    addBlock(wx, 4 * BLOCK_SIZE, wz, 'market_awning', dim);
                    for(let y = 5; y <= 14; y++) {
                        addBlock(wx, y * BLOCK_SIZE, wz, 'sandstone', dim);
                    }
                } else {
                    for(let y = 1; y <= 14; y++) {
                        addBlock(wx, y * BLOCK_SIZE, wz, 'sandstone', dim);
                    }
                }
            }
        }
    }
}

function generateDarkWorldServer() {
    const dim = 'dark_world';

    // Cyber Field Generate (80000, 80000)
    const cyX = 80000; const cyZ = 80000;
    for(let i=0; i<60; i++) {
        for(let w=-8; w<=8; w++) {
            addBlock(cyX + w*BLOCK_SIZE, 0, cyZ + i*BLOCK_SIZE, 'cyber_floor', dim);
            addBlock(cyX + w*BLOCK_SIZE, -BLOCK_SIZE, cyZ + i*BLOCK_SIZE, 'cyber_wire', dim);
        }
        if (i%10 === 0) {
            for(let h=1; h<10+Math.random()*15; h++) {
                addBlock(cyX - 20*BLOCK_SIZE, h*BLOCK_SIZE, cyZ + i*BLOCK_SIZE, 'cyber_building', dim);
                addBlock(cyX + 20*BLOCK_SIZE, h*BLOCK_SIZE, cyZ + i*BLOCK_SIZE, 'cyber_building', dim);
            }
        }
    }
    
    spawnMob('scc', cyX, 5, cyZ + 5*BLOCK_SIZE, dim);
    
    // Queen and Berdly encounter
    const q = spawnMob('queen', cyX, 5, cyZ + 25*BLOCK_SIZE, dim);
    q.queenEncounter = true;
    spawnMob('berdly', cyX + 10, 5, cyZ + 25*BLOCK_SIZE, dim);

    const length = 120; // Massive winding road
    for (let i = 0; i <= length; i++) {
        const cx = i * BLOCK_SIZE;
        const rawCz = Math.sin(i * 0.1) * 20 * BLOCK_SIZE; // Sine wave winding
        const cz = Math.round(rawCz / BLOCK_SIZE) * BLOCK_SIZE; // Fixed grid offset
        const radius = 6 + (i > length - 20 ? 15 : 0); // Widen into a massive clearing for the castle
        
        let chestPlaced = false;

        for (let dx = -radius; dx <= radius; dx++) {
            for (let dz = -radius; dz <= radius; dz++) {
                if (dx*dx + dz*dz <= radius*radius) {
                    // Ground
                    addBlock(cx + dx*BLOCK_SIZE, 0, cz + dz*BLOCK_SIZE, 'dark_grass', dim);
                    
                    // Starry Trees along the edges
                    if (i < length - 20 && Math.random() < 0.03 && dx*dx + dz*dz > (radius-2)*(radius-2)) {
                        for(let ty=1; ty<=6; ty++) addBlock(cx + dx*BLOCK_SIZE, ty*BLOCK_SIZE, cz + dz*BLOCK_SIZE, 'dark_tree_log', dim);
                        for(let ly=4; ly<=8; ly++) {
                            for(let lx=-2; lx<=2; lx++) {
                                for(let lz=-2; lz<=2; lz++) {
                                    if (Math.abs(lx)===2 && Math.abs(lz)===2) continue;
                                    addBlock(cx + (dx+lx)*BLOCK_SIZE, ly*BLOCK_SIZE, cz + (dz+lz)*BLOCK_SIZE, 'dark_tree_leaves', dim);
                                }
                            }
                        }
                    }
                    
                    // Guaranteed spaced chests along the edges
                    if (i > 0 && i % 25 === 0 && i < length - 20 && !chestPlaced) {
                        if (dx*dx + dz*dz > (radius-2)*(radius-2)) {
                            addBlock(cx + dx*BLOCK_SIZE, BLOCK_SIZE, cz + dz*BLOCK_SIZE, 'deltarune_chest', dim);
                            chestPlaced = true;
                        }
                    }
                    
                    // The Dark Castle (End of the road)
                    if (i > length - 20) {
                        // The Great Door Wall (1 block thick)
                        if (i === length - 15 && dx === 0 && Math.abs(dz) <= radius) {
                            for(let cy=1; cy<=10; cy++) {
                                const bx = cx + dx*BLOCK_SIZE; const by = cy*BLOCK_SIZE; const bz = cz + dz*BLOCK_SIZE;
                                addBlock(bx, by, bz, 'dark_brick', dim, { isGreatDoor: true });
                            }
                        }
                        
                        // Castle Walls (Perimeter only)
                        if (i >= length - 15) {
                            if (Math.abs(dz) === radius || (i === length && dx === radius)) {
                                for(let cy=1; cy<=15; cy++) {
                                    const bx = cx + dx*BLOCK_SIZE; const by = cy*BLOCK_SIZE; const bz = cz + dz*BLOCK_SIZE;
                                    addBlock(bx, by, bz, 'dark_brick', dim);
                                }
                            }
                        }
                        
                        // Ralsei outside the door
                        if (i === length - 16 && dx === 0 && dz === 0) {
                            spawnMob('ralsei', cx, 5, cz, dim);
                        }
                        
                        // Lancer inside the boss room
                        if (i === length - 5 && dx === 0 && dz === 0) {
                            const l = spawnMob('lancer', cx, 5, cz, dim);
                            l.lancerEncounter = true;
                        }
                    }
                }
            }
        }
    }
}

function gardenHash(x, y, z) {
    const n = Math.sin(x * 127.1 + y * 311.7 + z * 74.7) * 43758.5453123;
    return n - Math.floor(n);
}

function generateCh5GardenServer() {
    const dim = 'ch5_garden';
    const setG = (gx, gy, gz, type, state = {}) => {
        addBlock(gx * BLOCK_SIZE, gy * BLOCK_SIZE, gz * BLOCK_SIZE, type, dim, state);
    };
    const delG = (gx, gy, gz) => {
        worldBlocks.delete(getKey(gx * BLOCK_SIZE, gy * BLOCK_SIZE, gz * BLOCK_SIZE, dim));
    };

    const buildGardenTree = (tx, ty, tz, usePink) => {
        const h = 4 + Math.floor(gardenHash(tx, 9, tz) * 2);
        for (let i = 1; i <= h; i++) setG(tx, ty + i, tz, 'dark_tree_log');
        // Stylized flat-topped Chapter 5 layered canopy
        for (let lx = -2; lx <= 2; lx++) {
            for (let lz = -2; lz <= 2; lz++) {
                if (Math.abs(lx) === 2 && Math.abs(lz) === 2) continue;
                setG(tx + lx, ty + h, tz + lz, usePink ? 'cherry_leaves' : 'dark_tree_leaves');
                if (Math.abs(lx) <= 1 && Math.abs(lz) <= 1) {
                    setG(tx + lx, ty + h + 1, tz + lz, usePink ? 'cherry_leaves' : 'dark_tree_leaves');
                }
            }
        }
        if (gardenHash(tx, 11, tz) > 0.45) setG(tx + 2, ty + h - 1, tz, 'vine');
        if (gardenHash(tx, 12, tz) > 0.45) setG(tx - 2, ty + h - 1, tz, 'vine');
    };

    // 1.Zone 1 & 2: Dark Path (-8..11) & Wardrobe Lane (12..26)
    for (let gx = -8; gx <= 26; gx++) {
        for (let gz = -9; gz <= 9; gz++) {
            const absZ = Math.abs(gz);
            if (absZ <= 6) {
                const isPink = gx >= 24 && gardenHash(gx, 1, gz) < (gx - 23) / 4;
                const isStoneStep = absZ <= 1 && (gx + gz) % 3 === 0 && gx >= 0;
                setG(gx, 0, gz, isStoneStep ? 'garden_marble' : (isPink ? 'garden_pink_grass' : 'dark_grass'));
                setG(gx, -1, gz, 'garden_cliff_stone');

                if (absZ >= 5 && gx > -5 && gx < 25 && gardenHash(gx, 2, gz) > 0.62) {
                    setG(gx, 1, gz, 'flower_pale');
                }
            } else {
                const wallH = 3 + Math.floor(gardenHash(gx, 3, gz) * 3);
                for (let wy = -1; wy <= wallH; wy++) {
                    setG(gx, wy, gz, wy === wallH ? 'dark_tree_leaves' : 'garden_cliff_stone');
                }
            }
        }
    }

    // Back wall behind spawn
    for (let gz = -9; gz <= 9; gz++) {
        for (let wy = 0; wy <= 5; wy++) setG(-9, wy, gz, wy === 5 ? 'dark_tree_leaves' : 'garden_cliff_stone');
    }

    // Arrival Save Point Pedestal & Disguise Bushes
    setG(4, 1, -3, 'garden_marble');
    setG(4, 2, -3, 'lantern');
    // Kris & Susie disguise bushes + Flowery-shaped bush
    for (let dy = 1; dy <= 2; dy++) {
        setG(7, dy, -3, 'dark_tree_leaves');
        setG(8, dy, 3, 'dark_tree_leaves');
    }
    setG(10, 1, -4, 'dark_tree_leaves');
    setG(10, 2, -4, 'potent_sulfur');
    setG(10, 3, -4, 'flower_golden');

    // Wardrobe Lane: 4 Royal Blue Wardrobes & 5 Streetlamps
    const wardrobeXs = [14, 17, 20, 23];
    wardrobeXs.forEach((wx, idx) => {
        setG(wx, 1, -4, 'garden_wardrobe', { wardrobeIndex: idx });
        setG(wx, 2, -4, 'garden_wardrobe', { wardrobeIndex: idx });
    });
    const lampXs = [13, 16, 19, 22, 25];
    lampXs.forEach(lx => {
        setG(lx, 1, 4, 'garden_marble');
        setG(lx, 2, 4, 'fence');
        setG(lx, 3, 4, 'fence');
        setG(lx, 4, 4, 'lantern');
    });

    // Blossom Threshold Archway at gx = 26
    for (let ay = 1; ay <= 5; ay++) {
        setG(26, ay, -5, 'dark_tree_log');
        setG(26, ay, 5, 'dark_tree_log');
    }
    for (let az = -5; az <= 5; az++) {
        setG(26, 6, az, 'cherry_leaves');
        if (Math.abs(az) <= 3) setG(26, 7, az, 'cherry_leaves');
    }
    setG(26, 5, 0, 'lantern');

    // 2. Zone 3: The Garden of Hopes and Dreams Valley (gx = 27..54)
    for (let gx = 27; gx <= 54; gx++) {
        const centerZ = Math.round(Math.sin((gx - 27) * 0.14) * 2.5);
        for (let gz = -20; gz <= 20; gz++) {
            const relZ = gz - centerZ;
            const absRel = Math.abs(relZ);

            if (absRel <= 12) {
                const hill = (absRel >= 5 && (gx < 36 || gx > 44))
                    ? Math.floor(gardenHash(Math.floor(gx / 3), 4, Math.floor(gz / 3)) * 2)
                    : 0;
                const isPath = absRel <= 1;
                const stillDark = gx <= 30 && gardenHash(gx, 5, gz) > (gx - 26) / 5;
                const surfType = (isPath && (gx + gz) % 3 === 0)
                    ? 'garden_marble'
                    : (stillDark ? 'dark_grass' : 'garden_pink_grass');

                for (let fy = -2; fy < hill; fy++) setG(gx, fy, gz, 'garden_cliff_stone');
                setG(gx, hill, gz, surfType);

                // Flora & stylized trees outside main path and river zone
                if (!isPath && (gx < 36 || gx > 44)) {
                    const r = gardenHash(gx, 6, gz);
                    if (absRel >= 6 && absRel <= 10 && gx % 6 === 0 && gz % 5 === 0 && r > 0.35) {
                        buildGardenTree(gx, hill, gz, r > 0.55);
                    } else if (r > 0.90) {
                        setG(gx, hill + 1, gz, 'flower_golden');
                    } else if (r > 0.82) {
                        setG(gx, hill + 1, gz, 'flower_pink');
                    } else if (r > 0.75) {
                        setG(gx, hill + 1, gz, 'flower_pale');
                    } else if (r > 0.69 && absRel >= 3) {
                        setG(gx, hill + 1, gz, 'crop');
                    }
                }
            } else if (absRel <= 19) {
                const tier = (absRel - 12) * 1.4 + gardenHash(gx, 7, gz) * 2.2;
                const cliffH = Math.min(13, 4 + Math.floor(tier));
                for (let cy = -2; cy < cliffH; cy++) setG(gx, cy, gz, 'garden_cliff_stone');
                setG(gx, cliffH, gz, 'garden_pink_grass');
                if (absRel === 13 && gardenHash(gx, 8, gz) > 0.55) {
                    setG(gx, cliffH, gz, 'cherry_leaves');
                    setG(gx, cliffH - 1, gz, 'vine');
                }
            }
        }
    }

    // Cyan River & Twin Cliff Waterfalls (gx = 38..42)
    for (let gx = 38; gx <= 42; gx++) {
        for (let gz = -15; gz <= 15; gz++) {
            delG(gx, 1, gz);
            setG(gx, -2, gz, 'garden_cliff_stone');
            if (Math.abs(gz) <= 13) {
                setG(gx, -1, gz, 'garden_cyan_water', { level: 8 });
                setG(gx, 0, gz, 'garden_cyan_water', { level: 8 });
            }
        }
    }
    // North & South 11-block Glowing Cyan Waterfalls
    for (const wzSign of [-1, 1]) {
        const cliffZ = wzSign * 14;
        const backZ = wzSign * 15;
        for (let fx = 38; fx <= 42; fx++) {
            for (let fy = 0; fy <= 11; fy++) {
                setG(fx, fy, backZ, 'garden_cliff_stone');
                if (fx === 38 || fx === 42) {
                    setG(fx, fy, cliffZ, fy === 11 ? 'cherry_leaves' : 'garden_marble');
                } else {
                    setG(fx, fy, cliffZ, 'garden_cyan_water', { level: 8 });
                }
            }
            setG(fx, 12, backZ, 'cherry_leaves');
        }
    }

    // Arched Wooden Garden Bridge across Cyan River (gx = 37..43)
    const centerAtBridge = Math.round(Math.sin((40 - 27) * 0.14) * 2.5);
    for (let bx = 37; bx <= 43; bx++) {
        const archY = (bx === 37 || bx === 43) ? 1 : 2;
        for (let bzOff = -2; bzOff <= 2; bzOff++) {
            const bz = centerAtBridge + bzOff;
            if (Math.abs(bzOff) === 2) {
                setG(bx, archY, bz, 'wood');
                setG(bx, archY + 1, bz, 'fence');
                if (bx === 37 || bx === 40 || bx === 43) setG(bx, archY + 2, bz, 'lantern');
            } else {
                setG(bx, archY, bz, (bx % 2 === 0) ? 'wooden_slab' : 'wood');
            }
        }
    }

    // Riverside RedRibbon Chest Nook south-west of the bridge
    setG(35, 0, 9, 'garden_marble');
    setG(35, 1, 9, 'deltarune_chest');
    setG(34, 1, 9, 'flower_golden');
    setG(36, 1, 9, 'flower_pink');

    // 3. Zone 4: Grand Flower Kingdom Pavilion & Flowery's Stage (gx = 55..75)
    for (let sx = 55; sx <= 57; sx++) {
        const stepY = sx === 55 ? 1 : 2;
        for (let sz = -4; sz <= 4; sz++) {
            for (let y = -2; y <= stepY; y++) setG(sx, y, sz, y === stepY ? 'garden_marble' : 'garden_cliff_stone');
            if (Math.abs(sz) === 4 && sx !== 56) {
                setG(sx, stepY + 1, sz, 'garden_marble');
                setG(sx, stepY + 2, sz, 'lantern');
            }
        }
    }

    const pCx = 65, pCz = 0, pRad = 10;
    for (let gx = pCx - pRad; gx <= pCx + pRad; gx++) {
        for (let gz = pCz - pRad; gz <= pCz + pRad; gz++) {
            const dist = Math.hypot(gx - pCx, gz - pCz);
            if (dist > pRad + 0.4) continue;
            for (let y = -2; y <= 1; y++) setG(gx, y, gz, 'garden_cliff_stone');

            if (dist > pRad - 1.2) {
                setG(gx, 2, gz, 'garden_pink_grass');
                setG(gx, 3, gz, (gx + gz) % 2 === 0 ? 'cherry_leaves' : 'flower_golden');
            } else {
                setG(gx, 2, gz, 'garden_marble');
            }
        }
    }
    // Re-open entrance onto pavilion from stairs
    for (let sz = -3; sz <= 3; sz++) {
        delG(55, 3, sz); delG(56, 3, sz); delG(57, 3, sz);
        setG(56, 2, sz, 'garden_marble');
    }

    // 7-Colored Bouquet Inlaid Mosaic Ring around (65, 2, 0)
    const bouquetBlocks = ['glowstone', 'potent_sulfur', 'garden_cyan_water', 'emerald', 'packed_ice', 'cinnabar', 'garden_pink_grass'];
    for (let i = 0; i < 7; i++) {
        const ang = (i / 7) * Math.PI * 2;
        const mx = Math.round(pCx + Math.cos(ang) * 4);
        const mz = Math.round(pCz + Math.sin(ang) * 4);
        setG(mx, 2, mz, bouquetBlocks[i]);
    }
    setG(pCx, 2, pCz, 'glowstone');
    setG(pCx, 3, pCz, 'flower_golden');

    // 6 Fluted Marble Pillars positioned to frame the pavilion without occluding the cannon/void sightline
    const pillarAngles = [0.45, 1.35, 2.45, -2.45, -1.35, -0.45];
    for (let i = 0; i < 6; i++) {
        const ang = pillarAngles[i];
        const colX = Math.round(pCx + Math.cos(ang) * 8.5);
        const colZ = Math.round(pCz + Math.sin(ang) * 8.5);
        for (let py = 3; py <= 8; py++) setG(colX, py, colZ, 'garden_marble');
        for (let lx = -1; lx <= 1; lx++) {
            for (let lz = -1; lz <= 1; lz++) setG(colX + lx, 9, colZ + lz, 'cherry_leaves');
        }
        setG(colX, 8, colZ + (colZ > 0 ? -1 : 1), 'lantern');
    }

    // Sealed Flower Kingdom Gate Archway at east end (gx = 75) + walkway beyond
    for (let gz = -4; gz <= 4; gz++) {
        for (let gy = 2; gy <= 9; gy++) {
            const isFrame = Math.abs(gz) >= 3 || gy >= 8 || gy === 2;
            setG(75, gy, gz, isFrame ? 'garden_marble' : 'dark_brick', isFrame ? {} : { isGardenGate: true });
        }
    }
    setG(74, 4, 0, 'void_sign', { text: "Flower Kingdom\nSealed Gate", isGardenGate: true });

    for (let gx = 76; gx <= 83; gx++) {
        for (let gz = -3; gz <= 3; gz++) {
            setG(gx, 1, gz, 'garden_cliff_stone');
            setG(gx, 2, gz, Math.abs(gz) === 3 ? 'garden_pink_grass' : 'garden_marble');
            if (Math.abs(gz) === 3 && gx % 2 === 0) setG(gx, 3, gz, gx === 80 ? 'lantern' : 'flower_golden');
        }
    }

    // 4. Zone 5: The Pavilion — 4-Way Intersection (gx = 84..98, gz = -7..7, floor at gy = 2)
    const pavCx = 91, pavCz = 0;
    for (let gx = 84; gx <= 98; gx++) {
        for (let gz = -7; gz <= 7; gz++) {
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            const isRim = (gx === 84 || gx === 98 || gz === -7 || gz === 7);
            const isPath = (Math.abs(gx - pavCx) <= 2 || Math.abs(gz - pavCz) <= 2);
            setG(gx, 2, gz, (isRim && !isPath) ? 'garden_pink_grass' : 'garden_marble');
            if (isRim && !isPath) {
                setG(gx, 3, gz, (gx + gz) % 2 === 0 ? 'cherry_leaves' : 'flower_golden');
            }
        }
    }
    // Centerpiece mosaic & corner blossom pillars
    setG(pavCx, 2, pavCz, 'glowstone');
    setG(pavCx - 2, 2, pavCz - 2, 'garden_pink_grass');
    setG(pavCx + 2, 2, pavCz - 2, 'garden_pink_grass');
    setG(pavCx - 2, 2, pavCz + 2, 'garden_pink_grass');
    setG(pavCx + 2, 2, pavCz + 2, 'garden_pink_grass');
    const pavCorners = [[85, -6], [97, -6], [85, 6], [97, 6]];
    for (const [cx, cz] of pavCorners) {
        for (let py = 3; py <= 8; py++) setG(cx, py, cz, 'garden_marble');
        for (let lx = -1; lx <= 1; lx++) {
            for (let lz = -1; lz <= 1; lz++) setG(cx + lx, 9, cz + lz, 'cherry_leaves');
        }
        setG(cx, 7, cz + (cz > 0 ? -1 : 1), 'lantern');
    }

    // 4a. LEFT (-Z): Wooden Bridge & Flower Market Island (built like buildIsland)
    for (let gz = -8; gz >= -18; gz--) {
        for (let gx = 89; gx <= 93; gx++) {
            const isEdge = (gx === 89 || gx === 93);
            setG(gx, 2, gz, isEdge ? 'wood' : (gz % 2 === 0 ? 'wooden_slab' : 'wood'));
            if (isEdge) {
                setG(gx, 3, gz, 'fence');
                if (gz === -10 || gz === -15) setG(gx, 4, gz, 'lantern');
            }
        }
    }

    const mktCx = 91, mktY = 2, mktCz = -28, mktR = 10;
    for (let dx = -mktR; dx <= mktR; dx++) {
        for (let dy = -mktR; dy <= 0; dy++) {
            for (let dz = -mktR; dz <= mktR; dz++) {
                const dist = Math.sqrt(dx * dx + dy * dy + dz * dz);
                if (dist > mktR) continue;
                const wx = mktCx + dx, wy = mktY + dy, wz = mktCz + dz;
                if (dy === 0) {
                    setG(wx, wy, wz, 'grass');
                    const r = gardenHash(wx, 21, wz);
                    if (dist > 6.5 && dist < 9.3) {
                        if (r > 0.85) setG(wx, wy + 1, wz, 'flower_pink');
                        else if (r > 0.72) setG(wx, wy + 1, wz, 'flower_white');
                        else if (r > 0.64) setG(wx, wy + 1, wz, 'flower_golden');
                    }
                } else if (dy === -1 || dy === -2) {
                    setG(wx, wy, wz, 'dirt');
                } else {
                    setG(wx, wy, wz, 'stone');
                }
                if (dy === -Math.floor(mktR) && gardenHash(wx, 22, wz) < 0.25) {
                    const vLen = 2 + Math.floor(gardenHash(wx, 23, wz) * 4);
                    for (let v = 1; v <= vLen; v++) setG(wx, wy - v, wz, 'vine');
                }
            }
        }
    }
    // Keep bridge landing onto Flower Market Island clear
    for (let gx = 89; gx <= 93; gx++) {
        delG(gx, 3, -18); delG(gx, 3, -19);
        setG(gx, 2, -18, 'grass');
    }
    // Flower Market Stalls, Picnic Carpet, Trees, & Turk's AI Judgement Terminal
    for (const sx of [85, 97]) {
        for (let sz = -31; sz <= -25; sz++) {
            setG(sx, 3, sz, 'wood');
            if (sz === -31 || sz === -25) {
                setG(sx, 4, sz, 'fence'); setG(sx, 5, sz, 'fence');
            } else {
                setG(sx, 4, sz, sx === 85 ? 'market_carpet_1' : 'market_carpet_2');
            }
            setG(sx, 6, sz, 'market_awning');
            setG(sx + (sx === 85 ? 1 : -1), 6, sz, 'market_awning');
        }
        setG(sx + (sx === 85 ? 1 : -1), 5, -28, 'market_sign');
        setG(sx + (sx === 85 ? 1 : -1), 5, -25, 'lantern');
    }
    for (let cx = 89; cx <= 93; cx++) {
        for (let cz = -29; cz <= -26; cz++) setG(cx, 3, cz, 'red_carpet');
    }
    // Turk's AI Robot Terminal prop behind his spot (no network_block in multiplayer)
    setG(91, 3, -33, 'cobblestone');
    setG(91, 4, -33, 'lantern');
    setG(90, 3, -33, 'wood');
    setG(92, 3, -33, 'wood');
    // Island trees framing the back
    buildGardenTree(85, 2, -35, true);
    buildGardenTree(97, 2, -35, false);

    // 4b. STRAIGHT AHEAD (+X): Open Marble Archway into the Lush Promenade
    for (let gx = 99; gx <= 106; gx++) {
        for (let gz = -3; gz <= 3; gz++) {
            setG(gx, 1, gz, 'garden_cliff_stone');
            setG(gx, 2, gz, Math.abs(gz) === 3 ? 'garden_pink_grass' : 'garden_marble');
            if (Math.abs(gz) === 3 && gx % 2 === 0) setG(gx, 3, gz, gx === 104 ? 'lantern' : 'flower_golden');
        }
    }
    for (let gz = -4; gz <= 4; gz++) {
        for (let gy = 2; gy <= 9; gy++) {
            const isFrame = Math.abs(gz) >= 3 || gy >= 8 || gy === 2;
            if (isFrame) setG(107, gy, gz, gy === 9 ? 'cherry_leaves' : 'garden_marble');
        }
    }
    setG(107, 7, 0, 'lantern');

    // 5. Zone 6: Lush Tree-Lined Promenade (gx = 108..146, gz = -9..9, floor at gy = 2)
    for (let gx = 108; gx <= 146; gx++) {
        for (let gz = -9; gz <= 9; gz++) {
            const absZ = Math.abs(gz);
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            const isPath = absZ <= 2;
            const isEdgeRim = absZ === 9;
            if (isPath) {
                const isMarble = absZ <= 1 || (gx + gz) % 2 === 0;
                setG(gx, 2, gz, isMarble ? 'garden_marble' : 'garden_pink_grass');
            } else {
                setG(gx, 2, gz, 'garden_pink_grass');
                if (isEdgeRim) {
                    setG(gx, 3, gz, (gx + gz) % 2 === 0 ? 'cherry_leaves' : 'dark_tree_leaves');
                }
            }
        }
    }

    // Lush trees, occasional lanterns, & wildflowers lining both sides of the promenade
    const promTreeXs = [111, 117, 123, 129, 135, 141, 145];
    for (const tx of promTreeXs) {
        buildGardenTree(tx, 2, -7, gardenHash(tx, 41, -7) > 0.4);
        buildGardenTree(tx, 2, 7, gardenHash(tx, 41, 7) > 0.45);
    }
    const promLampXs = [113, 125, 137];
    for (const lx of promLampXs) {
        for (const zSign of [-1, 1]) {
            const lz = zSign * 3;
            setG(lx, 3, lz, 'garden_marble');
            setG(lx, 4, lz, 'fence');
            setG(lx, 5, lz, 'fence');
            setG(lx, 6, lz, 'lantern');
        }
    }
    for (let gx = 109; gx <= 145; gx++) {
        for (let gz = -8; gz <= 8; gz++) {
            if (Math.abs(gz) < 3 || Math.abs(gz) > 8) continue;
            const existsAbove = worldBlocks.has(getKey(gx * BLOCK_SIZE, 3 * BLOCK_SIZE, gz * BLOCK_SIZE, dim));
            if (existsAbove) continue;
            const r = gardenHash(gx, 43, gz);
            if (r > 0.91) setG(gx, 3, gz, 'flower_golden');
            else if (r > 0.83) setG(gx, 3, gz, 'flower_pink');
            else if (r > 0.77) setG(gx, 3, gz, 'flower_pale');
            else if (r > 0.73 && Math.abs(gz) >= 4) setG(gx, 3, gz, 'crop');
        }
    }

    // Two shimmering Cyan Water patches recessed into the lush route
    const cyanPatches = [
        { minX: 117, maxX: 121, minZ: -6, maxZ: -3 },
        { minX: 132, maxX: 136, minZ: 3, maxZ: 6 }
    ];
    for (const patch of cyanPatches) {
        for (let wx = patch.minX; wx <= patch.maxX; wx++) {
            for (let wz = patch.minZ; wz <= patch.maxZ; wz++) {
                delG(wx, 3, wz);
                setG(wx, 1, wz, 'garden_cliff_stone');
                setG(wx, 2, wz, 'garden_cyan_water', { level: 8 });
                if ((wx === patch.minX + 1 && wz === patch.minZ + 1) || (wx === patch.maxX - 1 && wz === patch.maxZ - 1)) {
                    setG(wx, 3, wz, 'lily_pad');
                }
            }
        }
    }

    // Two Deltarune Chests nestled in floral marble alcoves along the promenade
    const promChests = [{ gx: 123, gz: 5 }, { gx: 139, gz: -5 }];
    for (const ch of promChests) {
        setG(ch.gx, 2, ch.gz, 'garden_marble');
        delG(ch.gx, 3, ch.gz);
        setG(ch.gx, 3, ch.gz, 'deltarune_chest');
        setG(ch.gx - 1, 3, ch.gz, 'flower_golden');
        setG(ch.gx + 1, 3, ch.gz, 'flower_pink');
    }

    // 6. Zone 7: Fork in the Road Plaza (gx = 147..155, gz = -6..6, floor at gy = 2)
    const forkCx = 151, forkCz = 0;
    for (let gx = 147; gx <= 155; gx++) {
        for (let gz = -6; gz <= 6; gz++) {
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            const isRim = (gx === 147 || gx === 155 || gz === -6 || gz === 6);
            const isArm = (Math.abs(gz) <= 2) || (gz < 0 && Math.abs(gx - forkCx) <= 2);
            setG(gx, 2, gz, (isRim && !isArm) ? 'garden_pink_grass' : 'garden_marble');
            if (isRim && !isArm) setG(gx, 3, gz, (gx + gz) % 2 === 0 ? 'cherry_leaves' : 'flower_golden');
        }
    }
    setG(forkCx, 2, forkCz, 'glowstone');
    setG(148, 3, -5, 'garden_marble'); setG(148, 4, -5, 'lantern');
    setG(154, 3, -5, 'garden_marble'); setG(154, 4, -5, 'lantern');
    setG(154, 3, 5, 'garden_marble'); setG(154, 4, 5, 'lantern');

    // 6a. Fork Left (-Z): Wooden Bridge to the SCC Island
    for (let gz = -7; gz >= -17; gz--) {
        for (let gx = 149; gx <= 153; gx++) {
            const isEdge = (gx === 149 || gx === 153);
            setG(gx, 2, gz, isEdge ? 'wood' : (gz % 2 === 0 ? 'wooden_slab' : 'wood'));
            if (isEdge) {
                setG(gx, 3, gz, 'fence');
                if (gz === -9 || gz === -14) setG(gx, 4, gz, 'lantern');
            }
        }
    }
    const sccCx = 151, sccY = 2, sccCz = -26, sccR = 9;
    for (let dx = -sccR; dx <= sccR; dx++) {
        for (let dy = -sccR; dy <= 0; dy++) {
            for (let dz = -sccR; dz <= sccR; dz++) {
                const dist = Math.sqrt(dx * dx + dy * dy + dz * dz);
                if (dist > sccR) continue;
                const wx = sccCx + dx, wy = sccY + dy, wz = sccCz + dz;
                if (dy === 0) {
                    const isStage = Math.abs(dx) <= 2 && dz >= -3 && dz <= 1;
                    setG(wx, wy, wz, isStage ? 'cyber_floor' : (dist < 6 ? 'garden_pink_grass' : 'grass'));
                    if (!isStage && dist > 5.5 && dist < 8.4) {
                        const r = gardenHash(wx, 51, wz);
                        if (r > 0.84) setG(wx, wy + 1, wz, 'flower_golden');
                        else if (r > 0.72) setG(wx, wy + 1, wz, 'flower_pink');
                    }
                } else if (dy === -1 || dy === -2) {
                    setG(wx, wy, wz, 'dirt');
                } else {
                    setG(wx, wy, wz, 'stone');
                }
                if (dy === -Math.floor(sccR) && gardenHash(wx, 52, wz) < 0.25) {
                    const vLen = 2 + Math.floor(gardenHash(wx, 53, wz) * 4);
                    for (let v = 1; v <= vLen; v++) setG(wx, wy - v, wz, 'vine');
                }
            }
        }
    }
    for (let gx = 149; gx <= 153; gx++) {
        delG(gx, 3, -17); delG(gx, 3, -18);
        setG(gx, 2, -17, 'garden_pink_grass');
    }
    // Neon speaker pillars & trees framing the SCC DJ stage
    for (const px of [148, 154]) {
        setG(px, 3, -29, 'cyber_building');
        setG(px, 4, -29, 'cyber_building');
        setG(px, 5, -29, 'lantern');
    }
    buildGardenTree(145, 2, -31, true);
    buildGardenTree(157, 2, -31, false);
    spawnMob('scc', sccCx * BLOCK_SIZE, (sccY + 1) * BLOCK_SIZE, -27 * BLOCK_SIZE, dim);

    // 6b. Fork Straight (+X): Floradinn's Straight Path (gx = 156..190, gz = -7..7, floor at gy = 2)
    for (let gx = 156; gx <= 190; gx++) {
        for (let gz = -7; gz <= 7; gz++) {
            const absZ = Math.abs(gz);
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            if (absZ <= 2) {
                setG(gx, 2, gz, (absZ <= 1 || (gx + gz) % 2 === 0) ? 'garden_marble' : 'garden_pink_grass');
            } else {
                setG(gx, 2, gz, 'garden_pink_grass');
                if (absZ === 7) {
                    setG(gx, 3, gz, (gx + gz) % 2 === 0 ? 'cherry_leaves' : 'flower_golden');
                } else if (absZ >= 4) {
                    const r = gardenHash(gx, 61, gz);
                    if (r > 0.88) setG(gx, 3, gz, 'flower_golden');
                    else if (r > 0.78) setG(gx, 3, gz, 'flower_pink');
                }
            }
        }
    }
    for (const lx of [162, 174, 186]) {
        for (const zSign of [-1, 1]) {
            setG(lx, 3, zSign * 6, 'garden_marble');
            setG(lx, 4, zSign * 6, 'fence');
            setG(lx, 5, zSign * 6, 'lantern');
        }
    }
    // Clear any stale ch5_garden spawners before rebuilding
    for (let i = spawners.length - 1; i >= 0; i--) {
        if (spawners[i].dim === dim) spawners.splice(i, 1);
    }

    // Open marble entrance archway at gx = 191 into the Enclosed Blossom Cavern
    for (let gz = -4; gz <= 4; gz++) {
        for (let gy = 2; gy <= 9; gy++) {
            const isFrame = Math.abs(gz) >= 3 || gy >= 8 || gy === 2;
            if (isFrame) setG(191, gy, gz, gy === 9 ? 'cherry_leaves' : 'garden_marble');
        }
    }
    setG(191, 7, 0, 'lantern');

    // Spawn Floradinn in the center of the straight path
    spawnMob('floradinn', 174 * BLOCK_SIZE, 3 * BLOCK_SIZE, 0, dim);

    // 7. Zone 8: Enclosed Blossom Cavern & Dash Gate Gauntlet (gx = 192..393)
    const buildVaultedCavernSlice = (gx, halfW, floorY, ceilY, withArch) => {
        for (let gz = -halfW; gz <= halfW; gz++) {
            const absZ = Math.abs(gz);
            // Vaulted ceiling profile curving smoothly down toward side walls
            const curveDrop = Math.floor((absZ * absZ) / (halfW * halfW) * 4);
            const localCeil = Math.max(floorY + 7, ceilY - curveDrop);

            // Side walls
            if (absZ === halfW) {
                for (let gy = floorY - 1; gy <= localCeil; gy++) {
                    const isRib = withArch && gy > floorY && gy < localCeil;
                    setG(gx, gy, gz, isRib ? 'garden_marble' : 'garden_cliff_stone');
                }
            }
            // Vaulted ceiling shell
            setG(gx, localCeil, gz, (withArch && absZ <= halfW - 1) ? 'garden_marble' : 'garden_cliff_stone');
            setG(gx, localCeil + 1, gz, 'garden_cliff_stone');

            // Ceiling blossom garlands, vines, glowstone crystals & hanging chandeliers
            if (absZ < halfW) {
                const h = gardenHash(gx, 71, gz);
                if (withArch && absZ === 0) {
                    setG(gx, localCeil - 1, 0, 'chain');
                    setG(gx, localCeil - 2, 0, 'chain');
                    setG(gx, localCeil - 3, 0, 'lantern');
                } else if (withArch && (absZ === halfW - 2 || absZ === Math.floor(halfW / 2))) {
                    setG(gx, localCeil - 1, gz, 'cherry_leaves');
                    if (h > 0.35) setG(gx, localCeil - 2, gz, 'vine');
                } else if (h > 0.94 && absZ <= halfW - 2) {
                    setG(gx, localCeil, gz, 'glowstone');
                } else if (h > 0.88 && absZ >= 3) {
                    setG(gx, localCeil - 1, gz, 'vine');
                    if (h > 0.92) setG(gx, localCeil - 2, gz, 'vine');
                }
            }
        }
    };

    const buildDashGate = (gateX, floorY, halfW, sealWallY) => {
        // Seal side walls around the 2-block-wide gate opening (gz = -1 and gz = 0) so players pass through the gate
        for (let gz = -halfW + 1; gz <= halfW - 1; gz++) {
            if (gz >= -1 && gz <= 0) continue;
            for (let gy = floorY + 1; gy <= sealWallY; gy++) {
                const isToriiPillar = (gz === -2 || gz === 1);
                if (!isToriiPillar) {
                    setG(gateX, gy, gz, (gy === sealWallY || (gy === floorY + 1 && Math.abs(gz) === 3)) ? 'cherry_leaves' : 'garden_cliff_stone');
                }
            }
        }

        // Crimson & Gold Torii Dash Gate framing gz = -2..1
        for (const pz of [-2, 1]) {
            setG(gateX, floorY, pz, 'obsidian');
            for (let py = floorY + 1; py <= floorY + 7; py++) {
                setG(gateX, py, pz, 'cinnabar');
            }
        }
        // Lower tie-beam (nuki) with glowing plaque
        for (let bz = -3; bz <= 2; bz++) {
            setG(gateX, floorY + 5, bz, (bz === -1 || bz === 0) ? 'glowstone' : 'cinnabar');
        }
        // Upper lintel (kasagi) with upturned gold/obsidian eaves & hanging lanterns
        for (let kz = -4; kz <= 3; kz++) {
            setG(gateX, floorY + 7, kz, 'cinnabar');
            setG(gateX, floorY + 8, kz, (kz === -4 || kz === 3) ? 'potent_sulfur' : 'obsidian');
        }
        setG(gateX, floorY + 6, -3, 'lantern');
        setG(gateX, floorY + 6, 2, 'lantern');

        // Dash Gate Mechanism:
        // gy = floorY + 1: 2 pressure plates
        // gy = floorY:     2 Corrupted 2FA blocks
        // gy = floorY - 1: redstone wire (under gz = -1) & dispenser with 5 Determination Flasks (under gz = 0)
        // gy = floorY - 2: solid stone foundation
        setG(gateX, floorY - 2, -1, 'garden_cliff_stone');
        setG(gateX, floorY - 2, 0, 'garden_cliff_stone');
        setG(gateX, floorY - 1, -1, 'redstone_wire', { power: 0 });
        setG(gateX, floorY - 1, 0, 'dispenser', {
            facing: 'up',
            slots: [null, null, null, null, { item: 'determination_flask', count: 5 }, null, null, null, null]
        });
        setG(gateX, floorY, -1, 'corrupted_2fa_block');
        setG(gateX, floorY, 0, 'corrupted_2fa_block');
        delG(gateX, floorY + 1, -1);
        delG(gateX, floorY + 1, 0);
        setG(gateX, floorY + 1, -1, 'pressure_plate', { active: false });
        setG(gateX, floorY + 1, 0, 'pressure_plate', { active: false });
    };

    // 7a. Lush Cavern Entrance Vestibule (gx = 192..211, floor at gy = 2, halfW = 11)
    for (let gx = 192; gx <= 211; gx++) {
        buildVaultedCavernSlice(gx, 11, 2, 16, gx % 6 === 0);
        for (let gz = -10; gz <= 10; gz++) {
            const absZ = Math.abs(gz);
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            const isCenterPath = (gz >= -2 && gz <= 1);
            setG(gx, 2, gz, isCenterPath ? ((gx + gz) % 2 === 0 ? 'garden_marble' : 'garden_pink_grass') : 'garden_pink_grass');
            if (!isCenterPath && absZ <= 9) {
                const r = gardenHash(gx, 73, gz);
                if (r > 0.91) setG(gx, 3, gz, 'flower_golden');
                else if (r > 0.82) setG(gx, 3, gz, 'flower_pink');
                else if (r > 0.76) setG(gx, 3, gz, 'flower_pale');
                else if (r > 0.72 && absZ >= 4) setG(gx, 3, gz, 'crop');
            }
        }
    }
    // Close west end wall around the gx = 191 entrance portal + outer facade decor
    for (let gz = -11; gz <= 11; gz++) {
        const absZ = Math.abs(gz);
        const curveDrop = Math.floor((absZ * absZ) / (11 * 11) * 4);
        const wallTop = Math.max(9, 16 - curveDrop);
        for (let gy = 1; gy <= wallTop; gy++) {
            if (absZ <= 2 && gy >= 3 && gy <= 7) continue;
            const isPilaster = (absZ === 5 || absZ === 8) && gy >= 3 && gy <= wallTop - 1;
            setG(191, gy, gz, isPilaster ? 'garden_marble' : 'garden_cliff_stone');
        }
        setG(191, wallTop + 1, gz, absZ % 2 === 0 ? 'cherry_leaves' : 'garden_pink_grass');
    }
    // Entrance exterior sconces, foliage overhang & wrapped cliff shoulders onto gx = 186..190
    for (const lz of [-4, 4]) {
        setG(190, 3, lz, 'garden_marble');
        setG(190, 4, lz, 'fence');
        setG(190, 5, lz, 'lantern');
    }
    for (let gz = -6; gz <= 6; gz++) {
        if (Math.abs(gz) <= 4) {
            setG(190, 9, gz, Math.abs(gz) <= 2 ? 'garden_marble' : 'garden_cliff_stone');
            setG(190, 10, gz, 'cherry_leaves');
            if (gardenHash(190, 88, gz) > 0.5) setG(190, 8, gz, 'vine');
        }
        if (Math.abs(gz) <= 3 && gardenHash(189, 89, gz) > 0.45) {
            setG(189, 10, gz, 'cherry_leaves');
            setG(189, 9, gz, 'vine');
        }
    }
    for (let gx = 186; gx <= 190; gx++) {
        const taper = 190 - gx; // 0 at gx=190 -> 4 at gx=186
        for (const zSign of [-1, 1]) {
            for (let absZ = 7; absZ <= 11 - Math.floor(taper / 2); absZ++) {
                const gz = zSign * absZ;
                const hVar = Math.floor(gardenHash(gx, 91, gz) * 2);
                const shoulderTop = Math.max(4, 13 - taper * 2 - (absZ - 7) + hVar);
                for (let gy = 1; gy <= shoulderTop; gy++) {
                    setG(gx, gy, gz, gy === shoulderTop ? 'garden_pink_grass' : 'garden_cliff_stone');
                }
                if (gardenHash(gx, 92, gz) > 0.55) {
                    setG(gx, shoulderTop + 1, gz, absZ === 7 ? 'cherry_leaves' : 'flower_golden');
                }
                if (absZ === 7 && shoulderTop >= 6 && gardenHash(gx, 93, gz) > 0.5) {
                    setG(gx, shoulderTop - 1, zSign * 6, 'vine');
                }
            }
        }
    }
    // Lush cavern trees & path lanterns inside the entrance hall
    for (const tx of [195, 204]) {
        buildGardenTree(tx, 2, -6, true);
        buildGardenTree(tx, 2, 6, false);
    }
    for (const lx of [194, 202, 209]) {
        for (const lz of [-3, 2]) {
            setG(lx, 3, lz, 'garden_marble');
            setG(lx, 4, lz, 'fence');
            setG(lx, 5, lz, 'lantern');
        }
    }
    // Recessed cyan water pools in the entrance hall
    const entryPools = [
        { minX: 197, maxX: 201, minZ: -7, maxZ: -4 },
        { minX: 198, maxX: 202, minZ: 4, maxZ: 7 }
    ];
    for (const pool of entryPools) {
        for (let wx = pool.minX; wx <= pool.maxX; wx++) {
            for (let wz = pool.minZ; wz <= pool.maxZ; wz++) {
                delG(wx, 3, wz);
                setG(wx, 1, wz, (wx === pool.minX + 2 && wz === pool.minZ + 1) ? 'glowstone' : 'garden_cliff_stone');
                setG(wx, 2, wz, 'garden_cyan_water', { level: 8 });
                if (wx === pool.minX + 1 && wz === pool.minZ + 1) setG(wx, 3, wz, 'lily_pad');
            }
        }
    }
    // Side exploration chest alcoves tucked off the entrance hall
    const entryChests = [{ gx: 200, gz: -9 }, { gx: 201, gz: 9 }];
    for (const ch of entryChests) {
        for (let ax = ch.gx - 1; ax <= ch.gx + 1; ax++) {
            setG(ax, 2, ch.gz, 'garden_marble');
            delG(ax, 3, ch.gz);
        }
        setG(ch.gx, 3, ch.gz, 'deltarune_chest');
        setG(ch.gx - 1, 3, ch.gz, 'flower_golden');
        setG(ch.gx + 1, 3, ch.gz, 'lantern');
    }
    setG(210, 3, -3, 'void_sign', { text: "DASH GATE\nRun straight\nthrough!" });

    // 7b. First Dash Gate (gx = 212, floor gy = 2) & 2-Block High Wall (gx = 213, gy = 3..4)
    buildVaultedCavernSlice(212, 11, 2, 17, true);
    for (let gz = -10; gz <= 10; gz++) {
        setG(212, 0, gz, 'garden_cliff_stone');
        setG(212, 1, gz, 'garden_cliff_stone');
        setG(212, 2, gz, 'garden_marble');
    }
    buildDashGate(212, 2, 11, 14);

    // 2-block-high marble retaining wall at gx = 213 (player bounces right over it off the 2FA blocks!)
    buildVaultedCavernSlice(213, 10, 4, 17, false);
    for (let gz = -9; gz <= 9; gz++) {
        for (let gy = 0; gy <= 4; gy++) {
            setG(213, gy, gz, gy >= 3 ? 'garden_marble' : 'garden_cliff_stone');
        }
        if (gz < -2 || gz > 1) {
            setG(213, 5, gz, (gz === -3 || gz === 2) ? 'lantern' : 'cherry_leaves');
        }
    }

    // 7c. Elevated Cyan Water Gauntlet & Blaze Spawners (gx = 214..379, water surface gy = 4)
    for (let gx = 214; gx <= 379; gx++) {
        const isArch = (gx % 10 === 0);
        buildVaultedCavernSlice(gx, 10, 4, 18, isArch);
        const isExitLip = (gx === 379);

        for (let gz = -9; gz <= 9; gz++) {
            const absZ = Math.abs(gz);
            setG(gx, 2, gz, 'garden_cliff_stone');

            if (isExitLip) {
                // Dry marble lip at gx = 379 retains the cyan water & creates the clean 2-block drop to Gate 2
                setG(gx, 3, gz, 'garden_cliff_stone');
                setG(gx, 4, gz, (gz >= -2 && gz <= 1) ? 'garden_marble' : 'garden_pink_grass');
                if (gz < -1 || gz > 0) {
                    for (let sy = 5; sy <= 14; sy++) {
                        setG(gx, sy, gz, (gz === -2 || gz === 1) ? 'garden_marble' : 'garden_cliff_stone');
                    }
                }
            } else if (absZ <= 4) {
                // Luminous cyan river (1-block deep wading water at gy = 4 over gy = 3 riverbed)
                const isRiverGlow = (gx % 8 === 0 && absZ === 0) || (gx % 12 === 0 && absZ === 3);
                setG(gx, 3, gz, isRiverGlow ? 'glowstone' : ((gx + gz) % 3 === 0 ? 'garden_marble' : 'garden_cliff_stone'));
                setG(gx, 4, gz, 'garden_cyan_water', { level: 8 });
                if (absZ >= 2 && gardenHash(gx, 77, gz) > 0.94) {
                    setG(gx, 5, gz, 'lily_pad');
                }
            } else {
                // Raised decorative floral embankments flanking the cyan river
                setG(gx, 3, gz, 'garden_cliff_stone');
                setG(gx, 4, gz, absZ === 5 ? 'garden_marble' : 'garden_pink_grass');
                if (absZ >= 6 && absZ <= 8) {
                    const r = gardenHash(gx, 79, gz);
                    if (absZ === 7 && gx % 14 === 4 && gx > 220 && gx < 370) {
                        buildGardenTree(gx, 4, gz, r > 0.45);
                    } else if (r > 0.89) {
                        setG(gx, 5, gz, 'flower_golden');
                    } else if (r > 0.80) {
                        setG(gx, 5, gz, 'flower_pink');
                    } else if (r > 0.74) {
                        setG(gx, 5, gz, 'flower_pale');
                    }
                }
                // Occasional glowing wall waterfalls feeding into the cyan river
                if (absZ === 9 && gx % 28 === 10) {
                    for (let wy = 5; wy <= 12; wy++) setG(gx, wy, gz, 'garden_cyan_water', { level: 8 });
                    setG(gx, 4, gz, 'garden_cyan_water', { level: 8 });
                }
            }
        }
        // Embankment lanterns every 16 blocks
        if (!isExitLip && gx % 16 === 6) {
            for (const lz of [-5, 5]) {
                setG(gx, 5, lz, 'fence');
                setG(gx, 6, lz, 'lantern');
            }
        }
    }

    // Two optional side Deltarune Chest alcoves mid-gauntlet for bold explorers
    const midChests = [{ gx: 264, gz: -8 }, { gx: 336, gz: 8 }];
    for (const ch of midChests) {
        for (let ax = ch.gx - 1; ax <= ch.gx + 1; ax++) {
            delG(ax, 5, ch.gz); delG(ax, 6, ch.gz);
            setG(ax, 4, ch.gz, 'garden_marble');
        }
        setG(ch.gx, 5, ch.gz, 'deltarune_chest');
        setG(ch.gx - 1, 5, ch.gz, 'flower_golden');
        setG(ch.gx + 1, 5, ch.gz, 'lantern');
    }

    // 4 Blaze Spawners mounted on alternating walls along the cyan water gauntlet
    const ch5BlazeSpawners = [
        { gx: 242, gy: 8, gz: -6 },
        { gx: 282, gy: 8, gz: 6 },
        { gx: 322, gy: 8, gz: -6 },
        { gx: 356, gy: 8, gz: 6 }
    ];
    for (const sp of ch5BlazeSpawners) {
        const wallDir = sp.gz < 0 ? -1 : 1;
        setG(sp.gx, sp.gy - 1, sp.gz, 'nether_brick');
        setG(sp.gx, sp.gy - 1, sp.gz + wallDir, 'nether_brick');
        setG(sp.gx, sp.gy, sp.gz + wallDir, 'nether_brick');
        setG(sp.gx, sp.gy + 1, sp.gz + wallDir, 'glowstone');
        delG(sp.gx, sp.gy, sp.gz);
        setG(sp.gx, sp.gy, sp.gz, 'spawner', { type: 'blaze' });
        spawners.push({
            x: sp.gx * BLOCK_SIZE,
            y: sp.gy * BLOCK_SIZE,
            z: sp.gz * BLOCK_SIZE,
            dim,
            timer: 0,
            mobType: 'blaze'
        });
    }

    // 7d. Mirrored Second Dash Gate at the 2-Block Drop (gx = 380, floor gy = 2)
    // Players running east off gx = 379 (gy = 4) sail cleanly over gx = 380 without triggering it!
    buildVaultedCavernSlice(380, 10, 2, 17, true);
    for (let gz = -9; gz <= 9; gz++) {
        setG(380, 0, gz, 'garden_cliff_stone');
        setG(380, 1, gz, 'garden_cliff_stone');
        setG(380, 2, gz, 'garden_marble');
    }
    buildDashGate(380, 2, 10, 14);

    // 7e. Cavern Exit Landing Terrace (gx = 381..392, floor gy = 2)
    for (let gx = 381; gx <= 392; gx++) {
        buildVaultedCavernSlice(gx, 9, 2, 15, gx === 386 || gx === 392);
        for (let gz = -8; gz <= 8; gz++) {
            const absZ = Math.abs(gz);
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            const isPath = (gz >= -2 && gz <= 1);
            setG(gx, 2, gz, isPath ? 'garden_marble' : 'garden_pink_grass');
            if (!isPath && absZ <= 7) {
                const r = gardenHash(gx, 83, gz);
                if (r > 0.88) setG(gx, 3, gz, 'flower_golden');
                else if (r > 0.78) setG(gx, 3, gz, 'flower_pink');
            }
        }
    }
    for (const lz of [-3, 2]) {
        setG(385, 3, lz, 'garden_marble'); setG(385, 4, lz, 'fence'); setG(385, 5, lz, 'lantern');
        setG(390, 3, lz, 'garden_marble'); setG(390, 4, lz, 'fence'); setG(390, 5, lz, 'lantern');
    }
    // Reward chest off to the side of the exit terrace
    setG(388, 2, -6, 'garden_marble');
    setG(388, 3, -6, 'deltarune_chest');
    setG(387, 3, -6, 'flower_golden');
    setG(389, 3, -6, 'flower_golden');

    // Open cavern exit archway at gx = 393 + exterior wall decor
    for (let gz = -9; gz <= 9; gz++) {
        const absZ = Math.abs(gz);
        const curveDrop = Math.floor((absZ * absZ) / (9 * 9) * 4);
        const wallTop = Math.max(9, 15 - curveDrop);
        for (let gy = 1; gy <= wallTop; gy++) {
            const isDoorGap = (gz >= -2 && gz <= 1 && gy >= 3 && gy <= 7);
            const isArchFrame = ((gz === -3 || gz === 2) && gy >= 2 && gy <= 8) || (gz >= -3 && gz <= 2 && gy === 8);
            const isButtress = (absZ === 6) && gy >= 3 && gy <= wallTop - 1;
            if (isDoorGap) continue;
            else if (isArchFrame || isButtress) setG(393, gy, gz, 'garden_marble');
            else setG(393, gy, gz, 'garden_cliff_stone');
        }
        setG(393, wallTop + 1, gz, absZ % 2 === 0 ? 'cherry_leaves' : 'garden_pink_grass');
    }
    setG(393, 7, 0, 'lantern');

    // Exterior exit sill & bridge onto Zone 9 Overlook Island (gx = 394..398)
    for (let gx = 394; gx <= 398; gx++) {
        for (let gz = -3; gz <= 2; gz++) {
            const isEdge = (gz === -3 || gz === 2);
            setG(gx, 1, gz, 'garden_cliff_stone');
            setG(gx, 2, gz, isEdge ? 'wood' : (gx % 2 === 0 ? 'wooden_slab' : 'garden_marble'));
            if (isEdge) {
                setG(gx, 3, gz, 'fence');
                if (gx === 394 || gx === 398) setG(gx, 4, gz, 'lantern');
            }
        }
    }
    for (let gz = -4; gz <= 4; gz++) {
        if (gardenHash(394, 96, gz) > 0.5) {
            setG(394, 9, gz, 'cherry_leaves');
            setG(394, 8, gz, 'vine');
        }
    }

    // 8. Zone 9: Post-Cavern Overlook Platform (gx = 399..417, gz = -9..9)
    const islCx = 408, islCz = 0, islR = 9;
    for (let dx = -islR; dx <= islR; dx++) {
        for (let dy = -6; dy <= 0; dy++) {
            for (let dz = -islR; dz <= islR; dz++) {
                const dist = Math.hypot(dx, dz) + Math.abs(dy) * 0.9;
                if (dist > islR + 0.3) continue;
                const wx = islCx + dx, wy = 2 + dy, wz = islCz + dz;
                if (dy === 0) {
                    const isPlaza = Math.hypot(dx, dz) <= 5.2 || (dx < 0 && dz >= -2 && dz <= 1);
                    setG(wx, wy, wz, isPlaza ? 'garden_marble' : 'garden_pink_grass');
                    if (!isPlaza && Math.hypot(dx, dz) > 5.8 && Math.hypot(dx, dz) < 8.6) {
                        const r = gardenHash(wx, 101, wz);
                        if (r > 0.88) setG(wx, wy + 1, wz, 'flower_golden');
                        else if (r > 0.78) setG(wx, wy + 1, wz, 'flower_pink');
                        else if (r > 0.72) setG(wx, wy + 1, wz, 'flower_pale');
                    }
                } else {
                    setG(wx, wy, wz, 'garden_cliff_stone');
                }
                if (dy === -5 && gardenHash(wx, 102, wz) < 0.28) {
                    const vLen = 2 + Math.floor(gardenHash(wx, 103, wz) * 3);
                    for (let v = 1; v <= vLen; v++) setG(wx, wy - v, wz, 'vine');
                }
            }
        }
    }
    // Blossom trees & lanterns framing the platform
    buildGardenTree(403, 2, -7, true);
    buildGardenTree(403, 2, 7, false);
    buildGardenTree(413, 2, -6, false);
    buildGardenTree(413, 2, 6, true);
    for (const [lx, lz] of [[402, -3], [402, 2], [412, -3], [412, 3]]) {
        setG(lx, 3, lz, 'garden_marble');
        setG(lx, 4, lz, 'fence');
        setG(lx, 5, lz, 'lantern');
    }

    // Deltarune Save Point on central radiant dais at (408, 3, 0)
    setG(408, 2, 0, 'glowstone');
    setG(408, 3, 0, 'save_point');

    // Two Peaceful (non-hostile) Floradinns standing on the platform
    const pf1 = spawnMob('floradinn', 404 * BLOCK_SIZE, 3 * BLOCK_SIZE, -4 * BLOCK_SIZE, dim);
    pf1.isPeaceful = true;
    const pf2 = spawnMob('floradinn', 404 * BLOCK_SIZE, 3 * BLOCK_SIZE, 4 * BLOCK_SIZE, dim);
    pf2.isPeaceful = true;

    // 4c. RIGHT (+Z): Corridor + 2-Block Ledge into the Sunken Flower Chicken Room
    for (let gz = 8; gz <= 13; gz++) {
        for (let gx = 88; gx <= 94; gx++) {
            const isWall = (gx === 88 || gx === 94);
            setG(gx, 0, gz, 'garden_cliff_stone');
            setG(gx, 1, gz, 'garden_cliff_stone');
            setG(gx, 2, gz, 'garden_marble');
            if (isWall) {
                for (let wy = 3; wy <= 6; wy++) setG(gx, wy, gz, wy === 6 ? 'garden_marble' : 'garden_cliff_stone');
            }
        }
        setG(89, 5, 11, 'lantern');
        setG(93, 5, 11, 'lantern');
    }

    // Sunken Chicken Room: interior gx = 85..97, gz = 14..26, floor at gy = 0 (2 blocks below corridor gy = 2!)
    for (let gx = 84; gx <= 98; gx++) {
        for (let gz = 13; gz <= 27; gz++) {
            const isWall = (gx === 84 || gx === 98 || gz === 27 || (gz === 13 && (gx < 89 || gx > 93)));
            const isDoorLedge = (gz === 13 && gx >= 89 && gx <= 93);
            setG(gx, -1, gz, 'garden_cliff_stone');
            if (isDoorLedge) {
                // 2-block high step up from gy=0 floor to gy=2 corridor (gy=0,1,2 solid; gy=3..5 open doorway)
                setG(gx, 0, gz, 'garden_cliff_stone');
                setG(gx, 1, gz, 'garden_cliff_stone');
                setG(gx, 2, gz, 'garden_marble');
                setG(gx, 6, gz, 'garden_marble');
                setG(gx, 7, gz, 'cherry_leaves');
            } else if (isWall) {
                for (let wy = 0; wy <= 6; wy++) setG(gx, wy, gz, wy === 6 ? 'garden_marble' : 'garden_cliff_stone');
                setG(gx, 7, gz, 'cherry_leaves');
            } else {
                const isCorner = (gx <= 85 || gx >= 97) && (gz <= 15 || gz >= 25);
                setG(gx, 0, gz, (gx + gz) % 4 === 0 ? 'garden_pink_grass' : 'grass');
                if (isCorner) {
                    setG(gx, 1, gz, 'garden_marble');
                    setG(gx, 2, gz, 'lantern');
                } else {
                    const r = gardenHash(gx, 31, gz);
                    if (r > 0.90) setG(gx, 1, gz, 'flower_golden');
                    else if (r > 0.80) setG(gx, 1, gz, 'flower_pink');
                    else if (r > 0.72) setG(gx, 1, gz, 'flower_white');
                }
            }
        }
    }

    // Spawn Turk on Flower Market Island & the single Flower Chicken in the sunken room
    spawnMob('turk', mktCx * BLOCK_SIZE, (mktY + 1) * BLOCK_SIZE, -30 * BLOCK_SIZE, dim);
    spawnMob('flower_chicken', 91 * BLOCK_SIZE, 1 * BLOCK_SIZE, 20 * BLOCK_SIZE, dim);

    // Ensure east approach from Zone 9 onto the Crossing Bridge is clear
    for (let gx = 413; gx <= 417; gx++) {
        for (let gz = -2; gz <= 2; gz++) {
            delG(gx, 3, gz);
            setG(gx, 2, gz, 'garden_marble');
        }
    }

    // 9. Zone 10: The Crossing Bridge (gx = 418..439) & The Chest Desert (gx = 440..522, gz = -42..42)
    for (let gx = 418; gx <= 439; gx++) {
        const intoDesert = gx >= 430;
        for (let gz = -2; gz <= 2; gz++) {
            const isEdge = Math.abs(gz) === 2;
            setG(gx, 1, gz, intoDesert ? 'sandstone' : 'garden_cliff_stone');
            if (isEdge) {
                setG(gx, 2, gz, intoDesert ? 'sandstone' : 'wood');
                setG(gx, 3, gz, 'fence');
                if (gx % 6 === 0) setG(gx, 4, gz, 'lantern');
            } else {
                setG(gx, 2, gz, intoDesert ? (gx % 2 === 0 ? 'sandstone' : 'sand') : (gx % 2 === 0 ? 'wooden_slab' : 'garden_marble'));
            }
        }
    }

    // Generate sprawling rolling desert dunes
    for (let gx = 440; gx <= 522; gx++) {
        for (let gz = -42; gz <= 42; gz++) {
            const surfY = getChestDesertHeight(gx, gz);
            setG(gx, surfY, gz, 'sand');
            setG(gx, surfY - 1, gz, 'sand');
            for (let sy = surfY - 2; sy >= -3; sy--) {
                setG(gx, sy, gz, 'sandstone');
            }
        }
    }

    // Weathered Sandstone Ruin outcrop (east-southeast of landing) with a buried Emerald block underneath
    const ruinBaseY = getChestDesertHeight(470, 17);
    for (let rx = 467; rx <= 473; rx++) {
        for (let rz = 14; rz <= 20; rz++) {
            for (let fy = -2; fy <= ruinBaseY; fy++) setG(rx, fy, rz, 'sandstone');
            const isPerim = (rx === 467 || rx === 473 || rz === 14 || rz === 20);
            const isDoor = (rx === 467 && Math.abs(rz - 17) <= 1);
            if (isPerim && !isDoor) {
                const wallH = 2 + Math.floor(gardenHash(rx, 118, rz) * 3);
                for (let wy = 1; wy <= wallH; wy++) setG(rx, ruinBaseY + wy, rz, 'sandstone');
            }
        }
    }
    setG(470, ruinBaseY - 2, 17, 'emerald');

    // Ruined Nether Portal in the Chest Desert (incomplete frame with only 7 obsidian — needs Tier 2 obsidian to finish)
    const rpX = 492, rpZ = -24;
    const rpBaseY = getChestDesertHeight(rpX, rpZ);
    for (let dx = -4; dx <= 4; dx++) {
        for (let dz = -4; dz <= 4; dz++) {
            const dist = Math.hypot(dx, dz);
            if (dist > 4.2) continue;
            const wx = rpX + dx, wz = rpZ + dz;
            for (let fy = -2; fy < rpBaseY; fy++) setG(wx, fy, wz, 'sandstone');
            delG(wx, rpBaseY + 1, wz); delG(wx, rpBaseY + 2, wz);
            const h = gardenHash(wx, 129, wz);
            if (dist <= 2.3) {
                setG(wx, rpBaseY, wz, h > 0.72 ? 'magma' : (h > 0.3 ? 'netherrack' : 'nether_brick'));
            } else {
                setG(wx, rpBaseY, wz, h > 0.55 ? 'netherrack' : (h > 0.25 ? 'cobblestone' : 'sandstone'));
            }
        }
    }
    // Incomplete 4x5 Obsidian frame (7 obsidian blocks total: base 2, left pillar 2, right pillar 2, top 1)
    setG(rpX, rpBaseY + 1, rpZ - 1, 'obsidian');
    setG(rpX, rpBaseY + 1, rpZ, 'obsidian');
    setG(rpX, rpBaseY + 2, rpZ - 2, 'obsidian');
    setG(rpX, rpBaseY + 3, rpZ - 2, 'obsidian');
    setG(rpX, rpBaseY + 2, rpZ + 1, 'obsidian');
    setG(rpX, rpBaseY + 3, rpZ + 1, 'obsidian');
    setG(rpX, rpBaseY + 5, rpZ, 'obsidian');
    // Decorative ruined masonry & golden accents (no extra obsidian)
    setG(rpX, rpBaseY + 1, rpZ - 2, 'nether_brick');
    setG(rpX, rpBaseY + 1, rpZ + 1, 'nether_brick');
    setG(rpX, rpBaseY + 4, rpZ + 1, 'nether_brick');
    setG(rpX - 2, rpBaseY + 1, rpZ - 2, 'cobblestone');
    setG(rpX - 2, rpBaseY + 2, rpZ - 2, 'lantern');
    setG(rpX + 2, rpBaseY + 1, rpZ + 2, 'nether_brick');
    setG(rpX + 2, rpBaseY + 2, rpZ + 2, 'potent_sulfur');

    // Scattered Cacti & Dead Bushes across the dunes (avoiding bridge landing, ruins, ruined portal, & giant chest pads)
    for (let gx = 444; gx <= 519; gx++) {
        for (let gz = -39; gz <= 39; gz++) {
            if (gx <= 448 && Math.abs(gz) <= 5) continue;
            if (gx >= 466 && gx <= 474 && gz >= 13 && gz <= 21) continue;
            if (gx >= 487 && gx <= 497 && gz >= -29 && gz <= -19) continue;
            const nearChest = CH5_GIANT_CHEST_SPECS.some(c => !c.floating && Math.abs(gx - c.gx) <= 4 && Math.abs(gz - c.gz) <= 4);
            if (nearChest) continue;

            const surfY = getChestDesertHeight(gx, gz);
            const r = gardenHash(gx, 112, gz);
            if (r > 0.986) {
                const ch = 2 + Math.floor(gardenHash(gx, 113, gz) * 2);
                for (let cy = 1; cy <= ch; cy++) setG(gx, surfY + cy, gz, 'cactus');
            } else if (r > 0.968) {
                setG(gx, surfY + 1, gz, 'dead_bush');
            }
        }
    }

    // Massive 3x3x3 Oversized Chests (grounded on dunes + floating in the sky)
    CH5_GIANT_CHEST_SPECS.forEach((spec, chestIdx) => {
        const baseY = spec.floating ? spec.gy : (getChestDesertHeight(spec.gx, spec.gz) + 1);
        if (!spec.floating) {
            for (let dx = -2; dx <= 2; dx++) {
                for (let dz = -2; dz <= 2; dz++) {
                    delG(spec.gx + dx, baseY, spec.gz + dz);
                    delG(spec.gx + dx, baseY + 1, spec.gz + dz);
                    if (Math.abs(dx) <= 1 && Math.abs(dz) <= 1) {
                        setG(spec.gx + dx, baseY - 1, spec.gz + dz, 'sand');
                        setG(spec.gx + dx, baseY - 2, spec.gz + dz, 'sandstone');
                    }
                }
            }
        }
        for (let dx = -1; dx <= 1; dx++) {
            for (let dy = 0; dy <= 2; dy++) {
                for (let dz = -1; dz <= 1; dz++) {
                    setG(spec.gx + dx, baseY + dy, spec.gz + dz, 'giant_chest', { chestIdx });
                }
            }
        }
    });

    // Singular buried Condensed Lapis hidden deep under the Chest Desert sand (revealed when holding Lapis)
    let clGx = 462, clGz = -8;
    for (let attempt = 0; attempt < 60; attempt++) {
        const tx = 446 + Math.floor(Math.random() * 70);
        const tz = -34 + Math.floor(Math.random() * 69);
        if (tx <= 450 && Math.abs(tz) <= 6) continue;
        if (tx >= 465 && tx <= 475 && tz >= 12 && tz <= 22) continue;
        if (tx >= 486 && tx <= 498 && tz >= -30 && tz <= -18) continue;
        if (CH5_GIANT_CHEST_SPECS.some(c => !c.floating && Math.abs(tx - c.gx) <= 4 && Math.abs(tz - c.gz) <= 4)) continue;
        clGx = tx; clGz = tz;
        break;
    }
    setG(clGx, -2, clGz, 'condensed_lapis');

    // 10. Zone 11: Off-Shore Sandy Island & Mysterious Statue #1 (gx = 472..488, gz = -43..-64)
    // Shallow sandbar stepping-stones linking the northern Chest Desert coast to the island
    for (let gz = -43; gz >= -50; gz--) {
        for (let gx = 479; gx <= 481; gx++) {
            if (gz % 2 === 0 || gx === 480) {
                setG(gx, 1, gz, 'sandstone');
                setG(gx, 2, gz, 'sand');
            }
        }
    }
    const sIslCx = 480, sIslCz = -57, sIslR = 7;
    for (let dx = -sIslR; dx <= sIslR; dx++) {
        for (let dy = -5; dy <= 0; dy++) {
            for (let dz = -sIslR; dz <= sIslR; dz++) {
                const dist = Math.hypot(dx, dz) + Math.abs(dy) * 0.85;
                if (dist > sIslR + 0.3) continue;
                const wx = sIslCx + dx, wy = 2 + dy, wz = sIslCz + dz;
                setG(wx, wy, wz, dy === 0 ? 'sand' : (dy === -1 ? 'sand' : 'sandstone'));
            }
        }
    }
    // Sandstone altar pedestal & Mysterious Statue #1 overlooking the void at (480, 4, -62)
    for (let px = 479; px <= 481; px++) {
        for (let pz = -63; pz <= -61; pz++) {
            setG(px, 2, pz, 'sandstone');
        }
    }
    setG(480, 3, -62, 'sandstone');
    setG(480, 4, -62, 'mysterious_statue', { active: false, facing: 'north' });
    setG(476, 3, -55, 'cactus'); setG(476, 4, -55, 'cactus');
    setG(484, 3, -56, 'dead_bush');
    setG(477, 3, -60, 'lantern'); setG(483, 3, -60, 'lantern');

    // 11. Zone 12: The Dark Jungle (gx = 434..526, gz = -130..-170)
    const buildDarkJungleTree = (tx, ty, tz, height = 11) => {
        // Thick gnarled trunk base + tall dark emerald trunk
        for (const [ox, oz] of [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
            const rootH = (ox === 0 && oz === 0) ? height : Math.min(3, 1 + Math.floor(gardenHash(tx + ox, 141, tz + oz) * 3));
            for (let y = 1; y <= rootH; y++) setG(tx + ox, ty + y, tz + oz, 'jungle_tree_log');
        }
        // Broad layered jungle leaf fronds (mid-boughs + high canopy)
        const boughLevels = [
            { yOff: Math.floor(height * 0.55), rad: 3 },
            { yOff: height - 1, rad: 4 },
            { yOff: height, rad: 3 },
            { yOff: height + 1, rad: 2 }
        ];
        for (const lvl of boughLevels) {
            for (let lx = -lvl.rad; lx <= lvl.rad; lx++) {
                for (let lz = -lvl.rad; lz <= lvl.rad; lz++) {
                    if (Math.hypot(lx, lz) > lvl.rad + 0.35) continue;
                    if (lx === 0 && lz === 0 && lvl.yOff < height) continue;
                    setG(tx + lx, ty + lvl.yOff, tz + lz, 'jungle_tree_leaves');
                }
            }
        }
        // Dangling Dark Jungle talismans/charms hanging from lower boughs
        const charmSpots = [[2, 1], [-2, -1]];
        for (const [cxOff, czOff] of charmSpots) {
            if (gardenHash(tx + cxOff, 143, tz + czOff) > 0.3) {
                const cy = ty + Math.floor(height * 0.55) - 1;
                delG(tx + cxOff, cy, tz + czOff);
                setG(tx + cxOff, cy, tz + czOff, 'jungle_charm');
            }
        }
    };

    // Central Dark Jungle Sanctuary Plaza (gx = 466..494, gz = -130..-164)
    for (let gx = 466; gx <= 494; gx++) {
        for (let gz = -164; gz <= -130; gz++) {
            setG(gx, -2, gz, 'jungle_dark_brick');
            setG(gx, -1, gz, 'jungle_dark_brick');
            setG(gx, 0, gz, 'jungle_dark_brick');
            setG(gx, 1, gz, 'jungle_dark_brick');
            setG(gx, 2, gz, 'jungle_dark_grass');
        }
    }

    // Dark Jungle Entrance Save Point on a slate-framed dais just past the parkour landing
    for (let dx = -1; dx <= 1; dx++) {
        for (let dz = -1; dz <= 1; dz++) {
            setG(480 + dx, 2, -134 + dz, (dx === 0 && dz === 0) ? 'glowstone' : 'jungle_stair_slate');
        }
    }
    setG(480, 3, -134, 'save_point');
    // Tall purple-black Dark Brick back & side cliff walls framing the sanctuary
    for (let gx = 466; gx <= 494; gx++) {
        for (let wy = 3; wy <= 14; wy++) {
            setG(gx, wy, -164, 'jungle_dark_brick');
        }
    }
    for (let gz = -164; gz <= -132; gz++) {
        const inBranchCorridor = (gz >= -155 && gz <= -147);
        const inOneWayDrop = (gz >= -134 && gz <= -131);
        if (!inBranchCorridor) {
            for (let wy = 3; wy <= 12; wy++) {
                if (!(inOneWayDrop && wy >= 7 && wy <= 10)) {
                    setG(466, wy, gz, 'jungle_dark_brick');
                }
                setG(494, wy, gz, 'jungle_dark_brick');
            }
        }
    }

    // Stepped Striped-Slate Dais & Raised Spiky-Grass Pedestal for Mysterious Statue #2 (matching screenshot)
    for (let gx = 477; gx <= 483; gx++) {
        // Front striped slate terrace steps (gz = -144..-147)
        setG(gx, 3, -144, 'jungle_stair_slate');
        setG(gx, 3, -145, 'jungle_stair_slate');
        setG(gx, 4, -146, 'jungle_stair_slate');
        setG(gx, 4, -147, 'jungle_stair_slate');
        // Raised spiky dark-grass dais behind the steps (gz = -148..-152)
        for (let gz = -152; gz <= -148; gz++) {
            setG(gx, 3, gz, 'jungle_dark_brick');
            setG(gx, 4, gz, 'jungle_dark_grass');
        }
    }
    setG(480, 5, -149, 'mysterious_statue', { active: false, facing: 'south' });
    // Dangling jungle charms flanking the statue dais
    setG(474, 6, -147, 'jungle_charm');
    setG(485, 8, -147, 'jungle_charm');

    // Towering Dark Jungle Trees around the central sanctuary
    buildDarkJungleTree(471, 2, -138, 12);
    buildDarkJungleTree(489, 2, -138, 11);
    buildDarkJungleTree(471, 2, -159, 13);
    buildDarkJungleTree(489, 2, -159, 12);

    // 11a. RIGHT PATH (+X: gx = 495..528, gz = -141..-161) -> Hostile Floradinn Clearing
    for (let gx = 495; gx <= 528; gx++) {
        const isArena = gx >= 506;
        const halfZ = isArena ? 10 : 5;
        for (let dz = -halfZ; dz <= halfZ; dz++) {
            const gz = -151 + dz;
            for (let by = -2; by <= 1; by++) setG(gx, by, gz, 'jungle_dark_brick');
            setG(gx, 2, gz, 'jungle_dark_grass');
        }
    }
    // Build trees cleanly inside the arena first so perimeter walls are never punched open
    buildDarkJungleTree(511, 2, -145, 11);
    buildDarkJungleTree(511, 2, -157, 11);
    buildDarkJungleTree(523, 2, -145, 12);
    buildDarkJungleTree(523, 2, -157, 12);
    // Seal all corridor & arena perimeter walls (including the gx = 506 widening cheeks!)
    for (let gx = 495; gx <= 528; gx++) {
        const isArena = gx >= 506;
        const halfZ = isArena ? 10 : 5;
        for (let dz = -halfZ; dz <= halfZ; dz++) {
            const gz = -151 + dz;
            const isSideWall = Math.abs(dz) === halfZ;
            const isBackWall = gx === 528;
            const isWideningCheek = (gx === 506 && Math.abs(dz) >= 5);
            if (isSideWall || isBackWall || isWideningCheek) {
                for (let wy = 3; wy <= 12; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
            }
        }
    }
    setG(508, 6, -151, 'jungle_charm');
    setG(520, 6, -147, 'jungle_charm');
    // Hostile Floradinn guarding the Right Path clearing
    spawnMob('floradinn', 516 * BLOCK_SIZE, 3 * BLOCK_SIZE, -151 * BLOCK_SIZE, dim);

    // 11a-ii. CONTINUATION OF FLORADINN PATH: Left Turn (-Z) Long Hallway & Giant Colosseum
    // Carve wide left-turn archway through the North wall of the Floradinn clearing (gx = 513..521, gz = -161)
    for (let gx = 513; gx <= 521; gx++) {
        setG(gx, 2, -161, (gx >= 515 && gx <= 519 && gx % 2 === 1) ? 'jungle_stair_slate' : 'jungle_dark_grass');
        for (let wy = 3; wy <= 9; wy++) delG(gx, wy, -161);
    }
    for (let wy = 3; wy <= 14; wy++) {
        setG(505, wy, -161, 'jungle_dark_brick');
        setG(529, wy, -161, 'jungle_dark_brick');
    }

    // Chasm Hallway (gx = 505..529, gz = -162..-228): open void gorge with rough fractured cliff edges & waterfall
    // South fractured cliff lip (Floradinn-path end: gz = -162..-166)
    for (let gx = 506; gx <= 528; gx++) {
        const isRiverChannel = (gx >= 516 && gx <= 518);
        const edgeExtend = isRiverChannel
            ? 2
            : 1 + Math.floor(gardenHash(gx, 162, 1) * 4) + (Math.abs(gx - 517) > 8 ? 1 : 0);
        for (let step = 0; step < edgeExtend; step++) {
            const gz = -162 - step;
            const depth = Math.max(0, 3 - step - Math.floor(gardenHash(gx, 163, gz) * 2));
            for (let by = 2 - depth; by <= 1; by++) setG(gx, by, gz, 'jungle_dark_brick');
            const isCenterWalk = (gx >= 514 && gx <= 520);
            setG(gx, 2, gz, (isCenterWalk && (gx + gz) % 3 === 0) ? 'jungle_stair_slate' : 'jungle_dark_grass');
            if (step === edgeExtend - 1 && !isRiverChannel && gardenHash(gx, 164, gz) > 0.45) {
                const vLen = 2 + Math.floor(gardenHash(gx, 165, gz) * 4);
                for (let v = 1; v <= vLen; v++) setG(gx, 2 - depth - v, gz, 'vine');
            }
        }
    }

    // Cyan waterfall pouring off the Floradinn-path fractured cliff edge down into the void
    for (let gx = 515; gx <= 519; gx++) {
        const isStream = (gx >= 516 && gx <= 518);
        for (let gz = -160; gz >= -163; gz--) {
            if (isStream) {
                setG(gx, 1, gz, 'obsidian');
                setG(gx, 2, gz, 'garden_cyan_water', { level: 8 });
                delG(gx, 3, gz);
            } else {
                setG(gx, 1, gz, 'jungle_dark_brick');
                setG(gx, 2, gz, 'jungle_stair_slate');
                if (gz === -162) setG(gx, 3, gz, 'jungle_dark_brick');
            }
        }
        if (isStream) {
            const dropDepth = (gx === 517) ? -22 : -18;
            for (let wy = 2; wy >= dropDepth; wy--) {
                setG(gx, wy, -164, 'garden_cyan_water', { level: 8 });
            }
        }
    }

    // North fractured cliff lip (Colosseum-entrance end: gz = -225..-228)
    for (let gx = 506; gx <= 528; gx++) {
        const colExtend = 1 + Math.floor(gardenHash(gx, 228, 2) * 3) + (Math.abs(gx - 517) <= 5 ? 1 : 0);
        for (let step = 0; step < colExtend; step++) {
            const gz = -228 + step;
            const topY = gz <= -227 ? 4 : 3;
            const depth = Math.max(0, 3 - step);
            for (let by = topY - depth; by < topY; by++) setG(gx, by, gz, 'jungle_dark_brick');
            setG(gx, topY, gz, (step === colExtend - 1 && gardenHash(gx, 229, gz) > 0.5) ? 'jungle_dark_grass' : 'jungle_stair_slate');
            if (step === colExtend - 1 && gardenHash(gx, 230, gz) > 0.5) {
                const vLen = 2 + Math.floor(gardenHash(gx, 231, gz) * 4);
                for (let v = 1; v <= vLen; v++) setG(gx, topY - depth - v, gz, 'vine');
            }
        }
    }
    // Tall Dark Jungle Trees & Hanging Charms flanking the long hallway
    for (const tz of [-170, -184, -198, -212]) {
        buildDarkJungleTree(509, 2, tz, 12);
        buildDarkJungleTree(525, 2, tz, 12);
        setG(513, 7, tz, 'jungle_charm');
        setG(521, 7, tz, 'jungle_charm');
    }
    // 3 Deltarune Chest Shrines tucked along the tree-lined hallway
    const hallChests = [
        { gx: 508, gz: -177, dir: 1 },
        { gx: 526, gz: -191, dir: -1 },
        { gx: 508, gz: -205, dir: 1 }
    ];
    for (const hc of hallChests) {
        for (let dz = -1; dz <= 1; dz++) {
            setG(hc.gx, 2, hc.gz + dz, 'jungle_stair_slate');
            delG(hc.gx, 3, hc.gz + dz);
            delG(hc.gx, 4, hc.gz + dz);
        }
        setG(hc.gx, 3, hc.gz, 'deltarune_chest');
        setG(hc.gx, 3, hc.gz - 1, 'lantern');
        setG(hc.gx, 3, hc.gz + 1, 'flower_golden');
    }
    // Seal outer hallway walls AFTER trees so leaves never punch void holes
    for (let gz = -162; gz >= -228; gz--) {
        for (let wy = 3; wy <= 14; wy++) {
            setG(505, wy, gz, 'jungle_dark_brick');
            setG(529, wy, gz, 'jungle_dark_brick');
        }
    }

    // Giant Colosseum Amphitheater Bowl (center gx = 517, gz = -288, outer radius = 32)
    const colCx = 517, colCz = -288;
    for (let gx = colCx - 33; gx <= colCx + 33; gx++) {
        for (let gz = colCz - 33; gz <= colCz + 33; gz++) {
            const dx = gx - colCx, dz = gz - colCz;
            const dist = Math.hypot(dx, dz);
            if (dist > 32.5) continue;

            for (let by = 0; by <= 3; by++) {
                setG(gx, by, gz, by === 3 ? 'obsidian' : 'jungle_dark_brick');
            }

            if (dist <= 22.0) {
                // Arena combat floor (gy = 4) with marble rings & recessed perimeter lava moat
                const nearEntranceOrExit = (Math.abs(dx) <= 7 && Math.abs(dz) > 14);
                const nearBeamDais = (Math.hypot(dx, gz - (-299)) <= 5.5);
                const inPerimeterLava = (dist >= 19.8 && dist <= 21.2 && !nearEntranceOrExit && !nearBeamDais);

                if (inPerimeterLava) {
                    setG(gx, 2, gz, 'obsidian');
                    setG(gx, 3, gz, 'lava', { level: 8 });
                    delG(gx, 4, gz);
                } else {
                    const isRing = Math.abs(dist - 10.5) < 0.7 || Math.abs(dist - 18.2) < 0.7;
                    const isAxis = (Math.abs(dx) <= 1 || Math.abs(dz) <= 1) && dist < 18.2;
                    setG(gx, 4, gz, (isRing || isAxis) ? 'garden_marble' : ((gx + gz) % 4 === 0 ? 'obsidian' : 'jungle_stair_slate'));
                }
            } else if (dist <= 29.5) {
                // Stepped Roman seating tiers rising from gy = 5..17
                const tierTop = 5 + Math.floor((dist - 22.0) * 1.6);
                for (let wy = 4; wy < tierTop; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
                const isAisle = (Math.abs(dx) <= 1 || Math.abs(dz) <= 1);
                setG(gx, tierTop, gz, isAisle ? 'garden_marble' : 'jungle_stair_slate');
            } else {
                // Monumental outer Colosseum crown wall & colonnade (up to gy = 24)
                const ang = Math.atan2(dz, dx);
                const degSlot = Math.round(((ang + Math.PI) / (Math.PI * 2)) * 24);
                const isPilaster = Math.abs((((ang + Math.PI) / (Math.PI * 2)) * 24) - degSlot) < 0.14;
                for (let wy = 4; wy <= 24; wy++) {
                    if (wy === 23) setG(gx, wy, gz, (degSlot % 2 === 0) ? 'cinnabar' : 'potent_sulfur');
                    else if (isPilaster && wy >= 16 && wy <= 22) setG(gx, wy, gz, 'garden_marble');
                    else setG(gx, wy, gz, 'jungle_dark_brick');
                }
                if (isPilaster && dist <= 30.6) setG(gx, 18, gz, 'lantern');
            }
        }
    }

    // Pillar of Light Altar Dais behind Flowery at (517, 4, -299)
    for (let dx = -4; dx <= 4; dx++) {
        for (let dz = -4; dz <= 4; dz++) {
            const d = Math.hypot(dx, dz);
            if (d > 4.3) continue;
            const wx = 517 + dx, wz = -299 + dz;
            setG(wx, 3, wz, 'obsidian');
            setG(wx, 4, wz, d <= 2.2 ? 'glowstone' : 'garden_marble');
            if (Math.abs(dx) === 3 && Math.abs(dz) === 3) {
                setG(wx, 5, wz, 'garden_marble');
                setG(wx, 6, wz, 'lantern');
            }
        }
    }

    // Massive Colosseum Entrance Facade & Lava-Grooved Entrance Hall (gx = 504..530, gz = -229..-266)
    // Monumental front facade at gz = -229 sealing the hallway transition
    for (let gx = 499; gx <= 535; gx++) {
        const absDx = Math.abs(gx - 517);
        const facadeTop = Math.max(15, 24 - Math.floor(absDx * 0.45));
        for (let wy = 0; wy <= facadeTop; wy++) {
            if (absDx <= 5 && wy >= 5 && wy <= 17) continue; // Massive 11x13 open entrance portal
            const isGrandPillar = (absDx === 6 || absDx === 7 || absDx === 12);
            const isArchCrown = (absDx <= 7 && (wy === 18 || wy === 19));
            if (isArchCrown) setG(gx, wy, -229, wy === 19 ? 'potent_sulfur' : 'cinnabar');
            else if (isGrandPillar && wy >= 4) setG(gx, wy, -229, 'garden_marble');
            else setG(gx, wy, -229, 'jungle_dark_brick');
        }
    }
    setG(511, 6, -228, 'lantern'); setG(523, 6, -228, 'lantern');
    setG(517, 17, -229, 'glowstone');

    // Vaulted Entrance Hall with Recessed Floor Lava Grooves (gz = -230..-257)
    for (let gz = -230; gz >= -257; gz--) {
        const isRib = (gz % 6 === 0);
        for (let gx = 504; gx <= 530; gx++) {
            const absDx = Math.abs(gx - 517);
            // Solid obsidian/dark-brick subfloor hermetically sealing the gy=3 lava grooves
            for (let by = 0; by <= 3; by++) {
                setG(gx, by, gz, by >= 2 ? 'obsidian' : 'jungle_dark_brick');
            }

            if (absDx === 13) {
                // Outer hall walls
                for (let wy = 4; wy <= 20; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
            } else {
                // Clear hall interior air (gy = 5..19) & build vaulted roof (gy = 20..21)
                for (let wy = 5; wy <= 19; wy++) delG(gx, wy, gz);
                setG(gx, 20, gz, isRib ? 'garden_marble' : 'jungle_dark_brick');
                setG(gx, 21, gz, 'jungle_dark_brick');

                // Recessed Lava Floor Grooves along both sides of the central walkway + lateral ribs
                const inLongGroove = (absDx >= 6 && absDx <= 8 && gz <= -232 && gz >= -256);
                const inCrossGroove = (absDx >= 9 && absDx <= 11 && (gz === -235 || gz === -241 || gz === -247 || gz === -253));

                if (inLongGroove || inCrossGroove) {
                    setG(gx, 3, gz, 'lava', { level: 8 });
                    delG(gx, 4, gz);
                } else if (absDx <= 5) {
                    setG(gx, 4, gz, absDx <= 2 ? 'garden_marble' : (absDx === 5 ? 'obsidian' : 'jungle_stair_slate'));
                } else {
                    setG(gx, 4, gz, 'jungle_stair_slate');
                }

                // Interior colonnade pillars & hanging hall chandeliers
                if (isRib && absDx === 11) {
                    for (let py = 5; py <= 19; py++) setG(gx, py, gz, 'garden_marble');
                }
                if (isRib && absDx === 0) {
                    setG(517, 19, gz, 'chain');
                    setG(517, 18, gz, 'lantern');
                }
            }
        }
    }
    // Carve clean breakthrough from Entrance Hall through Colosseum South tiers onto the arena floor
    for (let gz = -258; gz >= -267; gz--) {
        for (let gx = 512; gx <= 522; gx++) {
            const absDx = Math.abs(gx - 517);
            setG(gx, 3, gz, 'obsidian');
            setG(gx, 4, gz, absDx <= 2 ? 'garden_marble' : 'jungle_stair_slate');
            for (let wy = 5; wy <= 17; wy++) delG(gx, wy, gz);
        }
        for (let wy = 5; wy <= 18; wy++) {
            setG(511, wy, gz, wy === 18 ? 'cinnabar' : 'garden_marble');
            setG(523, wy, gz, wy === 18 ? 'cinnabar' : 'garden_marble');
        }
    }

    // 11a-iii. NORTH COLOSSEUM EXIT, SAVE-POINT HALLWAY, & DARK JUNGLE / MERCATOR ROOM
    // Carve matching breakthrough through Colosseum North tiers & outer wall (gz = -309..-320)
    for (let gz = -309; gz >= -320; gz--) {
        for (let gx = 512; gx <= 522; gx++) {
            const absDx = Math.abs(gx - 517);
            setG(gx, 3, gz, 'obsidian');
            setG(gx, 4, gz, absDx <= 2 ? 'garden_marble' : 'jungle_stair_slate');
            for (let wy = 5; wy <= 17; wy++) delG(gx, wy, gz);
        }
        for (let wy = 5; wy <= 18; wy++) {
            setG(511, wy, gz, wy === 18 ? 'cinnabar' : 'garden_marble');
            setG(523, wy, gz, wy === 18 ? 'cinnabar' : 'garden_marble');
        }
    }

    // North Vaulted Hallway with Recessed Floor Lava Grooves & Save Point (gz = -321..-350)
    for (let gz = -321; gz >= -350; gz--) {
        const isRib = (gz % 6 === 0);
        const nearSaveDais = (gz <= -334 && gz >= -338);
        for (let gx = 504; gx <= 530; gx++) {
            const absDx = Math.abs(gx - 517);
            for (let by = 0; by <= 3; by++) {
                setG(gx, by, gz, by >= 2 ? 'obsidian' : 'jungle_dark_brick');
            }

            if (absDx === 13) {
                for (let wy = 4; wy <= 20; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
            } else {
                for (let wy = 5; wy <= 19; wy++) delG(gx, wy, gz);
                setG(gx, 20, gz, isRib ? 'garden_marble' : 'jungle_dark_brick');
                setG(gx, 21, gz, 'jungle_dark_brick');

                const inLongGroove = (absDx >= 6 && absDx <= 8 && gz <= -323 && gz >= -348);
                const inCrossGroove = (absDx >= 9 && absDx <= 11 && (gz === -326 || gz === -332 || gz === -342 || gz === -348));

                if (inLongGroove || inCrossGroove) {
                    setG(gx, 3, gz, 'lava', { level: 8 });
                    delG(gx, 4, gz);
                } else if (nearSaveDais && absDx <= 4) {
                    setG(gx, 4, gz, 'garden_marble');
                } else if (absDx <= 5) {
                    setG(gx, 4, gz, absDx <= 2 ? 'garden_marble' : (absDx === 5 ? 'obsidian' : 'jungle_stair_slate'));
                } else {
                    setG(gx, 4, gz, 'jungle_stair_slate');
                }

                if (isRib && absDx === 11) {
                    for (let py = 5; py <= 19; py++) setG(gx, py, gz, 'garden_marble');
                }
                if (isRib && absDx === 0) {
                    setG(517, 19, gz, 'chain');
                    setG(517, 18, gz, 'lantern');
                }
            }
        }
    }
    // Save Point & flanking marble lantern pedestals inside the North Hallway
    setG(517, 5, -336, 'save_point');
    setG(513, 5, -336, 'garden_marble'); setG(513, 6, -336, 'lantern');
    setG(521, 5, -336, 'garden_marble'); setG(521, 6, -336, 'lantern');

    // North Hallway Transition Facade at gz = -351 leading into the Dark Jungle Room
    for (let gx = 499; gx <= 535; gx++) {
        const absDx = Math.abs(gx - 517);
        const facadeTop = Math.max(15, 22 - Math.floor(absDx * 0.35));
        for (let wy = 0; wy <= facadeTop; wy++) {
            if (absDx <= 4 && wy >= 5 && wy <= 13) continue; // Open doorway into Mercator Room
            if (wy === 4 && absDx <= 4) continue;
            const isPillar = (absDx === 5 || absDx === 10);
            const isCrown = (absDx <= 5 && wy === 14);
            if (isCrown) setG(gx, wy, -351, 'cinnabar');
            else if (isPillar && wy >= 4) setG(gx, wy, -351, 'garden_marble');
            else setG(gx, wy, -351, 'jungle_dark_brick');
        }
    }
    for (let gx = 513; gx <= 521; gx++) {
        const absDx = Math.abs(gx - 517);
        setG(gx, 3, -351, 'obsidian');
        setG(gx, 4, -351, absDx <= 2 ? 'garden_marble' : 'jungle_stair_slate');
        for (let wy = 5; wy <= 13; wy++) delG(gx, wy, -351);
    }

    // Build initial open-air Dark Jungle Room (gx = 497..537, gz = -352..-392)
    buildCh5MercatorJungleRoomServer(false);

    // 11b. LEFT PATH (-X: gx = 435..465, gz = -145..-157) -> Leads to Bedrock Vault
    for (let gx = 435; gx <= 465; gx++) {
        for (let gz = -157; gz <= -145; gz++) {
            for (let by = -2; by <= 1; by++) setG(gx, by, gz, 'jungle_dark_brick');
            const isCenterWalk = (gz >= -153 && gz <= -149);
            setG(gx, 2, gz, isCenterWalk && gx % 3 === 0 ? 'jungle_stair_slate' : 'jungle_dark_grass');
            if (gz === -157 || gz === -145) {
                const wallTop = gx <= 436 ? 5 : 11;
                for (let wy = 3; wy <= wallTop; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
            }
        }
    }
    buildDarkJungleTree(458, 2, -148, 11);
    buildDarkJungleTree(446, 2, -154, 11);
    setG(452, 6, -151, 'jungle_charm');

    // 12. Zone 13: Lower Player Bedrock Room & Upper Redstone Room Vault
    // 12a. Redstone Room Triple Containment (Bedrock -> Lava -> Bedrock on all non-barrier surfaces)
    // Interior air box: gx = 412..433, gz = -164..-138, gy = 7..12
    for (let gx = 409; gx <= 436; gx++) {
        for (let gz = -167; gz <= -135; gz++) {
            for (let gy = -1; gy <= 15; gy++) {
                // Keep the Dark Jungle entrance approach & floor (gx = 435..436, gz = -157..-145, gy <= 5) intact
                if (gx >= 435 && gz >= -157 && gz <= -145 && gy <= 5) continue;
                setG(gx, gy, gz, 'bedrock');
            }
        }
    }
    // Middle Lava layer (walls gx=410|435, gz=-166|-136, roof gy=14, and under-floor gy=0 outside Player Room)
    for (let gx = 410; gx <= 435; gx++) {
        for (let gz = -166; gz <= -136; gz++) {
            for (let gy = 0; gy <= 14; gy++) {
                const onOuterWallOrRoof = (gx === 410 || gx === 435 || gz === -166 || gz === -136 || gy === 14);
                const onWingUnderFloor = (gy === 0 && !(gx >= 420 && gx <= 434 && gz >= -158 && gz <= -144));
                if (!onOuterWallOrRoof && !onWingUnderFloor) continue;
                if (gx >= 434 && gz >= -158 && gz <= -144 && gy <= 6) continue;
                setG(gx, gy, gz, 'lava', { level: 8 });
            }
        }
    }
    // Carve Redstone Room interior air (gx = 412..433, gz = -164..-138, gy = 7..12)
    for (let gx = 412; gx <= 433; gx++) {
        for (let gz = -164; gz <= -138; gz++) {
            for (let gy = 7; gy <= 12; gy++) {
                delG(gx, gy, gz);
            }
        }
    }

    // 12b. Lower Player Bedrock Room (interior: gx = 421..433, gz = -157..-145, gy = 3..5; single-layer bedrock barrier at gy = 6)
    for (let gx = 418; gx <= 434; gx++) {
        for (let gz = -160; gz <= -142; gz++) {
            for (let gy = 1; gy <= 6; gy++) {
                setG(gx, gy, gz, 'bedrock');
            }
        }
    }
    for (let gx = 421; gx <= 433; gx++) {
        for (let gz = -157; gz <= -145; gz++) {
            for (let gy = 3; gy <= 5; gy++) {
                delG(gx, gy, gz);
            }
        }
    }

    // 3-block-tall entrance doorway at east bedrock wall (gx = 434, gz = -151, gy = 3..5) + approach lanterns
    delG(434, 3, -151);
    delG(434, 4, -151);
    delG(434, 5, -151);
    setG(434, 3, -151, 'door', { open: false });
    setG(434, 4, -151, 'door', { open: false });
    for (let gx = 435; gx <= 436; gx++) {
        for (let gz = -156; gz <= -146; gz++) {
            for (let gy = 3; gy <= 5; gy++) delG(gx, gy, gz);
        }
    }
    setG(435, 5, -153, 'lantern');
    setG(435, 5, -149, 'lantern');

    // Decorative Upwards-Facing Arrow inlaid into the West wall (gx = 420, backed by bedrock at gx = 419)
    const arrowCoords = [
        [420, 5, -151],
        [420, 4, -152], [420, 4, -151], [420, 4, -150],
        [420, 3, -153], [420, 3, -151], [420, 3, -149]
    ];
    for (const [ax, ay, az] of arrowCoords) {
        delG(ax, ay, az);
        setG(ax, ay, az, 'glowstone');
    }

    // 12c. Zone 13 (Part 2 — Kromer Toll, Dual-Torch Vertical Input, 4 Counters & 3 Repeaters)
    const placeWire = (wx, wy, wz) => setG(wx, wy, wz, 'redstone_wire', { power: 0 });
    const buildDualTorchRepeater = (inX, inZ, dx, dz) => {
        // Incoming wire at (inX, 7, inZ) powers Torch A (gy=8, lit by default) -> Torch B (gy=9, unlit by default)
        setG(inX, 8, inZ, 'redstone_torch', { unlit: false });
        setG(inX, 9, inZ, 'redstone_torch', { unlit: true });
        // Step 2 blocks horizontally at gy=9 before dropping stacked wire so gy=8 wire doesn't touch Torch A
        placeWire(inX + dx, 9, inZ + dz);
        placeWire(inX + 2 * dx, 9, inZ + 2 * dz);
        placeWire(inX + 2 * dx, 8, inZ + 2 * dz);
        placeWire(inX + 2 * dx, 7, inZ + 2 * dz);
    };

    // Kromer Toll against North wall in Player Room + boxed-in dust & dual-torch vertical rise into Redstone Room
    setG(430, 5, -157, 'kromer_toll', { active: false });
    delG(430, 5, -158);
    placeWire(430, 5, -158); // Boxed in inside North bedrock wall
    delG(430, 6, -158);
    setG(430, 6, -158, 'redstone_torch', { unlit: false }); // Torch 1 (inside gy=6 bedrock barrier)
    setG(430, 7, -158, 'redstone_torch', { unlit: true });  // Torch 2 (off by default on Redstone Room floor)

    // Helper: Bedrock-encased Packed Ice Tube (packed_ice viewing window gy=3..5 pokes into Player Room;
    // bedrock encases all other walls + 3-block top cap gy=10..12 so players cannot swim up into the Redstone Room,
    // while the gy=7 piston & pushed stone remain accessible as loot from inside the Redstone Room)
    const buildExteriorPackedIceTube = (tx, tz, roomDx, roomDz, pushFacing) => {
        const pushVec = getFacingVector(pushFacing);
        const sides = [[1, 0], [-1, 0], [0, 1], [0, -1]];

        // Bedrock bottom seal (gy=2) and 3-layer clip-proof bedrock top cap (gy=10..12)
        delG(tx, 2, tz); setG(tx, 2, tz, 'bedrock');
        for (let cy = 10; cy <= 12; cy++) {
            delG(tx, cy, tz); setG(tx, cy, tz, 'bedrock');
        }

        for (let gy = 3; gy <= 9; gy++) {
            // Hollow interior shaft: air below plug (gy=3..6), stone plug in middle (gy=7), cyan water in top half (gy=8..9)
            delG(tx, gy, tz);
            if (gy === 7) {
                setG(tx, gy, tz, 'stone');
            } else if (gy >= 8) {
                setG(tx, gy, tz, 'garden_cyan_water', { level: 8 });
            }

            // Four surrounding walls: transparent packed_ice ONLY on the Player Room viewing window (gy=3..5); bedrock elsewhere
            for (const [sx, sz] of sides) {
                const wx = tx + sx, wz = tz + sz;
                const isPlayerWallSide = (sx === roomDx && sz === roomDz);
                const isPistonSide = (gy === 7 && sx === -pushVec.x && sz === -pushVec.z);
                const isGapSide = (gy === 7 && sx === pushVec.x && sz === pushVec.z);

                if (isPlayerWallSide && gy >= 3 && gy <= 5) {
                    delG(wx, gy, wz);
                    setG(wx, gy, wz, 'packed_ice');
                } else if (isPistonSide) {
                    delG(wx, gy, wz);
                    setG(wx, gy, wz, 'piston', { facing: pushFacing, powered: false });
                } else if (isGapSide) {
                    // 1-block-tall gap at gy=7 (sandwiched between gy=6 & gy=8 bedrock so players can't squeeze through)
                    delG(wx, gy, wz);
                    delG(tx + 2 * pushVec.x, gy, tz + 2 * pushVec.z);
                } else {
                    delG(wx, gy, wz);
                    setG(wx, gy, wz, 'bedrock');
                }
            }
        }
    };

    // Counter 1 (North Wing, main line West along gz = -161; Gap 1 at (428, 7, -161))
    placeWire(430, 7, -159);
    placeWire(430, 7, -160);
    placeWire(430, 7, -161); // Split 1
    placeWire(429, 7, -161);
    // (428, 7, -161) is GAP 1 (left air)
    placeWire(430, 7, -162);
    placeWire(430, 7, -163);
    placeWire(429, 7, -163);
    setG(428, 7, -163, 'piston', { facing: 'south', powered: false });
    placeWire(428, 7, -162); // Waiting Wire 1 -> pushed south into (428, 7, -161) on Dollar #1
    for (let wx = 427; wx >= 419; wx--) placeWire(wx, 7, -161);

    // Tube 1 (North Wall at gx=424, gz=-159 -> pokes into Player Room at (424, 3..5, -158); piston at (425, 7, -159) pushes West on Dollar #2)
    buildExteriorPackedIceTube(424, -159, 0, 1, 'west');
    placeWire(426, 7, -160);
    placeWire(426, 7, -159);

    // Repeater 1 at (419, *, -161) -> renews signal at (417, 7, -161)
    buildDualTorchRepeater(419, -161, -1, 0);

    // Counter 2 (West Wing North, main line South along gx = 416; Gap 2 at (416, 7, -157))
    placeWire(416, 7, -161);
    placeWire(416, 7, -160);
    placeWire(416, 7, -159); // Split 2
    placeWire(416, 7, -158);
    // (416, 7, -157) is GAP 2 (left air)
    placeWire(415, 7, -159);
    placeWire(414, 7, -159);
    placeWire(414, 7, -158);
    setG(414, 7, -157, 'piston', { facing: 'east', powered: false });
    placeWire(415, 7, -157); // Waiting Wire 2 -> pushed east into (416, 7, -157) on Dollar #2
    for (let wz = -156; wz <= -152; wz++) placeWire(416, 7, wz);

    // Tube 2 (West Wall North of arrow at gx=419, gz=-157 -> pokes into Player Room at (420, 3..5, -157); piston at (419, 7, -156) pushes North on Dollar #3)
    buildExteriorPackedIceTube(419, -157, 1, 0, 'north');
    placeWire(417, 7, -156);
    placeWire(418, 7, -156);

    // Repeater 2 at (416, *, -152) -> renews signal at (416, 7, -150)
    buildDualTorchRepeater(416, -152, 0, 1);

    // Counter 3 (West Wing South, main line South along gx = 416; Gap 3 at (416, 7, -146))
    placeWire(416, 7, -149);
    placeWire(416, 7, -148); // Split 3
    placeWire(416, 7, -147);
    // (416, 7, -146) is GAP 3 (left air)
    placeWire(415, 7, -148);
    placeWire(414, 7, -148);
    placeWire(414, 7, -147);
    setG(414, 7, -146, 'piston', { facing: 'east', powered: false });
    placeWire(415, 7, -146); // Waiting Wire 3 -> pushed east into (416, 7, -146) on Dollar #3
    for (let wz = -145; wz <= -141; wz++) placeWire(416, 7, wz);

    // Tube 3 (West Wall South of arrow at gx=419, gz=-145 -> pokes into Player Room at (420, 3..5, -145); piston at (419, 7, -144) pushes North on Dollar #4)
    buildExteriorPackedIceTube(419, -145, 1, 0, 'north');
    placeWire(417, 7, -144);
    placeWire(418, 7, -144);

    // Repeater 3 at (416, *, -141) -> renews signal at (418, 7, -141)
    buildDualTorchRepeater(416, -141, 1, 0);

    // Counter 4 — Final Counter (South Wing, main line East along gz = -141; Gap 4 at (423, 7, -141))
    placeWire(419, 7, -141);
    placeWire(420, 7, -141);
    placeWire(421, 7, -141); // Split 4
    placeWire(422, 7, -141);
    // (423, 7, -141) is GAP 4 (left air)
    placeWire(421, 7, -140);
    placeWire(421, 7, -139);
    placeWire(422, 7, -139);
    setG(423, 7, -139, 'piston', { facing: 'north', powered: false });
    placeWire(423, 7, -140); // Waiting Wire 4 -> pushed north into (423, 7, -141) on Dollar #4

    // 12d. Zone 13 (Part 3 — Internal Water Release Tank, Fluid Sensor, Torch Inverter & Single Physics Normalizer)
    placeWire(424, 7, -141);
    placeWire(425, 7, -141);
    placeWire(425, 7, -142);
    placeWire(425, 8, -142); // Stacked wire powers internal tank piston at (426, 8, -142) on Dollar #5

    // Internal Packed Ice Water Latch at (427, 7..11, -142) inside the Redstone Room
    // gy = 7: Contained receiving basin touching Fluid Sensor on North side (427, 7, -143)
    setG(426, 7, -142, 'packed_ice');
    setG(428, 7, -142, 'packed_ice');
    setG(427, 7, -141, 'packed_ice');
    setG(427, 7, -143, 'fluid_sensor', { active: false });
    // gy = 8: Piston (West) pushes stone plug (center) out through 1-block gap (East)
    setG(426, 8, -142, 'piston', { facing: 'east', powered: false });
    setG(427, 8, -142, 'stone');
    delG(428, 8, -142);
    delG(429, 8, -142);
    setG(427, 8, -141, 'packed_ice');
    setG(427, 8, -143, 'packed_ice');
    // gy = 9..10: Cyan water reservoir + gy = 11 top cap
    for (let gy = 9; gy <= 10; gy++) {
        setG(427, gy, -142, 'garden_cyan_water', { level: 8 });
        setG(426, gy, -142, 'packed_ice');
        setG(428, gy, -142, 'packed_ice');
        setG(427, gy, -141, 'packed_ice');
        setG(427, gy, -143, 'packed_ice');
    }
    setG(427, 11, -142, 'packed_ice');

    // Fluid Sensor (427, 7, -143) powers stone block (427, 7, -144) under Redstone Torch (427, 8, -144) to invert it OFF
    setG(427, 7, -144, 'stone');
    setG(427, 8, -144, 'redstone_torch', { unlit: false });
    setG(427, 7, -145, 'stone');
    placeWire(427, 8, -145);
    placeWire(427, 8, -146);
    for (let wz = -146; wz >= -150; wz--) placeWire(427, 7, wz);

    // Minimum Physics Normalizer count = 1 at center (427, 7, -151): its 15x15x15 volume covers the entire 13x13 gy=6 bedrock barrier
    setG(427, 7, -151, 'physics_normalizer', { powered: true });

    // The Great Hammer pedestal in the Redstone Room (west of the Physics Normalizer)
    setG(423, 7, -151, 'great_hammer', { swinging: false, brokenOff: false });

    // 3 Marble Pedestals (initially encased in bedrock until Flowery's stash cutscene) + 3 Hanging Signs
    for (const ped of CH5_HAMMER_PEDESTALS) {
        setG(ped.gx, ped.gy, ped.gz, 'garden_marble');
        setG(ped.gx, 10, ped.gz, 'marble_hanging_sign', { facing: 'east', displayItem: ped.required });
        setG(ped.gx, 11, ped.gz, 'chain');
        setG(ped.gx, 12, ped.gz, 'chain');
        // Encase pedestal in bedrock shell (blown away during Flowery's wall breach)
        for (let dx = -1; dx <= 1; dx++) {
            for (let dz = -1; dz <= 1; dz++) {
                for (let gy = 7; gy <= 8; gy++) {
                    if (dx === 0 && dz === 0 && gy === 7) continue;
                    setG(ped.gx + dx, gy, ped.gz + dz, 'bedrock');
                }
            }
        }
    }

    // 12e. Permanent One-Way Elevated Cliff Path (gx = 429..466, gz = -134..-131, floor gy = 6)
    // Always exists behind the South Redstone Room wall; drops 4 blocks down into the Dark Jungle Sanctuary centerpoint
    for (let gx = 429; gx <= 466; gx++) {
        for (let gz = -134; gz <= -130; gz++) {
            const isSouthRim = (gz === -130);
            const isNorthRim = (gz === -134 && gx >= 437 && gx <= 465);
            if (isSouthRim) {
                for (let by = 2; by <= 10; by++) setG(gx, by, gz, 'jungle_dark_brick');
            } else {
                for (let by = 2; by <= 5; by++) setG(gx, by, gz, 'jungle_dark_brick');
                const isCenterTile = (gz === -133 || gz === -132);
                setG(gx, 6, gz, (gx === 466 || (isCenterTile && gx % 3 === 0)) ? 'jungle_stair_slate' : 'jungle_dark_grass');
                for (let ay = 7; ay <= 10; ay++) delG(gx, ay, gz);
                if (isNorthRim) {
                    for (let wy = 7; wy <= 10; wy++) setG(gx, wy, gz, 'jungle_dark_brick');
                }
            }
        }
        if (gx >= 434 && gx <= 462 && gx % 8 === 2) {
            setG(gx, 10, -132, 'jungle_charm');
        }
    }
    // Overhanging jungle canopy concealing the high drop-off ledge from the Sanctuary floor below
    for (let gz = -134; gz <= -131; gz++) {
        setG(466, 11, gz, 'jungle_tree_leaves');
        setG(467, 11, gz, 'jungle_tree_leaves');
        if (gz === -134 || gz === -131) setG(467, 10, gz, 'vine');
    }

    // Overhead lanterns in the Redstone Room so all lootable redstone components are visible once the player clips up
    for (const [lx, lz] of [[420, -158], [431, -158], [420, -144], [431, -144]]) {
        setG(lx, 12, lz, 'lantern');
    }

    refreshRedstoneNetworkServer(dim);

    // Reset Chapter 5 cutscene & parkour state, and spawn Flowery aligned with the cannon firing lane (gx = 64)
    ch5GardenCutsceneState.introStarted = false;
    ch5GardenCutsceneState.cannonStarted = false;
    ch5GardenCutsceneState.gateOpened = false;
    ch5GardenCutsceneState.parkourActive = false;
    ch5GardenCutsceneState.parkourEverActivated = false;
    ch5GardenCutsceneState.hammerSwinging = false;
    ch5GardenCutsceneState.stashCutsceneStarted = false;
    ch5GardenCutsceneState.hammerOverloadStarted = false;
    ch5GardenCutsceneState.hammerBrokenOff = false;
    ch5GardenCutsceneState.emeraldShattered = false;
    ch5GardenCutsceneState.colosseumIntroStarted = false;
    ch5GardenCutsceneState.colosseumBattleStarted = false;
    ch5GardenCutsceneState.colosseumTriggerPlayerId = null;
    ch5GardenCutsceneState.colosseumTotemStarted = false;
    ch5GardenCutsceneState.colosseumTotemBlocksPlaced = false;
    ch5GardenCutsceneState.colosseumFloweryVanished = false;
    ch5GardenCutsceneState.colosseumWeaverSpawned = false;
    ch5GardenCutsceneState.colosseumBeamGone = false;
    ch5GardenCutsceneState.spamtonGlitchSpawned = false;
    ch5GardenCutsceneState.spamtonSpawned = false;
    ch5GardenCutsceneState.spamtonIntroActive = false;
    ch5GardenCutsceneState.spamtonTargetPlayerId = null;
    ch5DeathByAiState.active = false;
    ch5DeathByAiState.judging = false;
    ch5DeathByAiState.prompt = null;
    ch5DeathByAiState.playerId = null;
    ch5DeathByAiState.spamtonId = null;
    ch5DeathByAiState.turkSavedPos = null;
    ch5DeathByAiState.lastSurvivor = null;
    if (ch5GardenCutsceneState.colosseumTotemFallbackInterval) {
        clearInterval(ch5GardenCutsceneState.colosseumTotemFallbackInterval);
        ch5GardenCutsceneState.colosseumTotemFallbackInterval = null;
    }
    ch5MercatorRoomState.phase = 'initial';
    ch5MercatorRoomState.phaseTimer = 0;
    ch5MercatorRoomState.volleysFired = 0;
    ch5MercatorRoomState.bonusIndices = [];
    ch5MercatorRoomState.mercatorId = null;
    ch5MercatorRoomState.targetPlayerId = null;
    ch5MercatorRoomState.trackedPlayers.clear();
    for (let i = mobs.length - 1; i >= 0; i--) {
        if (mobs[i].dim === dim && (mobs[i].type === 'flowery' || mobs[i].isCh5BossMercator || mobs[i].type === 'spamton')) mobs.splice(i, 1);
    }
    const f = spawnMob('flowery', 64 * BLOCK_SIZE, 2.5 * BLOCK_SIZE, 0, dim);
    f.floweryEncounter = true;
    f.isColosseumFlowery = false;

    // Colosseum Flowery does not spawn until after the player breaks the Great Hammer

    // Place Parched Spawner & 3 Initial Zombies directly at the Sandstone Ruins outcrop (470, ruinBaseY, 17)
    setG(470, ruinBaseY + 1, 17, 'spawner', { type: 'parched' });
    spawners.push({
        x: 470 * BLOCK_SIZE,
        y: (ruinBaseY + 1) * BLOCK_SIZE,
        z: 17 * BLOCK_SIZE,
        dim,
        timer: 0,
        mobType: 'parched'
    });
    const ruinZombieCoords = [
        { gx: 468, gy: ruinBaseY + 1, gz: 15 },
        { gx: 472, gy: ruinBaseY + 1, gz: 16 },
        { gx: 471, gy: ruinBaseY + 1, gz: 19 }
    ];
    for (const zPt of ruinZombieCoords) {
        const zMob = spawnMob('zombie', zPt.gx * BLOCK_SIZE, zPt.gy * BLOCK_SIZE, zPt.gz * BLOCK_SIZE, dim);
        zMob.naturalSpawn = false;
    }
}

let turkAiFixed = false;
let spamtonDefeated = false;
let turkAiLapisGiven = false;

function getTurkTrades() {
    return [
        { costItem: 'emerald', costCount: 2, rewardItem: 'garden_pink_grass', rewardCount: 8 },
        { costItem: 'dark_dollar', costCount: 4, rewardItem: 'garden_cliff_stone', rewardCount: 8 },
        { costItem: 'emerald', costCount: 3, rewardItem: 'garden_marble', rewardCount: 6 },
        { costItem: 'dark_dollar', costCount: 5, rewardItem: 'marble_hanging_sign', rewardCount: 2 },
        { costItem: 'emerald', costCount: 2, rewardItem: 'flower_golden', rewardCount: 4 },
        { costItem: 'dark_dollar', costCount: 3, rewardItem: 'flower_pale', rewardCount: 4 },
        { costItem: 'emerald', costCount: 4, rewardItem: 'garden_wardrobe', rewardCount: 1 },
        { costItem: 'dark_dollar', costCount: 4, rewardItem: 'jungle_dark_grass', rewardCount: 8 },
        { costItem: 'emerald', costCount: 3, rewardItem: 'jungle_dark_brick', rewardCount: 8 },
        { costItem: 'dark_dollar', costCount: 4, rewardItem: 'jungle_stair_slate', rewardCount: 6 },
        { costItem: 'emerald', costCount: 2, rewardItem: 'jungle_tree_log', rewardCount: 6 },
        { costItem: 'dark_dollar', costCount: 4, rewardItem: 'jungle_charm', rewardCount: 2 }
    ];
}

const ch5GardenCutsceneState = {
    introStarted: false,
    cannonStarted: false,
    gateOpened: false,
    parkourActive: false,
    parkourEverActivated: false,
    hammerSwinging: false,
    stashCutsceneStarted: false,
    hammerOverloadStarted: false,
    hammerBrokenOff: false,
    emeraldShattered: false,
    colosseumIntroStarted: false,
    colosseumBattleStarted: false,
    colosseumTriggerPlayerId: null,
    colosseumTotemStarted: false,
    colosseumTotemBlocksPlaced: false,
    colosseumFloweryVanished: false,
    colosseumWeaverSpawned: false,
    colosseumTotemFallbackInterval: null,
    colosseumBeamGone: false,
    spamtonGlitchSpawned: false,
    spamtonSpawned: false,
    spamtonIntroActive: false,
    spamtonTargetPlayerId: null
};

// ============================================================================
// CHAPTER 5 TURK'S IDEA — DEATH BY AI JUDGMENT SYSTEM (SERVER)
// ============================================================================
const DEATH_BY_AI_PROMPTS = [
    "You are swarmed by a group of hostile Minecraft Zombies.",
    "You accidentally touched a 2FA Block without being `Authenticated`.",
    "You fell in the Void, and forgot to buy a Void Charm from your local Merchant.",
    "You encounter a devious, scamming merchant known as a `Mercator`.",
    "You stepped foot in a `Mysterious Door` and now there's some unknown anomaly around you.",
    "You drank a Midas Flask and now everything you touch crumbles to gold nuggets.",
    "You drank a Jumpless Flask and now you cannot jump.",
    "You accidentally used a Void Behemoth Spawn Egg.",
    "A vengeful `Mercator` built a dispenser contraption that tries to shoot you into the void.",
    "You find yourself in a sprawling Desert swarmed by the Parched, weakness-arrow shooting skeletons.",
    "You are forced to complete the `TENNA'S TV RUNNER` minigame in 1 minute, and it's basically pure luck and very unfun.",
    "You must complete a Minecraft speedrun, but you accidentally opened Voxel World, an AI Javascript Minecraft clone."
];

// 2D array of Spamton's Death By AI responses, indexed 1:1 with DEATH_BY_AI_PROMPTS
const SPAMTON_DEATH_BY_AI_RESPONSES = [
    // 0: Hostile Minecraft Zombies
    [
        "Spamton tries to pitch the zombies a [[Bulk Brain Insurance]] bundle and accidentally gets them stuck reading a 400-page EULA.",
        "Spamton slaps [[50% OFF]] stickers onto his own forehead and tries to convince the horde he is expired merchandise.",
        "Spamton throws a handful of rotten Kromer coins into a corner to start a Black Friday stampede among the zombies.",
        "Spamton climbs into a nearby dumpster and loudly claims he is a [[Non-Edible Tax Write-Off]].",
        "Spamton tries to recruit the zombies as unpaid door-to-door salesmen for [[Spamton G. Spamton LLC]]."
    ],
    // 1: Touched a 2FA Block without being Authenticated
    [
        "Spamton tries to brute-force the 6-digit TOTP code by screaming random 1997 phone numbers at the sky.",
        "Spamton attempts to bribe the three 2FA zombies with [[Free Trial Authenticator Keys]] that expired twenty years ago.",
        "Spamton pulls out a rotary phone, dials his own voicemail, and insists that counts as [[Two-Factor Verification]].",
        "Spamton tries to sell the 2FA pocket dimension's bedrock walls to the zombies so they forget to attack him.",
        "Spamton violently shakes his own DealMaker glasses hoping a valid 6-digit code will fall out."
    ],
    // 2: Fell in the Void without a Void Charm
    [
        "Spamton frantically tries to place a [[Same-Day Delivery]] order for a Void Charm mid-fall using a payphone he pulled from his coat.",
        "Spamton claims gravity is a [[Scam]] and tries to file a chargeback against the Void while plummeting.",
        "Spamton inflates his suit jacket with hot air by delivering the fastest sales pitch of his entire life.",
        "Spamton attempts to use [[Hyperlink Blocked]] as a grappling hook to latch onto the Overworld.",
        "Spamton starts auctioning off his own plummeting trajectory to passing Voidlings as [[Prime Free-Fall Real Estate]]."
    ],
    // 3: Encountered a Mercator
    [
        "Spamton immediately challenges the Mercator to a [[Hostile Corporate Takeover]] and tries to buy his entire stall for 3 Kromer.",
        "Spamton drinks two of the Mercator's Pain Flasks out of pure brand loyalty before remembering this is a survival situation.",
        "Spamton accuses the Mercator of copyright infringement and demands [[99% Royalties]] on every scam flask in stock.",
        "Spamton tries to out-scam the Mercator by trading him an Empty Flask in exchange for his whole market awning.",
        "Spamton aggressively shakes the Mercator's hand until he agrees to a [[Lifetime Supply Contract]]."
    ],
    // 4: Stepped into a Mysterious Door with an unknown anomaly
    [
        "Spamton tries to slap a [[Price Tag]] on the eldritch anomaly and resell it as a [[Limited Edition Screen Saver]].",
        "Spamton stares directly into the reality-rewriting void and yells that he can give it a [[Better API Rate]].",
        "Spamton attempts to slam the Mysterious Door shut from the inside and invoice the anomaly for [[Trespassing]].",
        "Spamton feeds the anomaly a stack of corrupted 1997 floppy disks to give it indigestion.",
        "Spamton poses dramatically and tries to convince the anomaly that HE is the true [[#1 Rated Anomaly 1997]]."
    ],
    // 5: Drank a Midas Flask (everything crumbles to gold nuggets)
    [
        "Spamton celebrates [[Infinite Kromer!!]] and starts wildly slapping every block in sight until the floor vanishes beneath him.",
        "Spamton tries to walk on his own gilded coat-tails while screaming about [[100% Pure 24-Karat Liquidity]].",
        "Spamton attempts to bottle his own sweat as [[Liquid Gold Investments]] instead of solving the problem.",
        "Spamton puts on cardboard oven mitts, which immediately turn into gold nuggets, and blames the [[Free Market]].",
        "Spamton dives face-first into a pile of his own gold nuggets trying to swim through them like a cartoon billionaire."
    ],
    // 6: Drank a Jumpless Flask (cannot jump)
    [
        "Spamton declares jumping is for [[Low-Tier Customers]] and tries to scoot up a 1-block ledge using pure salesman posture.",
        "Spamton tries to buy a [[Discount Escalator]] on the spot and gets stuck arguing with customer support.",
        "Spamton aggressively vibrates in place, insisting that technically counts as [[Micro-Jumping]].",
        "Spamton tries to dig a tunnel straight through the obstacle using his long pointed nose.",
        "Spamton attempts to bribe gravity with [[5 Delicious Kromer]] to let him float upward instead."
    ],
    // 7: Accidentally used a Void Behemoth Spawn Egg
    [
        "Spamton screams [[Return Policy!!]] and tries to shove the massive Void Behemoth back inside the tiny spawn egg.",
        "Spamton hides directly underneath the Behemoth's orbiters and claims he is a [[Complimentary Footstool]].",
        "Spamton tries to distract the Void Behemoth by offering it a [[2FA Block]] on a stick.",
        "Spamton pulls out a miniature megaphone and attempts to hire the Behemoth as his new [[Bouncer]].",
        "Spamton throws a decoy cardboard cutout of himself at the Behemoth and sprints in the opposite direction on tiny legs."
    ],
    // 8: Vengeful Mercator's dispenser contraption shooting you into the void
    [
        "Spamton tries to catch the incoming fireballs in a metal bucket so he can resell them as [[Spicy Kromer]].",
        "Spamton yells that he has a [[VIP Supplier Exemption]] and tries to unplug the redstone block towers with his teeth.",
        "Spamton attempts to shield himself behind a stack of [[Non-Refundable Receipts]] while dodging across the sand.",
        "Spamton tries to jam the dispenser barrels by stuffing them full of rolled-up 1997 junk mail.",
        "Spamton frantically attempts to buy the dispenser contraption mid-volley so he legally owns the fireballs."
    ],
    // 9: Sprawling Desert swarmed by Parched (weakness-arrow skeletons)
    [
        "Spamton already drinks Weakness Flasks for breakfast, so he tries to tank the arrows while hawking [[Sunscreen1997]].",
        "Spamton buries himself up to his DealMaker glasses in the sand and pretends to be a [[Designer Cactus]].",
        "Spamton tries to sell the Parched [[Brand-New Moisture Cream]] to cure their desert dehydration.",
        "Spamton snaps their weakness arrows in half and attempts to resell the wooden shafts as [[Artisanal Toothpicks]].",
        "Spamton zig-zags wildly between giant chests, yelling that his [[Hitbox]] is currently [[Out Of Stock]]."
    ],
    // 10: Forced to complete TENNA'S TV RUNNER in 1 minute
    [
        "Spamton starts screaming profanities at the television screen and tries to kick Tenna's CRT monitor off the stage.",
        "Spamton mashes A and D so violently that the keyboard breaks, claiming it's a [[Pro Gamer Speedrun Strat]].",
        "Spamton tries to hijack the broadcast mid-minigame to run a 60-second [[Spamton Infomercial]] over the obstacles.",
        "Spamton insists the falling white rectangles are [[Rigged Ratings]] and tries to bribe the timer to count faster.",
        "Spamton closes his eyes, holds right, and prays to [[Mike]] that RNG spares him."
    ],
    // 11: Minecraft speedrun, but accidentally opened Voxel World (AIJSMC)
    [
        "Spamton refuses to notice it's the wrong game and tries to speedrun buying an [[Eye of Ender]] from a desert villager for 1 Kromer.",
        "Spamton immediately tries to clip through a bedrock ceiling using a [[Physics Normalizer]] to reach the credits.",
        "Spamton yells that Voxel World is a [[Bootleg Knockoff]]—which makes him feel right at home—and starts trading with himself.",
        "Spamton tries to beat the speedrun by opening a [[Dark Fountain]] in the Overworld instead of finding the End Portal.",
        "Spamton attempts to bribe the server host for [[Creative Mode]] so he can claim a world-record any% time."
    ]
];

function getRandomSpamtonDeathByAiResponse(promptText) {
    const idx = DEATH_BY_AI_PROMPTS.indexOf(promptText);
    const pool = (idx >= 0 && Array.isArray(SPAMTON_DEATH_BY_AI_RESPONSES[idx]) && SPAMTON_DEATH_BY_AI_RESPONSES[idx].length > 0)
        ? SPAMTON_DEATH_BY_AI_RESPONSES[idx]
        : SPAMTON_DEATH_BY_AI_RESPONSES[0];
    return pool[Math.floor(Math.random() * pool.length)];
}

const ch5DeathByAiState = {
    active: false,
    judging: false,
    prompt: null,
    playerId: null,
    playerName: 'Player',
    spamtonId: null,
    turkSavedPos: null,
    lastSurvivor: null
};

const ch5PavilionAmbushState = {
    active: false,
    triggerPlayerId: null
};

// ============================================================================
// THE VOID DIMENSION: VOID SEA, WANDERING CABINS, & DARK VOIDLING SPAWNING
// ============================================================================
let voidSeaGenerated = false;
let voidCathedralPos = null; // { x, z } in world units
const voidEvaluatedSectors = new Set();
let voidMobSpawnTimer = 0;
const VOID_CABIN_SECTOR_BLOCKS = 36;

const VOID_BLOCK_FONT_SERVER = {
    'M': ['10001', '11011', '10101', '10001', '10001'],
    'E': ['111',   '100',   '110',   '100',   '111'  ],
    'R': ['110',   '101',   '110',   '101',   '101'  ],
    'C': ['111',   '100',   '100',   '100',   '111'  ],
    'A': ['010',   '101',   '111',   '101',   '101'  ],
    'T': ['111',   '010',   '010',   '010',   '010'  ],
    'O': ['111',   '101',   '101',   '101',   '111'  ],
    'V': ['101',   '101',   '101',   '101',   '010'  ],
    'I': ['111',   '010',   '010',   '010',   '111'  ],
    'D': ['110',   '101',   '101',   '101',   '110'  ],
    'x': ['000',   '101',   '010',   '101',   '000'  ],
    ' ': ['00',    '00',    '00',    '00',    '00'   ]
};

function writeBlockSignTextServer(centerGx, baseGy, wallGz, text, blockType, put) {
    const glyphs = Array.from(text).map(ch => VOID_BLOCK_FONT_SERVER[ch] || VOID_BLOCK_FONT_SERVER[' ']);
    const totalW = glyphs.reduce((sum, g) => sum + g[0].length, 0) + Math.max(0, glyphs.length - 1);
    let cursorX = centerGx - Math.floor(totalW / 2);
    for (const g of glyphs) {
        const gw = g[0].length;
        for (let row = 0; row < g.length; row++) {
            const gy = baseGy + (g.length - 1 - row);
            for (let col = 0; col < gw; col++) {
                if (g[row][col] === '1') {
                    put(cursorX + col, gy, wallGz, blockType);
                }
            }
        }
        cursorX += gw + 1;
    }
}

function buildVoidCathedralServer(updatesOut = null) {
    const dim = 'the_void';
    const updates = updatesOut || [];
    const put = (gx, gy, gz, t, st = {}) => {
        if (gy <= 0) return;
        const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
        addBlock(wx, wy, wz, t, dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: t, dim, state: st });
    };

    // Place the Void Cathedral far enough from the Void Sea to be a real expedition
    const ang = Math.random() * Math.PI * 2;
    const dist = 125 + Math.floor(Math.random() * 45);
    const cx = Math.round(Math.cos(ang) * dist);
    const cz = Math.round(Math.sin(ang) * dist);
    voidCathedralPos = { x: cx * BLOCK_SIZE, z: cz * BLOCK_SIZE };

    // Reserve nearby Cabin sectors so no wandering Cabin clips the Cathedral
    const cSx = Math.round(cx / VOID_CABIN_SECTOR_BLOCKS);
    const cSz = Math.round(cz / VOID_CABIN_SECTOR_BLOCKS);
    for (let dsx = -1; dsx <= 1; dsx++) {
        for (let dsz = -1; dsz <= 1; dsz++) {
            voidEvaluatedSectors.add(`${cSx + dsx},${cSz + dsz}`);
        }
    }

    const halfW = 18; // 37 blocks wide (dx = -18..18)
    const halfD = 19; // 39 blocks deep (dz = -19..19)

    // 1. Grand Checkered Floor & Central Void Carpet Runner
    for (let dx = -halfW; dx <= halfW; dx++) {
        for (let dz = -halfD; dz <= halfD; dz++) {
            const floorType = ((dx + dz) & 1) === 0 ? 'obsidian' : 'void_turf';
            put(cx + dx, 1, cz + dz, floorType);
            if (Math.abs(dx) <= 2 && dz >= -14 && dz <= 18 && !(Math.abs(dx) <= 4 && Math.abs(dz) <= 4)) {
                put(cx + dx, 2, cz + dz, 'void_carpet');
            }
        }
    }

    // 2. Stepped South Entrance Porch & Twin Beacon Spires
    for (let dx = -6; dx <= 6; dx++) {
        for (let dz = halfD + 1; dz <= halfD + 3; dz++) {
            put(cx + dx, 1, cz + dz, (Math.abs(dx) === 6) ? 'void_log' : 'obsidian');
        }
    }
    for (const sx of [-halfW, halfW]) {
        for (let gy = 2; gy <= 27; gy++) {
            put(cx + sx, gy, cz + halfD, 'obsidian');
            put(cx + sx, gy, cz - halfD, 'obsidian');
        }
        put(cx + sx, 28, cz + halfD, 'glowstone');
        put(cx + sx, 28, cz - halfD, 'glowstone');
    }

    // 3. Towering Perimeter Walls (gy = 2..22) With Grand South Portal Arch
    for (let dx = -halfW; dx <= halfW; dx++) {
        for (let gy = 2; gy <= 22; gy++) {
            const isRib = (dx % 6 === 0);
            // North Sanctuary Wall (solid obsidian backdrop for the block-built sign)
            put(cx + dx, gy, cz - halfD, 'obsidian');

            // South Entrance Wall with soaring arched doorway
            const inDoorArch = (Math.abs(dx) <= 4 && gy <= 11) || (Math.abs(dx) <= 3 && gy <= 13) || (Math.abs(dx) <= 1 && gy <= 14);
            if (!inDoorArch) {
                put(cx + dx, gy, cz + halfD, isRib ? 'void_log' : 'obsidian');
            }
        }
    }
    for (let dz = -halfD + 1; dz <= halfD - 1; dz++) {
        const isRib = (dz % 6 === 0);
        for (let gy = 2; gy <= 22; gy++) {
            put(cx - halfW, gy, cz + dz, isRib ? 'void_log' : 'obsidian');
            put(cx + halfW, gy, cz + dz, isRib ? 'void_log' : 'obsidian');
        }
    }

    // 4. Vaulted Cathedral Roof & Hanging Chandeliers
    for (let dx = -halfW; dx <= halfW; dx++) {
        const adx = Math.abs(dx);
        const roofY = adx <= 5 ? 25 : (adx <= 9 ? 24 : 23);
        for (let dz = -halfD; dz <= halfD; dz++) {
            const isBeam = (dz % 6 === 0 || adx === 10 || adx === halfW);
            put(cx + dx, roofY, cz + dz, isBeam ? 'void_log' : 'obsidian');
            if (adx === 6 || adx === 10) {
                // Step connector so roof stays sealed
                put(cx + dx, roofY - 1, cz + dz, 'obsidian');
            }
        }
    }
    for (const chZ of [-12, 0, 12]) {
        for (let gy = 20; gy <= 24; gy++) put(cx, gy, cz + chZ, 'chain');
        put(cx, 19, cz + chZ, 'glowstone');
        put(cx - 1, 19, cz + chZ, 'lantern');
        put(cx + 1, 19, cz + chZ, 'lantern');
    }

    // 5. Soaring Nave Colonnade Pillars & Subtle Market Alcove Banners
    for (const px of [-10, 10]) {
        for (let dz = -15; dz <= 15; dz += 6) {
            for (let gy = 2; gy <= 22; gy++) {
                put(cx + px, gy, cz + dz, (gy % 4 === 0) ? 'void_log' : 'obsidian');
            }
            const inward = px < 0 ? 1 : -1;
            put(cx + px + inward, 6, cz + dz, 'lantern');
            put(cx + px + inward, 14, cz + dz, 'lantern');
        }
    }
    // Market awnings tucked along the outer side aisles (Mercator bazaar motif)
    for (const side of [-1, 1]) {
        for (const stallZ of [-11, -3, 5, 13]) {
            for (let dz = -1; dz <= 1; dz++) {
                put(cx + side * 15, 2, cz + stallZ + dz, 'wood');
                put(cx + side * 15, 5, cz + stallZ + dz, 'market_awning');
                put(cx + side * 14, 5, cz + stallZ + dz, 'market_awning');
            }
            put(cx + side * 15, 3, cz + stallZ - 1, 'fence');
            put(cx + side * 15, 4, cz + stallZ - 1, 'fence');
            put(cx + side * 15, 3, cz + stallZ + 1, 'fence');
            put(cx + side * 15, 4, cz + stallZ + 1, 'fence');
            put(cx + side * 14, 2, cz + stallZ, side < 0 ? 'market_carpet_1' : 'market_carpet_2');
        }
    }

    // 6. Upper Walls Lined With Many Mysterious Doors High Up
    for (let dz = -16; dz <= 16; dz += 3) {
        for (const doorY of [9, 15]) {
            // West gallery
            put(cx - halfW + 1, doorY - 1, cz + dz, 'obsidian');
            put(cx - halfW + 1, doorY, cz + dz, 'mysterious_door', { open: false });
            // East gallery
            put(cx + halfW - 1, doorY - 1, cz + dz, 'obsidian');
            put(cx + halfW - 1, doorY, cz + dz, 'mysterious_door', { open: false });
        }
    }
    // South interior upper gallery doors above the entrance arch
    for (let dx = -15; dx <= 15; dx += 3) {
        if (Math.abs(dx) <= 4) {
            put(cx + dx, 15, cz + halfD - 1, 'obsidian');
            put(cx + dx, 16, cz + halfD - 1, 'mysterious_door', { open: false });
        } else {
            for (const doorY of [10, 16]) {
                put(cx + dx, doorY - 1, cz + halfD - 1, 'obsidian');
                put(cx + dx, doorY, cz + halfD - 1, 'mysterious_door', { open: false });
            }
        }
    }

    // 7. Colossal Block-Built Sign on the North Sanctuary Wall: MERCATOR / x / VOID
    writeBlockSignTextServer(cx, 17, cz - halfD + 1, 'MERCATOR', 'glowstone', put);
    writeBlockSignTextServer(cx, 11, cz - halfD + 1, 'x', 'redstone_block', put);
    writeBlockSignTextServer(cx, 5, cz - halfD + 1, 'VOID', 'glowstone', put);

    // 8. Central Altar Dais & Special Void Chest Dropping the Void Flask
    for (let dx = -4; dx <= 4; dx++) {
        for (let dz = -4; dz <= 4; dz++) {
            put(cx + dx, 2, cz + dz, (Math.abs(dx) === 4 || Math.abs(dz) === 4) ? 'void_log' : 'obsidian');
            if (Math.abs(dx) <= 2 && Math.abs(dz) <= 2) {
                put(cx + dx, 3, cz + dz, (Math.abs(dx) === 2 && Math.abs(dz) === 2) ? 'glowstone' : 'obsidian');
            }
        }
    }
    for (const [px, pz] of [[-3, -3], [3, -3], [-3, 3], [3, 3]]) {
        for (let gy = 3; gy <= 8; gy++) put(cx + px, gy, cz + pz, 'void_log');
        put(cx + px, 9, cz + pz, 'lantern');
    }
    put(cx, 4, cz, 'obsidian');
    put(cx, 5, cz, 'void_chest', { isCathedralChest: true });

    // 9. Spawn Many Bustling Normal Mercators Throughout the Cathedral
    const mercatorOffsets = [
        [-7, -10], [7, -10],
        [-13, -7], [13, -7],
        [-7, -1],  [7, -1],
        [-13, 4],  [13, 4],
        [-6, 11],  [6, 11]
    ];
    for (const [mx, mz] of mercatorOffsets) {
        const m = spawnMob('mercator', (cx + mx) * BLOCK_SIZE, 2.5 * BLOCK_SIZE, (cz + mz) * BLOCK_SIZE, dim);
        broadcast({ type: 'entity_update', mob: m });
    }

    if (!updatesOut && updates.length > 0) {
        broadcast({ type: 'world_sync', modifications: updates });
    }
    broadcast({ type: 'void_cathedral_sync', pos: voidCathedralPos });
}

function ensureVoidCathedralGeneratedServer() {
    if (voidCathedralPos) return;
    buildVoidCathedralServer(null);
}

function buildVoidTreeServer(x, y, z, dim, radius = 2, updates = null) {
    const put = (wx, wy, wz, t, st = {}) => {
        if (wy <= 0) return;
        addBlock(wx, wy, wz, t, dim, st);
        if (updates) updates.push({ x: wx, y: wy, z: wz, type: t, dim, state: st });
    };
    const h = 4 + Math.floor(Math.random() * 2);
    for (let i = 0; i < h; i++) put(x, y + i * BLOCK_SIZE, z, 'void_log');
    for (let dx = -radius; dx <= radius; dx++) {
        for (let dy = -1; dy <= radius; dy++) {
            for (let dz = -radius; dz <= radius; dz++) {
                if (Math.hypot(dx, dy, dz) > radius + 0.45) continue;
                const wx = x + dx * BLOCK_SIZE;
                const wy = y + (h - 1 + dy) * BLOCK_SIZE;
                const wz = z + dz * BLOCK_SIZE;
                if (dx === 0 && dz === 0 && dy <= 0) continue;
                if (!worldBlocks.has(getKey(wx, wy, wz, dim))) {
                    put(wx, wy, wz, 'void_leaves');
                }
            }
        }
    }
}

function ensureVoidSeaGeneratedServer() {
    if (voidSeaGenerated) return;
    voidSeaGenerated = true;
    voidEvaluatedSectors.add('0,0');

    const dim = 'the_void';
    const x = 0;
    const y = 2 * BLOCK_SIZE; // Rests slightly above y=0 bedrock (dy=-1 sits directly on y=1*BLOCK_SIZE)
    const z = 0;
    const r = 12;
    const updates = [];
    const put = (wx, wy, wz, t, st = {}) => {
        if (wy <= 0) return;
        addBlock(wx, wy, wz, t, dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: t, dim, state: st });
    };

    for (let dx = -r; dx <= r; dx++) {
        for (let dy = -1; dy <= 2; dy++) {
            for (let dz = -r; dz <= r; dz++) {
                const dist = Math.sqrt(dx * dx + dy * dy + dz * dz);
                if (dist > r) continue;
                if (dy > 0 && Math.random() > 0.4) continue;

                const wx = x + dx * BLOCK_SIZE;
                const wy = y + dy * BLOCK_SIZE;
                const wz = z + dz * BLOCK_SIZE;

                if (dy === 0 || dy === 1 || dy === 2) {
                    if (dx > -5 && dx < 5 && dz > -5 && dz < 5) {
                        if (dy === 0) {
                            put(wx, wy, wz, 'void_sand');
                        } else if (dy === 1) {
                            put(wx, wy, wz, 'void_water', { level: 8 });
                            if (dx === 0 && dz === 0) put(wx, wy + BLOCK_SIZE, wz, 'void_lily_pad');
                            else if (Math.random() < 0.15) put(wx, wy + BLOCK_SIZE, wz, 'void_lily_pad');
                        }
                    } else {
                        if (!worldBlocks.has(getKey(wx, wy, wz, dim))) {
                            put(wx, wy, wz, 'void_turf');
                            if (Math.random() < 0.08) {
                                put(wx, wy + BLOCK_SIZE, wz, 'void_blossom');
                            } else if (Math.random() < 0.025 && dist > 5) {
                                buildVoidTreeServer(wx, wy + BLOCK_SIZE, wz, dim, 2, updates);
                            }
                        }
                    }
                } else if (dy === -1) {
                    put(wx, wy, wz, 'void_soil');
                }
            }
        }
    }

    // Picnic Blanket (Void-themed) & guaranteed turf floor beneath it
    for (let cx = 6; cx <= 9; cx++) {
        for (let cz = 6; cz <= 9; cz++) {
            const wx = x + cx * BLOCK_SIZE;
            const wz = z + cz * BLOCK_SIZE;
            if (!worldBlocks.has(getKey(wx, y, wz, dim))) put(wx, y, wz, 'void_turf');
            put(wx, y + BLOCK_SIZE, wz, 'void_carpet');
        }
    }

    // Tork's signature tree, sign, and Spiritual Reflection
    put(x - 6 * BLOCK_SIZE, y, z, 'void_turf');
    put(x - 6 * BLOCK_SIZE, y + BLOCK_SIZE, z, 'void_log');
    put(x - 6 * BLOCK_SIZE, y + 2 * BLOCK_SIZE, z, 'void_log');
    put(x - 6 * BLOCK_SIZE, y + 3 * BLOCK_SIZE, z, 'void_log');
    put(x - 5 * BLOCK_SIZE, y + 2 * BLOCK_SIZE, z, 'void_sign', { text: "The Void Sea\nI am here\n-Tork" });
    buildVoidTreeServer(x - 6 * BLOCK_SIZE, y + 4 * BLOCK_SIZE, z, dim, 3, updates);

    if (!mobs.some(m => m.type === 'tork_spirit' && m.dim === dim && !m.isDead)) {
        const ts = spawnMob('tork_spirit', x - 4 * BLOCK_SIZE, y + 1.5 * BLOCK_SIZE, z, dim);
        ts.lookAt = { x: 0, y: y + 1.5 * BLOCK_SIZE, z: 32 };
        broadcast({ type: 'entity_update', mob: ts });
    }

    if (!voidCathedralPos) {
        buildVoidCathedralServer(updates);
    }

    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function buildVoidCabinServer(centerGx, centerGz) {
    const dim = 'the_void';
    const updates = [];
    const put = (gx, gy, gz, t, st = {}) => {
        if (gy <= 0) return;
        const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
        addBlock(wx, wy, wz, t, dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: t, dim, state: st });
    };

    // 7x7 Wooden Cabin resting on y=1 (directly above infinite y=0 bedrock)
    for (let dx = -3; dx <= 3; dx++) {
        for (let dz = -3; dz <= 3; dz++) {
            const gx = centerGx + dx;
            const gz = centerGz + dz;
            // Sturdy wooden floor & front porch step
            put(gx, 1, gz, 'wood');
            const isEdge = (Math.abs(dx) === 3 || Math.abs(dz) === 3);
            const isCorner = (Math.abs(dx) === 3 && Math.abs(dz) === 3);
            const isDoor = (dx === 0 && dz === 3);
            const isWindow = ((Math.abs(dx) === 3 && dz === 0) || (dx === 0 && dz === -3));

            if (isEdge) {
                for (let gy = 2; gy <= 4; gy++) {
                    if (isDoor && (gy === 2 || gy === 3)) {
                        if (gy === 2) put(gx, gy, gz, 'door', { open: false });
                        continue;
                    }
                    if (isWindow && gy === 3) {
                        put(gx, gy, gz, 'fence');
                        continue;
                    }
                    put(gx, gy, gz, isCorner ? 'void_log' : 'wood');
                }
            }
            // Pitched timber roof
            put(gx, 5, gz, isEdge ? 'wooden_slab' : 'wood');
            if (Math.abs(dx) <= 2 && Math.abs(dz) <= 2) {
                put(gx, 6, gz, (Math.abs(dx) === 2 || Math.abs(dz) === 2) ? 'wooden_slab' : 'wood');
            }
        }
    }
    // Small front porch posts
    put(centerGx - 2, 1, centerGz + 4, 'wooden_slab');
    put(centerGx - 1, 1, centerGz + 4, 'wooden_slab');
    put(centerGx, 1, centerGz + 4, 'wooden_slab');
    put(centerGx + 1, 1, centerGz + 4, 'wooden_slab');
    put(centerGx + 2, 1, centerGz + 4, 'wooden_slab');
    put(centerGx - 2, 2, centerGz + 4, 'fence');
    put(centerGx + 2, 2, centerGz + 4, 'fence');

    // 2 to 3 Void Chests inside the Cabin
    const chestSpots = [
        [centerGx - 2, 2, centerGz - 2],
        [centerGx + 2, 2, centerGz - 2],
        [centerGx - 2, 2, centerGz + 1],
        [centerGx + 2, 2, centerGz + 1]
    ].sort(() => Math.random() - 0.5);
    const chestCount = 2 + (Math.random() < 0.5 ? 1 : 0);
    for (let i = 0; i < chestCount; i++) {
        const [cx, cy, cz] = chestSpots[i];
        put(cx, cy, cz, 'void_chest');
    }

    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function updateVoidDimensionServer(delta, activePlayers) {
    const voidPlayers = activePlayers.filter(p => p.dim === 'the_void' && p.health > 0);
    if (voidPlayers.length === 0) return;

    ensureVoidSeaGeneratedServer();
    ensureVoidCathedralGeneratedServer();

    // 1. Periodically generate Wooden Cabins in unvisited sectors as players wander
    for (const pl of voidPlayers) {
        const curSx = Math.round((pl.x / BLOCK_SIZE) / VOID_CABIN_SECTOR_BLOCKS);
        const curSz = Math.round((pl.z / BLOCK_SIZE) / VOID_CABIN_SECTOR_BLOCKS);
        for (let dsx = -1; dsx <= 1; dsx++) {
            for (let dsz = -1; dsz <= 1; dsz++) {
                const sx = curSx + dsx;
                const sz = curSz + dsz;
                const sKey = `${sx},${sz}`;
                if (voidEvaluatedSectors.has(sKey)) continue;
                voidEvaluatedSectors.add(sKey);
                if (sx === 0 && sz === 0) continue; // Reserved for Void Sea

                if (Math.random() < 0.30) {
                    const offsetGx = Math.floor((Math.random() - 0.5) * 16);
                    const offsetGz = Math.floor((Math.random() - 0.5) * 16);
                    buildVoidCabinServer(sx * VOID_CABIN_SECTOR_BLOCKS + offsetGx, sz * VOID_CABIN_SECTOR_BLOCKS + offsetGz);
                }
            }
        }
    }

    // 2. Spawn Dark Voidlings near players in darkness (multi-player safe)
    voidMobSpawnTimer += delta;
    if (voidMobSpawnTimer < 2.6) return;
    voidMobSpawnTimer = 0;

    // Despawn naturally spawned Dark Voidlings far from ALL players in the_void
    const despawnDist = 68 * BLOCK_SIZE;
    let activeVoidlingCount = 0;
    for (const m of mobs) {
        if (m.isDead || m.dim !== 'the_void') continue;
        if (m.type === 'voidling' || m.type === 'void_weaver' || m.type === 'void_behemoth') {
            if (m.naturalSpawn) {
                const nearAny = voidPlayers.some(pl => Math.hypot(pl.x - m.x, pl.z - m.z) < despawnDist);
                if (!nearAny) {
                    m.isDead = true;
                    broadcast({ type: 'entity_update', mob: m });
                    continue;
                }
            }
            activeVoidlingCount++;
        }
    }

    const mobCap = Math.min(24, voidPlayers.length * 7);
    if (activeVoidlingCount >= mobCap) return;

    const anchor = voidPlayers[Math.floor(Math.random() * voidPlayers.length)];
    for (let attempt = 0; attempt < 8; attempt++) {
        const ang = Math.random() * Math.PI * 2;
        const dist = (16 + Math.random() * 26) * BLOCK_SIZE;
        const sx = Math.round((anchor.x + Math.cos(ang) * dist) / BLOCK_SIZE) * BLOCK_SIZE;
        const sz = Math.round((anchor.z + Math.sin(ang) * dist) / BLOCK_SIZE) * BLOCK_SIZE;

        // Never spawn on top of ANY player in the_void
        if (voidPlayers.some(pl => Math.hypot(pl.x - sx, pl.z - sz) < 14 * BLOCK_SIZE)) continue;

        // Find open floor Y above y=0 virtual bedrock
        let sy = BLOCK_SIZE;
        for (let checkGy = 1; checkGy <= 7; checkGy++) {
            const b1 = worldBlocks.get(getKey(sx, checkGy * BLOCK_SIZE, sz, 'the_void'));
            const b2 = worldBlocks.get(getKey(sx, (checkGy + 1) * BLOCK_SIZE, sz, 'the_void'));
            if ((!b1 || b1.type === 'air') && (!b2 || b2.type === 'air')) {
                sy = checkGy * BLOCK_SIZE;
                break;
            }
        }

        // Reject if anywhere near light!
        if (getLightPowerAt(sx, sy, sz, 'the_void') > 0.05) continue;

        const r = Math.random();
        const mobType = r < 0.62 ? 'voidling' : (r < 0.90 ? 'void_weaver' : 'void_behemoth');
        const spawned = spawnMob(mobType, sx, sy, sz, 'the_void');
        spawned.naturalSpawn = true;
        break;
    }
}

function updateCh5PavilionAmbushServer() {
    if (!spamtonDefeated || ch5PavilionAmbushState.active || ch5DeathByAiState.active) return;

    for (const pl of players.values()) {
        if (pl.dim !== 'ch5_garden' || pl.health <= 0 || pl.battleId) continue;
        const dist = Math.hypot(pl.x - 65 * BLOCK_SIZE, pl.z - 0);
        if (pl.pavilionAmbushNeedsExit) {
            if (dist > 62) pl.pavilionAmbushNeedsExit = false;
            continue;
        }
        if (dist < 40) {
            ch5PavilionAmbushState.active = true;
            ch5PavilionAmbushState.triggerPlayerId = pl.id;
            pl.pavilionAmbushNeedsExit = true;
            const pName = (pl.username || 'Player').trim() || 'Player';
            broadcastToDimension('ch5_garden', {
                type: 'ch5_pavilion_ambush_start',
                triggerPlayerId: pl.id,
                playerName: pName,
                hasLapis: !!turkAiLapisGiven,
                hasVoidWalker: (pl.voidWalkerTimer || 0) > 0
            });
            break;
        }
    }
}

function moveTurkToColosseumServer() {
    let turk = mobs.find(m => m.type === 'turk' && m.dim === 'ch5_garden' && !m.isDead);
    if (!turk) {
        turk = spawnMob('turk', 91 * BLOCK_SIZE, 3 * BLOCK_SIZE, -30 * BLOCK_SIZE, 'ch5_garden');
    }
    if (!ch5DeathByAiState.turkSavedPos) {
        ch5DeathByAiState.turkSavedPos = { x: turk.x, y: turk.y, z: turk.z };
    }
    turk.isInColosseumCutscene = true;
    turk.x = 511.8 * BLOCK_SIZE;
    turk.y = 4.5 * BLOCK_SIZE;
    turk.z = -289.0 * BLOCK_SIZE;
    turk.vx = 0; turk.vy = 0; turk.vz = 0;
    turk.lookAt = { x: 517 * BLOCK_SIZE, y: 4.5 * BLOCK_SIZE, z: -288 * BLOCK_SIZE };
    broadcast({ type: 'entity_update', mob: turk });
    return turk;
}

function restoreTurkFromColosseumServer() {
    const turk = mobs.find(m => m.type === 'turk' && m.dim === 'ch5_garden' && !m.isDead);
    if (turk) {
        turk.isInColosseumCutscene = false;
        if (ch5DeathByAiState.turkSavedPos) {
            turk.x = ch5DeathByAiState.turkSavedPos.x;
            turk.y = ch5DeathByAiState.turkSavedPos.y;
            turk.z = ch5DeathByAiState.turkSavedPos.z;
        }
        broadcast({ type: 'entity_update', mob: turk });
    }
    ch5DeathByAiState.turkSavedPos = null;
}

function clearMobProjectilesServer(mobId) {
    for (let i = projectiles.length - 1; i >= 0; i--) {
        if (projectiles[i] && projectiles[i].ownerId === mobId) {
            projectiles.splice(i, 1);
        }
    }
}

function startDeathByAiFromTurksIdeaServer(mob, player) {
    if (!mob || !player || ch5DeathByAiState.active) return;

    clearMobProjectilesServer(mob.id);
    if (mob.isSpamtonAttacking) mob.isSpamtonAttacking = false;
    if (mob.battle) mob.battle.active = false;
    if (player.battleId === mob.id) player.battleId = null;
    restoreFleeingOwca(player);

    // Keep Spamton present in the Colosseum looking toward Turk's AI Robot
    mob.x = 518.2 * BLOCK_SIZE;
    mob.y = 4.5 * BLOCK_SIZE;
    mob.z = -288.2 * BLOCK_SIZE;
    mob.vx = 0; mob.vy = 0; mob.vz = 0;
    mob.lookAt = { x: 514.6 * BLOCK_SIZE, y: 4.5 * BLOCK_SIZE, z: -289.5 * BLOCK_SIZE };
    broadcast({ type: 'entity_update', mob });

    const turk = moveTurkToColosseumServer();
    const chosenPrompt = DEATH_BY_AI_PROMPTS[Math.floor(Math.random() * DEATH_BY_AI_PROMPTS.length)];
    const pName = (player.username || 'Player').trim() || 'Player';

    ch5DeathByAiState.active = true;
    ch5DeathByAiState.judging = false;
    ch5DeathByAiState.prompt = chosenPrompt;
    ch5DeathByAiState.playerId = player.id;
    ch5DeathByAiState.playerName = pName;
    ch5DeathByAiState.spamtonId = mob.id;
    ch5DeathByAiState.lastSurvivor = null;

    broadcastToDimension('ch5_garden', {
        type: 'ch5_death_by_ai_start',
        prompt: chosenPrompt,
        playerName: pName,
        spamtonId: mob.id,
        turkId: turk ? turk.id : null
    });
}

async function runDeathByAiOpenAiJudgmentServer(strategy, apiKey) {
    if (!ch5DeathByAiState.active || ch5DeathByAiState.judging) return;
    ch5DeathByAiState.judging = true;

    const promptText = ch5DeathByAiState.prompt || DEATH_BY_AI_PROMPTS[0];
    const pName = ch5DeathByAiState.playerName || 'Player';
    const cleanStrategy = (typeof strategy === 'string' && strategy.trim()) ? strategy.trim().slice(0, 140) : 'panics and does nothing';

    let verdict = null;
    try {
        if (!apiKey || typeof apiKey !== 'string' || !apiKey.trim()) {
            throw new Error('missing_api_key');
        }
        const resp = await fetch('https://api.openai.com/v1/chat/completions', {
            method: 'POST',
            headers: {
                'Content-Type': 'application/json',
                'Authorization': `Bearer ${apiKey.trim()}`
            },
            body: JSON.stringify({
                model: 'gpt-4o-mini',
                messages: [
                    {
                        role: 'system',
                        content:
                            "You are the dramatic, darkly funny survival-judging AI narrator from 'Death By AI' operating inside an AI JavaScript Minecraft clone (Voxel World / AIJSMC) with Deltarune elements. " +
                            "Two contestants—the Player and Spamton G. Spamton—face the same survival scenario. " +
                            "You MUST choose EXACTLY ONE survivor ('player' or 'spamton'); the other MUST perish. Judge fairly and humorously based on how clever, chaotic, or viable each response is. " +
                            "Write the outcome as a third-person narrative story (referring to both contestants by name in third person, never second person 'you'). " +
                            "It must read as prose narration rather than a dialogue script—do NOT format lines as 'Character: ...' dialogue exchanges, though brief quoted speech woven naturally into the narration is allowed if it fits. " +
                            "Split the story into two halves as arrays of short narration lines (each line starting with '* ' and under 120 characters so it fits cleanly in a text box). " +
                            "first_half MUST build suspense showing what both parties attempt WITHOUT revealing who lives or dies yet. " +
                            "second_half MUST conclude the story immediately after the survival verdict is revealed, describing how the surviving party made it and how the losing party met their demise."
                    },
                    {
                        role: 'user',
                        content:
                            `Survival Scenario: ${promptText}\n\n` +
                            `Contestant 1 (player, named "${pName}") tries to: ${cleanStrategy}\n\n` +
                            `Contestant 2 (spamton, Spamton G. Spamton) tries to: ${getRandomSpamtonDeathByAiResponse(promptText)}`
                    }
                ],
                response_format: {
                    type: 'json_schema',
                    json_schema: {
                        name: 'death_by_ai_judgment',
                        strict: true,
                        schema: {
                            type: 'object',
                            properties: {
                                first_half: {
                                    type: 'array',
                                    items: { type: 'string' },
                                    description: '2 to 4 short Deltarune dialogue lines building suspense before revealing who survived.'
                                },
                                survivor: {
                                    type: 'string',
                                    enum: ['player', 'spamton'],
                                    description: 'Exactly one surviving party.'
                                },
                                second_half: {
                                    type: 'array',
                                    items: { type: 'string' },
                                    description: '2 to 4 short Deltarune dialogue lines concluding how the survivor made it and the other perished.'
                                }
                            },
                            required: ['first_half', 'survivor', 'second_half'],
                            additionalProperties: false
                        }
                    }
                }
            })
        });

        if (!resp.ok) throw new Error(`openai_http_${resp.status}`);
        const data = await resp.json();
        const content = data?.choices?.[0]?.message?.content;
        const parsed = JSON.parse(content);
        if (parsed && (parsed.survivor === 'player' || parsed.survivor === 'spamton') && Array.isArray(parsed.first_half) && Array.isArray(parsed.second_half)) {
            verdict = {
                first_half: parsed.first_half.map(s => String(s || '').trim()).filter(Boolean),
                survivor: parsed.survivor,
                second_half: parsed.second_half.map(s => String(s || '').trim()).filter(Boolean)
            };
        }
    } catch (e) {
        console.error('Death By AI OpenAI error:', e.message);
    }

    if (!verdict) {
        const picked = Math.random() < 0.5 ? 'player' : 'spamton';
        verdict = {
            first_half: [
                `* The AI Robot's visor crackles with static as it evaluates both survival plans...`,
                `* ${pName} leaps into action while Spamton hurls a fistful of expired coupons at the chaos!`
            ],
            survivor: picked,
            second_half: picked === 'player'
                ? [
                    `* Against all odds, ${pName}'s desperate gamble actually works!`,
                    `* Spamton trips over his own [[1997]] sales binder and gets swept away by the disaster!`
                ]
                : [
                    `* ${pName}'s plan backfires spectacularly at the worst possible second!`,
                    `* Somehow, Spamton hides behind a cardboard cutout of himself and walks away unscathed!`
                ]
        };
    }

    ch5DeathByAiState.lastSurvivor = verdict.survivor;
    broadcastToDimension('ch5_garden', {
        type: 'ch5_death_by_ai_result',
        verdict
    });
}

function ensureDeathByAiBotAtMarketServer() {
    if (!spamtonDefeated) return null;
    let bot = mobs.find(m => m.type === 'death_by_ai_bot' && m.dim === 'ch5_garden' && !m.isDead);
    if (!bot) {
        bot = spawnMob('death_by_ai_bot', 93 * BLOCK_SIZE, 3 * BLOCK_SIZE, -30 * BLOCK_SIZE, 'ch5_garden');
        bot.lookAt = { x: 91 * BLOCK_SIZE, y: 3 * BLOCK_SIZE, z: -24 * BLOCK_SIZE };
        broadcast({ type: 'entity_update', mob: bot });
    }
    return bot;
}

function finalizeDeathByAiOutcomeServer(outcome, triggerPlayer) {
    if (!ch5DeathByAiState.active) return;
    if (ch5DeathByAiState.playerId && triggerPlayer && triggerPlayer.id !== ch5DeathByAiState.playerId) return;

    const p = (ch5DeathByAiState.playerId ? players.get(ch5DeathByAiState.playerId) : null) || triggerPlayer;
    const spMob = mobs.find(m => m.id === ch5DeathByAiState.spamtonId || (m.type === 'spamton' && m.dim === 'ch5_garden' && !m.isDead));

    if (outcome === 'spamton_died') {
        if (ch5DeathByAiState.lastSurvivor !== 'player' || ch5DeathByAiState.spamtonDeathHandled) return;
        ch5DeathByAiState.spamtonDeathHandled = true;
        spamtonDefeated = true;
        if (spMob) {
            spMob.isDead = true;
            broadcast({ type: 'entity_update', mob: spMob });
        }
        ch5GardenCutsceneState.spamtonIntroActive = false;
        broadcastToDimension('ch5_garden', { type: 'ch5_spamton_defeated' });
        return; // Wait for 'give_lapis_and_leave' and 'cleanup'
    }

    if (outcome === 'give_lapis_and_leave') {
        if (ch5DeathByAiState.lastSurvivor !== 'player') return;
        if (p && !ch5DeathByAiState.lapisGranted) {
            ch5DeathByAiState.lapisGranted = true;
            if (p.mode === 'survival') {
                p.inventory['lapis'] = (p.inventory['lapis'] || 0) + 1;
                const client = getClientById(p.id);
                if (client) client.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
            }
        }
        return;
    }

    if (outcome === 'cleanup') {
        if (ch5DeathByAiState.lastSurvivor !== 'player') return;
        restoreTurkFromColosseumServer();
        ensureDeathByAiBotAtMarketServer();
        ch5DeathByAiState.active = false;
        ch5DeathByAiState.judging = false;
        ch5DeathByAiState.lapisGranted = false;
        ch5DeathByAiState.spamtonDeathHandled = false;
        return;
    }

    if (outcome === 'player_died') {
        if (ch5DeathByAiState.lastSurvivor !== 'spamton') return;
        restoreTurkFromColosseumServer();
        ch5DeathByAiState.active = false;
        ch5DeathByAiState.judging = false;
        ch5GardenCutsceneState.spamtonIntroActive = false;

        if (spMob) {
            spMob.spamtonRawDmg = 0;
            spMob.health = SPAMTON_MAX_HP;
            spMob.x = 517 * BLOCK_SIZE;
            spMob.y = 4.5 * BLOCK_SIZE;
            spMob.z = -290 * BLOCK_SIZE;
            broadcast({ type: 'entity_update', mob: spMob });
        }

        if (p) {
            const client = getClientById(p.id);
            const rp = getCh5RespawnPos(p);
            p.health = 20; p.x = rp.x; p.y = rp.y; p.z = rp.z;
            if (client) {
                client.send(JSON.stringify({ type: 'damage', health: 20 }));
                client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                client.send(JSON.stringify({
                    type: 'deltarune_text',
                    text: ["* Your party fell in battle..."]
                }));
            }
            const rMob = mobs.find(m => m.type === 'ralsei' && m.ownerId === p.id && !m.isDead);
            if (rMob) { rMob.dim = 'ch5_garden'; rMob.x = rp.x + 6; rMob.y = rp.y - 10; rMob.z = rp.z; broadcast({ type: 'entity_update', mob: rMob }); }
            const oMob = mobs.find(m => m.type === 'owca' && m.ownerId === p.id && !m.isDead);
            if (oMob) { oMob.dim = 'ch5_garden'; oMob.x = rp.x - 6; oMob.y = rp.y - 10; oMob.z = rp.z; broadcast({ type: 'entity_update', mob: oMob }); }
        }
    }
}

// Giant Fancy Desert Market Totem holding up a singular 2fa_block at (517, 11, -296)
const CH5_COLOSSEUM_TOTEM_BLUEPRINT = [
    // gy = 5: Grand 5x3 stepped plinth
    { gx: 515, gy: 5, gz: -297, type: 'cobblestone', state: {} },
    { gx: 516, gy: 5, gz: -297, type: 'sandstone', state: {} },
    { gx: 517, gy: 5, gz: -297, type: 'sandstone', state: {} },
    { gx: 518, gy: 5, gz: -297, type: 'sandstone', state: {} },
    { gx: 519, gy: 5, gz: -297, type: 'cobblestone', state: {} },
    { gx: 515, gy: 5, gz: -296, type: 'market_awning', state: {} },
    { gx: 516, gy: 5, gz: -296, type: 'sandstone', state: {} },
    { gx: 517, gy: 5, gz: -296, type: 'sandstone', state: {} },
    { gx: 518, gy: 5, gz: -296, type: 'sandstone', state: {} },
    { gx: 519, gy: 5, gz: -296, type: 'market_awning', state: {} },
    { gx: 515, gy: 5, gz: -295, type: 'cobblestone', state: {} },
    { gx: 516, gy: 5, gz: -295, type: 'sandstone', state: {} },
    { gx: 517, gy: 5, gz: -295, type: 'sandstone', state: {} },
    { gx: 518, gy: 5, gz: -295, type: 'sandstone', state: {} },
    { gx: 519, gy: 5, gz: -295, type: 'cobblestone', state: {} },
    // gy = 6: Lower trunk, corner carpets, & chest Market Sign
    { gx: 515, gy: 6, gz: -295, type: 'market_carpet_1', state: {} },
    { gx: 519, gy: 6, gz: -295, type: 'market_carpet_2', state: {} },
    { gx: 515, gy: 6, gz: -297, type: 'market_carpet_2', state: {} },
    { gx: 519, gy: 6, gz: -297, type: 'market_carpet_1', state: {} },
    { gx: 516, gy: 6, gz: -296, type: 'sandstone', state: {} },
    { gx: 517, gy: 6, gz: -296, type: 'market_awning', state: {} },
    { gx: 518, gy: 6, gz: -296, type: 'sandstone', state: {} },
    { gx: 517, gy: 6, gz: -297, type: 'cobblestone', state: {} },
    { gx: 517, gy: 6, gz: -295, type: 'market_sign', state: {} },
    // gy = 7: Waist pillar & hanging wing lanterns
    { gx: 514, gy: 7, gz: -296, type: 'lantern', state: {} },
    { gx: 516, gy: 7, gz: -296, type: 'market_awning', state: {} },
    { gx: 517, gy: 7, gz: -296, type: 'sandstone', state: {} },
    { gx: 518, gy: 7, gz: -296, type: 'market_awning', state: {} },
    { gx: 517, gy: 7, gz: -297, type: 'sandstone', state: {} },
    { gx: 520, gy: 7, gz: -296, type: 'lantern', state: {} },
    // gy = 8: 7-wide grand shoulder beam & twin Market Signs
    { gx: 514, gy: 8, gz: -296, type: 'sandstone', state: {} },
    { gx: 515, gy: 8, gz: -296, type: 'market_awning', state: {} },
    { gx: 516, gy: 8, gz: -296, type: 'sandstone', state: {} },
    { gx: 517, gy: 8, gz: -296, type: 'cobblestone', state: {} },
    { gx: 518, gy: 8, gz: -296, type: 'sandstone', state: {} },
    { gx: 519, gy: 8, gz: -296, type: 'market_awning', state: {} },
    { gx: 520, gy: 8, gz: -296, type: 'sandstone', state: {} },
    { gx: 516, gy: 8, gz: -295, type: 'market_sign', state: {} },
    { gx: 518, gy: 8, gz: -295, type: 'market_sign', state: {} },
    // gy = 9: 9-wide uplifted arms & woven stick_roof totem visage
    { gx: 513, gy: 9, gz: -296, type: 'market_awning', state: {} },
    { gx: 514, gy: 9, gz: -296, type: 'sandstone', state: {} },
    { gx: 516, gy: 9, gz: -296, type: 'stick_roof', state: {} },
    { gx: 517, gy: 9, gz: -296, type: 'sandstone', state: {} },
    { gx: 518, gy: 9, gz: -296, type: 'stick_roof', state: {} },
    { gx: 520, gy: 9, gz: -296, type: 'sandstone', state: {} },
    { gx: 521, gy: 9, gz: -296, type: 'market_awning', state: {} },
    // gy = 10: Raised outer hand platforms (Void Weaver lands on gx=514) & central chalice cradle
    { gx: 513, gy: 10, gz: -296, type: 'sandstone', state: {} },
    { gx: 514, gy: 10, gz: -296, type: 'sandstone', state: {} },
    { gx: 516, gy: 10, gz: -296, type: 'market_awning', state: {} },
    { gx: 517, gy: 10, gz: -296, type: 'sandstone', state: {} },
    { gx: 518, gy: 10, gz: -296, type: 'market_awning', state: {} },
    { gx: 520, gy: 10, gz: -296, type: 'sandstone', state: {} },
    { gx: 521, gy: 10, gz: -296, type: 'sandstone', state: {} },
    // gy = 11: Outer fence finials, chalice carpets, & THE SINGULAR 2FA BLOCK
    { gx: 513, gy: 11, gz: -296, type: 'fence', state: {} },
    { gx: 516, gy: 11, gz: -296, type: 'market_carpet_1', state: {} },
    { gx: 517, gy: 11, gz: -296, type: '2fa_block', state: {} },
    { gx: 518, gy: 11, gz: -296, type: 'market_carpet_2', state: {} },
    { gx: 521, gy: 11, gz: -296, type: 'fence', state: {} },
    // gy = 12: Twin crown lanterns
    { gx: 513, gy: 12, gz: -296, type: 'lantern', state: {} },
    { gx: 521, gy: 12, gz: -296, type: 'lantern', state: {} }
];

function commitCh5ColosseumTotemBlocksServer() {
    if (ch5GardenCutsceneState.colosseumTotemBlocksPlaced) return;
    ch5GardenCutsceneState.colosseumTotemBlocksPlaced = true;
    const dim = 'ch5_garden';
    const updates = [];
    for (const b of CH5_COLOSSEUM_TOTEM_BLUEPRINT) {
        const wx = b.gx * BLOCK_SIZE, wy = b.gy * BLOCK_SIZE, wz = b.gz * BLOCK_SIZE;
        const st = JSON.parse(JSON.stringify(b.state || {}));
        addBlock(wx, wy, wz, b.type, dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: b.type, dim, state: st });
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function commitCh5ColosseumFloweryVanishServer() {
    if (ch5GardenCutsceneState.colosseumFloweryVanished) return;
    ch5GardenCutsceneState.colosseumFloweryVanished = true;
    mobs.forEach(m => {
        if (m.type === 'flowery' && m.dim === 'ch5_garden' && m.isColosseumFlowery && !m.isDead) {
            m.y = -250;
            m.isDead = true;
            broadcast({ type: 'entity_update', mob: m });
        }
    });
}

function commitCh5ColosseumVoidWeaverServer() {
    if (ch5GardenCutsceneState.colosseumTotemFallbackInterval) {
        clearInterval(ch5GardenCutsceneState.colosseumTotemFallbackInterval);
        ch5GardenCutsceneState.colosseumTotemFallbackInterval = null;
    }
    commitCh5ColosseumTotemBlocksServer();
    commitCh5ColosseumFloweryVanishServer();
    if (ch5GardenCutsceneState.colosseumWeaverSpawned) return;
    ch5GardenCutsceneState.colosseumWeaverSpawned = true;
    // Spawn real hostile Void Weaver on the arena floor right in aggro range of the player
    spawnMob('void_weaver', 516 * BLOCK_SIZE, 5.5 * BLOCK_SIZE, -283 * BLOCK_SIZE, 'ch5_garden');
}

// A few glitch blocks replacing parts of the 2FA Totem after Mercator is defeated
const CH5_COLOSSEUM_GLITCH_BLOCKS = [
    { gx: 517, gy: 5, gz: -295 },
    { gx: 516, gy: 6, gz: -296 },
    { gx: 518, gy: 6, gz: -296 },
    { gx: 517, gy: 8, gz: -296 }
];

const SPAMTON_MAX_HP = 1000;
const SPAMTON_CURVE_SCALE = 40;

function applySpamtonBattleDamage(mob, rawDmg) {
    if (!mob || rawDmg <= 0) return;
    mob.spamtonRawDmg = (mob.spamtonRawDmg || 0) + rawDmg;
    const x = 1 + (mob.spamtonRawDmg / SPAMTON_CURVE_SCALE);
    mob.health = Math.max(1, Math.ceil(SPAMTON_MAX_HP / x));
}

const RALSEI_SPAMTON_DEFEAT_LINES = [
    [
        "* Ralsei: \"*pant*... *pant*... Are you alright?! That felt completely impossible...\"",
        "* Ralsei: \"Nothing we did moved his MERCY at all, and our attacks barely scratched him at the end!\"",
        "* Ralsei: \"Maybe we should leave him be for now and try finishing up other loose ends in the meantime...\""
    ],
    [
        "* Ralsei: \"Ugh... fighting him head-on feels totally impossible right now...\"",
        "* Ralsei: \"It's like he refuses to go down or listen to reason no matter what we try!\"",
        "* Ralsei: \"Why don't we go wrap up some other loose ends in the meantime and come back later?\""
    ],
    [
        "* Ralsei: \"I-I don't think there's any way to win that battle as things are... it feels impossible!\"",
        "* Ralsei: \"Even when his health got down to a tiny sliver, he just wouldn't fall...\"",
        "* Ralsei: \"Let's hold off for now and focus on finishing up other loose ends in the meantime!\""
    ],
    [
        "* Ralsei: \"Goodness... that battle really feels impossible right now, doesn't it?\"",
        "* Ralsei: \"Acting doesn't tire him out, and attacking hits a wall the lower his HP gets...\"",
        "* Ralsei: \"Maybe you should try finishing up other loose ends around the world in the meantime!\""
    ]
];

function getRandomRalseiSpamtonDefeatLines() {
    return RALSEI_SPAMTON_DEFEAT_LINES[Math.floor(Math.random() * RALSEI_SPAMTON_DEFEAT_LINES.length)];
}

function spawnCh5ColosseumGlitchBlocksServer() {
    if (ch5GardenCutsceneState.spamtonGlitchSpawned) return;
    commitCh5ColosseumTotemBlocksServer();
    ch5GardenCutsceneState.colosseumBeamGone = true;
    ch5GardenCutsceneState.spamtonGlitchSpawned = true;

    const dim = 'ch5_garden';
    const updates = [];
    for (const b of CH5_COLOSSEUM_GLITCH_BLOCKS) {
        const wx = b.gx * BLOCK_SIZE, wy = b.gy * BLOCK_SIZE, wz = b.gz * BLOCK_SIZE;
        const st = { isSpamtonTrigger: true };
        addBlock(wx, wy, wz, 'glitch_block', dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: 'glitch_block', dim, state: st });
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function triggerCh5SpamtonEncounterServer(triggerPlayer) {
    if (!triggerPlayer || triggerPlayer.dim !== 'ch5_garden' || !ch5GardenCutsceneState.spamtonGlitchSpawned) return;
    if (ch5GardenCutsceneState.spamtonIntroActive) return;

    let spMob = mobs.find(m => m.type === 'spamton' && m.dim === 'ch5_garden' && !m.isDead);
    if (spMob && spMob.battle && spMob.battle.active) return;

    const isRematch = !!spMob;
    if (!spMob) {
        spMob = spawnMob('spamton', 517 * BLOCK_SIZE, 4.5 * BLOCK_SIZE, -290 * BLOCK_SIZE, 'ch5_garden');
        spMob.isCh5Spamton = true;
        spMob.health = SPAMTON_MAX_HP;
        spMob.spamtonRawDmg = 0;
        spMob.lookAt = { x: triggerPlayer.x, y: spMob.y, z: triggerPlayer.z };
    } else {
        spMob.health = SPAMTON_MAX_HP;
        spMob.spamtonRawDmg = 0;
        spMob.x = 517 * BLOCK_SIZE;
        spMob.y = 4.5 * BLOCK_SIZE;
        spMob.z = -290 * BLOCK_SIZE;
        broadcast({ type: 'entity_update', mob: spMob });
    }

    ch5GardenCutsceneState.spamtonSpawned = true;
    ch5GardenCutsceneState.spamtonIntroActive = true;
    ch5GardenCutsceneState.spamtonTargetPlayerId = triggerPlayer.id;

    players.forEach(pl => {
        if (pl.dim === 'ch5_garden') {
            const c = getClientById(pl.id);
            if (c) {
                const pkt = { type: 'ch5_spamton_intro_start', spamtonId: spMob.id };
                if (isRematch) pkt.rematch = 1;
                if (pl.spamtonSpotifyOff) pkt.sOff = 1;
                c.send(JSON.stringify(pkt));
            }
        }
    });
}

function triggerColosseumTotemCutsceneServer(mob, battlePlayer) {
    if (ch5GardenCutsceneState.colosseumTotemStarted) return;
    ch5GardenCutsceneState.colosseumTotemStarted = true;

    // Silently close the Deltarune battle state without showing "You won!" text
    if (battlePlayer) {
        restoreFleeingOwca(battlePlayer);
        if (battlePlayer.battleId === mob.id) battlePlayer.battleId = null;
        battlePlayer.x = 517 * BLOCK_SIZE;
        battlePlayer.y = 4.5 * BLOCK_SIZE + 10;
        battlePlayer.z = -278 * BLOCK_SIZE;
    }
    players.forEach(pl => {
        if (pl.battleId === mob.id) pl.battleId = null;
    });
    if (mob) {
        mob.battle = { active: false };
        mob.vx = 0; mob.vy = 0; mob.vz = 0;
        mob.x = 517 * BLOCK_SIZE;
        mob.y = 4.5 * BLOCK_SIZE;
        mob.z = -287 * BLOCK_SIZE;
    }

    broadcastToDimension('ch5_garden', {
        type: 'ch5_colosseum_totem_cutscene_start',
        floweryId: mob ? mob.id : null
    });

    // Safety fallback ONLY if all players disconnect or leave ch5_garden mid-cutscene
    if (ch5GardenCutsceneState.colosseumTotemFallbackInterval) {
        clearInterval(ch5GardenCutsceneState.colosseumTotemFallbackInterval);
    }
    ch5GardenCutsceneState.colosseumTotemFallbackInterval = setInterval(() => {
        if (!ch5GardenCutsceneState.colosseumTotemStarted || ch5GardenCutsceneState.colosseumWeaverSpawned) {
            clearInterval(ch5GardenCutsceneState.colosseumTotemFallbackInterval);
            ch5GardenCutsceneState.colosseumTotemFallbackInterval = null;
            return;
        }
        let anyGardenPlayer = false;
        players.forEach(pl => {
            if (pl.dim === 'ch5_garden') anyGardenPlayer = true;
        });
        if (!anyGardenPlayer) {
            commitCh5ColosseumVoidWeaverServer();
        }
    }, 2000);
}

// ============================================================================
// CHAPTER 5 POST-COLOSSEUM MERCATOR ROOM & DISPENSER AMBUSH (SERVER)
// ============================================================================
const CH5_MERCATOR_ROOM_BOUNDS = {
    minGx: 497, maxGx: 537,
    minGz: -392, maxGz: -352,
    centerGx: 517, centerGz: -372,
    floorGy: 4
};

const CH5_MERCATOR_AMBUSH_DISPENSERS = [
    { gx: 501, gy: 5, gz: -361, facing: 'east',  dirX:  1, dirZ: 0 },
    { gx: 501, gy: 5, gz: -372, facing: 'east',  dirX:  1, dirZ: 0 },
    { gx: 501, gy: 5, gz: -383, facing: 'east',  dirX:  1, dirZ: 0 },
    { gx: 533, gy: 5, gz: -361, facing: 'west',  dirX: -1, dirZ: 0 },
    { gx: 533, gy: 5, gz: -372, facing: 'west',  dirX: -1, dirZ: 0 },
    { gx: 533, gy: 5, gz: -383, facing: 'west',  dirX: -1, dirZ: 0 },
    { gx: 508, gy: 5, gz: -385, facing: 'south', dirX:  0, dirZ: 1 },
    { gx: 526, gy: 5, gz: -385, facing: 'south', dirX:  0, dirZ: 1 }
];
const CH5_MERCATOR_TOWER_HEIGHT = 10;

const ch5MercatorRoomState = {
    phase: 'initial', // 'initial' | 'market_idle' | 'dialogue' | 'ambush_skyfall' | 'ambush_grace' | 'ambush_firing' | 'mercator_leap' | 'ready_for_battle'
    phaseTimer: 0,
    volleysFired: 0,
    bonusIndices: [],
    mercatorId: null,
    targetPlayerId: null,
    trackedPlayers: new Map() // playerId -> { x, y, z }
};

function isPlayerInsideCh5MercatorRoom(pl, padBlocks = 0) {
    if (!pl || pl.dim !== 'ch5_garden') return false;
    const minX = (CH5_MERCATOR_ROOM_BOUNDS.minGx + 1 - padBlocks) * BLOCK_SIZE;
    const maxX = (CH5_MERCATOR_ROOM_BOUNDS.maxGx - 1 + padBlocks) * BLOCK_SIZE;
    const minZ = (CH5_MERCATOR_ROOM_BOUNDS.minGz + 1 - padBlocks) * BLOCK_SIZE;
    const maxZ = (CH5_MERCATOR_ROOM_BOUNDS.maxGz - 1 + padBlocks) * BLOCK_SIZE;
    return pl.x >= minX && pl.x <= maxX && pl.z >= minZ && pl.z <= maxZ && pl.y >= 2 * BLOCK_SIZE;
}

function getCh5MercatorDeathRespawnPos(pl) {
    if (pl && pl.ch5SavePoint && typeof pl.ch5SavePoint.x === 'number') {
        return { x: pl.ch5SavePoint.x, y: pl.ch5SavePoint.y, z: pl.ch5SavePoint.z };
    }
    // Fallback to the North Colosseum Hallway right by the Save Point outside the room
    return { x: 517 * BLOCK_SIZE, y: 5 * BLOCK_SIZE + 10, z: -334 * BLOCK_SIZE };
}

function getCh5MercatorMarketProps() {
    const props = [];
    const addP = (gx, gy, gz, type, state = {}) => props.push({ gx, gy, gz, type, state });

    // 1. Desert Market Stall (gx = 513..521, gz = -382..-388)
    // Front counter (gz = -383, gy = 5)
    addP(515, 5, -383, 'sandstone');
    addP(516, 5, -383, 'wood');
    addP(517, 5, -383, 'wood');
    addP(518, 5, -383, 'wood');
    addP(519, 5, -383, 'sandstone');
    // Back counter & display blocks (gz = -387)
    for (let gx = 515; gx <= 519; gx++) addP(gx, 5, -387, 'wood');
    addP(515, 6, -387, 'sandstone');
    addP(517, 6, -387, 'market_awning');
    addP(519, 6, -387, 'sandstone');
    // 4 Corner Fence Pillars (gy = 5..7)
    for (const [fx, fz] of [[514, -383], [520, -383], [514, -387], [520, -387]]) {
        for (let fy = 5; fy <= 7; fy++) addP(fx, fy, fz, 'fence');
    }
    // Hanging Lanterns & Front Market Sign
    addP(515, 7, -383, 'lantern');
    addP(519, 7, -383, 'lantern');
    addP(517, 8, -382, 'market_sign');
    // Striped Stall Canopy (gy = 8) & Ridge (gy = 9)
    for (let gx = 513; gx <= 521; gx++) {
        for (let gz = -383; gz >= -388; gz--) {
            addP(gx, 8, gz, ((gx + gz) % 2 === 0) ? 'market_awning' : 'stick_roof');
        }
    }
    for (const gx of [514, 516, 518, 520]) addP(gx, 8, -382, 'market_awning');
    for (let gx = 515; gx <= 519; gx++) {
        for (let gz = -384; gz >= -386; gz--) addP(gx, 9, gz, 'stick_roof');
    }

    // 2. Market Carpet Runner & Side Rugs (gy = 5)
    for (let gx = 516; gx <= 518; gx++) {
        for (let gz = -376; gz >= -381; gz--) {
            addP(gx, 5, gz, ((gx + gz) % 2 === 0) ? 'market_carpet_1' : 'market_carpet_2');
        }
    }
    for (const baseGx of [504, 529]) {
        for (let dx = 0; dx <= 1; dx++) {
            for (let dz = 0; dz <= 1; dz++) {
                const gx = baseGx + dx, gz = -366 - dz;
                addP(gx, 5, gz, ((gx + gz) % 2 === 0) ? 'market_carpet_1' : 'market_carpet_2');
            }
        }
    }

    // 3. Corner Market Crates & Lantern Posts (clear of all 8 dispenser pads)
    const corners = [
        { lx: 500, lz: -355, c1x: 502, c1z: -355, c2x: 500, c2z: -357 },
        { lx: 534, lz: -355, c1x: 532, c1z: -355, c2x: 534, c2z: -357 },
        { lx: 500, lz: -389, c1x: 502, c1z: -389, c2x: null, c2z: null },
        { lx: 534, lz: -389, c1x: 532, c1z: -389, c2x: null, c2z: null }
    ];
    for (const c of corners) {
        addP(c.lx, 5, c.lz, 'sandstone');
        addP(c.lx, 6, c.lz, 'fence');
        addP(c.lx, 7, c.lz, 'lantern');
        addP(c.c1x, 5, c.c1z, 'wood');
        if (c.c2x !== null) addP(c.c2x, 5, c.c2z, 'wood');
    }

    // 4. Mid-Wall Lantern Sconces
    for (const [sx, sz] of [[499, -366], [499, -378], [535, -366], [535, -378]]) {
        addP(sx, 5, sz, 'fence');
        addP(sx, 6, sz, 'lantern');
    }

    return props;
}

function buildCh5MercatorJungleRoomServer(collectUpdates = false) {
    const dim = 'ch5_garden';
    const updates = [];
    const setBlk = (gx, gy, gz, type, state = {}) => {
        const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
        const st = JSON.parse(JSON.stringify(state || {}));
        addBlock(wx, wy, wz, type, dim, st);
        if (collectUpdates) updates.push({ x: wx, y: wy, z: wz, type, dim, state: st });
    };
    const clearBlk = (gx, gy, gz) => {
        const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
        const k = getKey(wx, wy, wz, dim);
        if (worldBlocks.has(k)) {
            worldBlocks.delete(k);
            if (collectUpdates) updates.push({ x: wx, y: wy, z: wz, type: 'air', dim, state: {} });
        }
    };

    const { minGx, maxGx, minGz, maxGz, centerGx, centerGz } = CH5_MERCATOR_ROOM_BOUNDS;

    // 1. Wipe interior space above floor (gy = 5..26, NO ROOF)
    for (let gx = minGx; gx <= maxGx; gx++) {
        for (let gz = maxGz; gz >= minGz; gz--) {
            for (let gy = 5; gy <= 26; gy++) {
                clearBlk(gx, gy, gz);
            }
        }
    }

    // 2. Subfloor (gy = 1..3), Dark Jungle Floor (gy = 4), & Open-Air Perimeter Walls (gy = 5..16)
    for (let gx = minGx; gx <= maxGx; gx++) {
        for (let gz = maxGz; gz >= minGz; gz--) {
            for (let by = 1; by <= 3; by++) setBlk(gx, by, gz, 'jungle_dark_brick');

            const isWall = (gx === minGx || gx === maxGx || gz === maxGz || gz === minGz);
            const inSouthDoor = (gz === maxGz && gx >= 513 && gx <= 521);

            if (isWall) {
                setBlk(gx, 4, gz, inSouthDoor ? 'jungle_stair_slate' : 'jungle_dark_brick');
                for (let wy = 5; wy <= 16; wy++) {
                    if (inSouthDoor && wy <= 13) continue; // Open South entrance archway
                    if (wy === 16) {
                        if ((gx + gz) % 2 === 0) setBlk(gx, wy, gz, 'jungle_dark_brick');
                    } else {
                        const isPilaster = ((gx - minGx) % 8 === 0 && (gz === maxGz || gz === minGz)) ||
                                           ((gz - minGz) % 8 === 0 && (gx === minGx || gx === maxGx));
                        setBlk(gx, wy, gz, (isPilaster && wy <= 14) ? 'jungle_stair_slate' : 'jungle_dark_brick');
                    }
                }
            } else {
                const dist = Math.hypot(gx - centerGx, gz - centerGz);
                const inNorthShrine = (gx >= 514 && gx <= 520 && gz <= -384 && gz >= -388);
                const isRing = Math.abs(dist - 9.5) < 0.85;
                const isWalk = Math.abs(gx - centerGx) <= 2 && gz >= -383 && ((gx + gz) % 2 === 0);
                if (inNorthShrine) setBlk(gx, 4, gz, 'jungle_dark_brick');
                else if (isRing || isWalk) setBlk(gx, 4, gz, 'jungle_stair_slate');
                else setBlk(gx, 4, gz, 'jungle_dark_grass');
            }
        }
    }

    // 3. Decorated but mostly-empty Dark Jungle corner trees, charms, & blossoms
    const treeSpots = [[502, -357], [532, -357], [502, -387], [532, -387]];
    for (const [tx, tz] of treeSpots) {
        for (let ty = 5; ty <= 10; ty++) setBlk(tx, ty, tz, 'jungle_tree_log');
        for (let lx = -2; lx <= 2; lx++) {
            for (let lz = -2; lz <= 2; lz++) {
                if (Math.abs(lx) + Math.abs(lz) > 3) continue;
                for (let ly = 9; ly <= 11; ly++) {
                    if (lx === 0 && lz === 0 && ly <= 10) continue;
                    setBlk(tx + lx, ly, tz + lz, 'jungle_tree_leaves');
                }
            }
        }
        setBlk(tx, 12, tz, 'jungle_tree_leaves');
    }
    setBlk(504, 8, -357, 'jungle_charm');
    setBlk(530, 8, -357, 'jungle_charm');
    setBlk(504, 8, -387, 'jungle_charm');
    setBlk(530, 8, -387, 'jungle_charm');

    setBlk(505, 5, -356, 'flower_pale');
    setBlk(529, 5, -356, 'flower_golden');
    setBlk(505, 5, -388, 'flower_golden');
    setBlk(529, 5, -388, 'flower_pale');
    setBlk(515, 5, -385, 'lantern');
    setBlk(519, 5, -385, 'lantern');

    return updates;
}

function transformCh5MercatorRoomToMarketServer() {
    if (ch5MercatorRoomState.phase !== 'initial') return;
    ch5MercatorRoomState.phase = 'market_idle';
    ch5MercatorRoomState.phaseTimer = 0;

    const dim = 'ch5_garden';
    const { minGx, maxGx, minGz, maxGz, centerGx, centerGz } = CH5_MERCATOR_ROOM_BOUNDS;
    const syncUpdates = [];

    const setBlk = (gx, gy, gz, type, state = {}) => {
        const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
        const st = JSON.parse(JSON.stringify(state || {}));
        addBlock(wx, wy, wz, type, dim, st);
        syncUpdates.push({ x: wx, y: wy, z: wz, type, dim, state: st });
    };

    // 1. Clear Dark Jungle trees, flowers & charms inside the room (gy = 5..24)
    for (let gx = minGx + 1; gx <= maxGx - 1; gx++) {
        for (let gz = maxGz - 1; gz >= minGz + 1; gz--) {
            for (let gy = 5; gy <= 24; gy++) {
                const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
                const k = getKey(wx, wy, wz, dim);
                if (worldBlocks.has(k)) {
                    worldBlocks.delete(k);
                    syncUpdates.push({ x: wx, y: wy, z: wz, type: 'air', dim, state: {} });
                }
            }
        }
    }

    // 2. Transform structural floor -> sand/sandstone & perimeter walls -> sandstone/cobblestone/awning frieze (NO ROOF)
    for (let gx = minGx; gx <= maxGx; gx++) {
        for (let gz = maxGz; gz >= minGz; gz--) {
            const isWall = (gx === minGx || gx === maxGx || gz === maxGz || gz === minGz);
            const inSouthDoor = (gz === maxGz && gx >= 513 && gx <= 521);

            if (isWall) {
                setBlk(gx, 4, gz, 'sandstone');
                for (let wy = 5; wy <= 16; wy++) {
                    if (inSouthDoor && wy <= 13) continue;
                    if (wy === 16) {
                        if ((gx + gz) % 2 === 0) setBlk(gx, wy, gz, 'sandstone');
                    } else if (wy === 13) {
                        setBlk(gx, wy, gz, 'market_awning');
                    } else {
                        const isPilaster = ((gx - minGx) % 8 === 0 && (gz === maxGz || gz === minGz)) ||
                                           ((gz - minGz) % 8 === 0 && (gx === minGx || gx === maxGx));
                        setBlk(gx, wy, gz, isPilaster ? 'cobblestone' : 'sandstone');
                    }
                }
            } else {
                const dist = Math.hypot(gx - centerGx, gz - centerGz);
                const isTrim = (gx === minGx + 1 || gx === maxGx - 1 || gz === maxGz - 1 || gz === minGz + 1);
                const inStallBase = (gx >= 513 && gx <= 521 && gz <= -383 && gz >= -388);
                const isRing = Math.abs(dist - 9.5) < 0.85;
                setBlk(gx, 4, gz, (isTrim || inStallBase || isRing) ? 'sandstone' : 'sand');
            }
        }
    }

    // 3. Place Desert Market Stall & Prop Blocks authoritatively in worldBlocks
    for (const p of getCh5MercatorMarketProps()) {
        setBlk(p.gx, p.gy, p.gz, p.type, p.state || {});
    }

    // 4. Spawn Boss Mercator standing inside his Desert Market stall
    for (let i = mobs.length - 1; i >= 0; i--) {
        if (mobs[i].dim === dim && mobs[i].isCh5BossMercator) mobs.splice(i, 1);
    }
    const bossM = spawnMob('mercator', 517 * BLOCK_SIZE, 5 * BLOCK_SIZE, -385 * BLOCK_SIZE, dim);
    bossM.isCh5BossMercator = true;
    bossM.health = 350;
    bossM.trades = [];
    bossM.lookAt = { x: 517 * BLOCK_SIZE, y: 5 * BLOCK_SIZE, z: -355 * BLOCK_SIZE };
    ch5MercatorRoomState.mercatorId = bossM.id;

    // Players in ch5_garden animate the smooth ripple + bouncy prop poof locally with full control;
    // players currently in other dimensions receive world_sync so their ch5_garden stays authoritative.
    broadcastToDimension('ch5_garden', {
        type: 'ch5_mercator_room_transform',
        mercatorId: bossM.id
    });
    wss.clients.forEach(client => {
        if (client.readyState === WebSocket.OPEN) {
            let clientDim = null;
            players.forEach(pl => {
                if (getClientById(pl.id) === client) clientDim = pl.dim;
            });
            if (clientDim && clientDim !== 'ch5_garden' && syncUpdates.length > 0) {
                client.send(JSON.stringify({ type: 'world_sync', modifications: syncUpdates }));
            }
        }
    });
}

function resetCh5MercatorRoomServer() {
    if (ch5MercatorRoomState.phase === 'initial') return;

    // 1. Clear all ambush projectiles
    for (let i = projectiles.length - 1; i >= 0; i--) {
        if (projectiles[i].isMercatorAmbush) projectiles.splice(i, 1);
    }

    // 2. Remove Boss Mercator mob
    for (let i = mobs.length - 1; i >= 0; i--) {
        if (mobs[i].dim === 'ch5_garden' && mobs[i].isCh5BossMercator) {
            const deadM = mobs[i];
            deadM.isDead = true;
            broadcast({ type: 'entity_update', mob: deadM });
            mobs.splice(i, 1);
        }
    }

    // 3. Rebuild exact initial Dark Jungle room & sync diff
    const resetUpdates = buildCh5MercatorJungleRoomServer(true);

    ch5MercatorRoomState.phase = 'initial';
    ch5MercatorRoomState.phaseTimer = 0;
    ch5MercatorRoomState.volleysFired = 0;
    ch5MercatorRoomState.bonusIndices = [];
    ch5MercatorRoomState.mercatorId = null;
    ch5MercatorRoomState.targetPlayerId = null;
    ch5MercatorRoomState.trackedPlayers.clear();

    broadcast({
        type: 'ch5_mercator_room_reset',
        modifications: resetUpdates
    });
}

function handleCh5BossMercatorInteractServer(targetMob, p, ws) {
    if (!p || p.dim !== 'ch5_garden') return;

    if (ch5MercatorRoomState.phase === 'market_idle') {
        ch5MercatorRoomState.phase = 'dialogue';
        ch5MercatorRoomState.phaseTimer = 0;
        ch5MercatorRoomState.targetPlayerId = p.id;
        broadcastToDimension('ch5_garden', {
            type: 'ch5_mercator_dialogue_start',
            mercatorId: targetMob.id,
            playerName: (p.username || 'Player').trim() || 'Player'
        });
    } else if (ch5MercatorRoomState.phase === 'ready_for_battle') {
        if (!targetMob.battle || !targetMob.battle.active) {
            ch5MercatorRoomState.phase = 'battle';
            startDeltaruneBattle(targetMob, p);
        }
    }
}

function startCh5MercatorAmbushServer(triggerPlayer) {
    if (ch5MercatorRoomState.phase !== 'dialogue' && ch5MercatorRoomState.phase !== 'market_idle') return;
    if (triggerPlayer) ch5MercatorRoomState.targetPlayerId = triggerPlayer.id;

    // Pick 2 distinct random dispensers that will each retain 1 leftover flint_and_steel (total = 2 leftover)
    const pool = CH5_MERCATOR_AMBUSH_DISPENSERS.map((_, i) => i);
    for (let i = pool.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        const tmp = pool[i]; pool[i] = pool[j]; pool[j] = tmp;
    }
    ch5MercatorRoomState.bonusIndices = [pool[0], pool[1]];
    ch5MercatorRoomState.phase = 'ambush_skyfall';
    ch5MercatorRoomState.phaseTimer = 0;
    ch5MercatorRoomState.volleysFired = 0;

    broadcastToDimension('ch5_garden', {
        type: 'ch5_mercator_ambush_start',
        bonusIndices: ch5MercatorRoomState.bonusIndices,
        towerHeight: CH5_MERCATOR_TOWER_HEIGHT
    });
}

function setCh5MercatorDoorSealServer(sealed) {
    const dim = 'ch5_garden';
    const updates = [];
    for (let gx = 513; gx <= 521; gx++) {
        for (let gy = 5; gy <= 9; gy++) {
            const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = -352 * BLOCK_SIZE;
            if (sealed) {
                addBlock(wx, wy, wz, 'fence', dim, {});
                updates.push({ x: wx, y: wy, z: wz, type: 'fence', dim, state: {} });
            } else {
                const k = getKey(wx, wy, wz, dim);
                if (worldBlocks.has(k)) {
                    worldBlocks.delete(k);
                    updates.push({ x: wx, y: wy, z: wz, type: 'air', dim, state: {} });
                }
            }
        }
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function updateCh5MercatorEncounterServer(delta) {
    const dim = 'ch5_garden';
    const st = ch5MercatorRoomState;

    // 1. Check room entry & detect legacy player deaths inside the Mercator segment
    if (st.phase === 'initial') {
        if (!ch5GardenCutsceneState.colosseumWeaverSpawned) return;
        for (const pl of players.values()) {
            if (pl.health > 0 && isPlayerInsideCh5MercatorRoom(pl, -1)) {
                transformCh5MercatorRoomToMarketServer();
                break;
            }
        }
        return;
    }

    // While pre-survival phases are active, watch tracked players inside the room for legacy respawn-jumps
    const inPreSurvival = (st.phase === 'market_idle' || st.phase === 'dialogue' || st.phase === 'ambush_skyfall' || st.phase === 'ambush_grace' || st.phase === 'ambush_firing');
    if (inPreSurvival) {
        for (const pl of players.values()) {
            const prev = st.trackedPlayers.get(pl.id);
            if (isPlayerInsideCh5MercatorRoom(pl, 0) && pl.health > 0) {
                st.trackedPlayers.set(pl.id, { x: pl.x, y: pl.y, z: pl.z });
            } else if (prev) {
                const jumpDist = Math.hypot(pl.x - prev.x, pl.z - prev.z);
                st.trackedPlayers.delete(pl.id);
                // If a player died to a non-projectile hazard/mob and snapped >250 units away in 1 tick, reset the room!
                if (pl.health <= 0 || jumpDist > 250 || pl.dim !== 'ch5_garden') {
                    if (pl.dim === 'ch5_garden' && Math.hypot(pl.x, pl.z) < 25) {
                        const rp = getCh5MercatorDeathRespawnPos(pl);
                        pl.x = rp.x; pl.y = rp.y; pl.z = rp.z;
                        const cl = getClientById(pl.id);
                        if (cl) cl.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                    }
                    resetCh5MercatorRoomServer();
                    return;
                }
            }
        }

        // Disconnect safety: if everyone left ch5_garden mid-dialogue/ambush, reset cleanly
        if (st.phase !== 'market_idle') {
            let anyInGarden = false;
            players.forEach(pl => { if (pl.dim === 'ch5_garden') anyInGarden = true; });
            if (!anyInGarden) {
                resetCh5MercatorRoomServer();
                return;
            }
        }
    }

    // 2. Advance Ambush & Leap Phases
    if (st.phase === 'ambush_skyfall') {
        st.phaseTimer += delta;
        if (st.phaseTimer >= 1.85) {
            // Land the 8 Dispensers authoritatively in worldBlocks & drop temporary arena doorway bars
            const dispUpdates = [];
            CH5_MERCATOR_AMBUSH_DISPENSERS.forEach((spec, idx) => {
                const wx = spec.gx * BLOCK_SIZE, wy = spec.gy * BLOCK_SIZE, wz = spec.gz * BLOCK_SIZE;
                const initCount = CH5_MERCATOR_TOWER_HEIGHT + (st.bonusIndices.includes(idx) ? 1 : 0);
                const state = {
                    facing: spec.facing,
                    slots: [null, null, null, null, { item: 'flint_and_steel', count: initCount }, null, null, null, null]
                };
                addBlock(wx, wy, wz, 'dispenser', dim, state);
                dispUpdates.push({ x: wx, y: wy, z: wz, type: 'dispenser', dim, state });
            });
            if (dispUpdates.length > 0) broadcast({ type: 'world_sync', modifications: dispUpdates });
            setCh5MercatorDoorSealServer(true);

            // Player regains control now; wait exact 0.5s before firing!
            st.phase = 'ambush_grace';
            st.phaseTimer = 0;
        }
    } else if (st.phase === 'ambush_grace') {
        st.phaseTimer += delta;
        if (st.phaseTimer >= 0.50) {
            st.phase = 'ambush_firing';
            st.phaseTimer = 0;
            st.volleysFired = 0;
        }
    } else if (st.phase === 'ambush_firing') {
        st.phaseTimer += delta;
        const volleyInterval = 0.48;

        while (st.volleysFired < CH5_MERCATOR_TOWER_HEIGHT && st.phaseTimer >= st.volleysFired * volleyInterval) {
            const v = st.volleysFired;
            st.volleysFired++;

            broadcastToDimension('ch5_garden', {
                type: 'ch5_mercator_tower_step',
                step: v
            });

            // Choose target player inside the room
            let targetP = st.targetPlayerId ? players.get(st.targetPlayerId) : null;
            if (!targetP || targetP.dim !== dim || targetP.health <= 0 || !isPlayerInsideCh5MercatorRoom(targetP, 2)) {
                targetP = null;
                for (const pl of players.values()) {
                    if (pl.health > 0 && isPlayerInsideCh5MercatorRoom(pl, 2)) { targetP = pl; break; }
                }
            }

            CH5_MERCATOR_AMBUSH_DISPENSERS.forEach((spec, idx) => {
                const wx = spec.gx * BLOCK_SIZE, wy = spec.gy * BLOCK_SIZE, wz = spec.gz * BLOCK_SIZE;
                const dispBlk = worldBlocks.get(getKey(wx, wy, wz, dim));
                const rem = (CH5_MERCATOR_TOWER_HEIGHT - st.volleysFired) + (st.bonusIndices.includes(idx) ? 1 : 0);
                if (dispBlk && dispBlk.state && Array.isArray(dispBlk.state.slots)) {
                    dispBlk.state.slots[4] = rem > 0 ? { item: 'flint_and_steel', count: rem } : null;
                }

                // Fireball muzzle & direction
                const mx = wx + spec.dirX * 3.2;
                const my = wy + 1.5;
                const mz = wz + spec.dirZ * 3.2;
                let dx = spec.dirX, dy = 0, dz = spec.dirZ;

                if (targetP && ((idx + v) % 2 === 0)) {
                    const toX = (targetP.x + (Math.random() - 0.5) * 7) - mx;
                    const toY = (targetP.y - 4.5) - my;
                    const toZ = (targetP.z + (Math.random() - 0.5) * 7) - mz;
                    const hDist = Math.max(0.01, Math.hypot(toX, toZ));
                    const dot = (toX / hDist) * spec.dirX + (toZ / hDist) * spec.dirZ;
                    if (dot > 0.38) {
                        dx = toX / hDist;
                        dz = toZ / hDist;
                        dy = Math.max(-0.35, Math.min(0.35, toY / hDist));
                    } else {
                        dx = spec.dirX + (spec.dirZ !== 0 ? (Math.random() - 0.5) * 0.34 : 0);
                        dz = spec.dirZ + (spec.dirX !== 0 ? (Math.random() - 0.5) * 0.34 : 0);
                    }
                } else {
                    dx = spec.dirX + (spec.dirZ !== 0 ? (Math.random() - 0.5) * 0.30 : 0);
                    dz = spec.dirZ + (spec.dirX !== 0 ? (Math.random() - 0.5) * 0.30 : 0);
                    dy = (Math.random() - 0.5) * 0.06;
                }

                const len = Math.max(0.01, Math.hypot(dx, dy, dz));
                const speed = 64;
                projectiles.push({
                    id: 'mfb_' + Math.random().toString(36).substr(2, 9),
                    type: 'fireball',
                    isMercatorAmbush: true,
                    damage: 4,
                    x: mx, y: my, z: mz,
                    vx: (dx / len) * speed,
                    vy: (dy / len) * speed,
                    vz: (dz / len) * speed,
                    dim,
                    ownerId: 'mercator_ambush',
                    ownerType: 'dispenser',
                    life: 4.2
                });
            });
        }

        // Wait 1.15s after the 10th volley so all fireballs cross the room; if player survived, Mercator LEAPS!
        const endWaitTime = (CH5_MERCATOR_TOWER_HEIGHT - 1) * volleyInterval + 1.15;
        if (st.volleysFired >= CH5_MERCATOR_TOWER_HEIGHT && st.phaseTimer >= endWaitTime) {
            for (let i = projectiles.length - 1; i >= 0; i--) {
                if (projectiles[i].isMercatorAmbush) projectiles.splice(i, 1);
            }

            // Sync final dispenser states (with the 2 random leftover flint_and_steels!) & open doorway bars
            const finalDispUpdates = [];
            CH5_MERCATOR_AMBUSH_DISPENSERS.forEach((spec, idx) => {
                const wx = spec.gx * BLOCK_SIZE, wy = spec.gy * BLOCK_SIZE, wz = spec.gz * BLOCK_SIZE;
                const hasLeftover = st.bonusIndices.includes(idx);
                const state = {
                    facing: spec.facing,
                    slots: [null, null, null, null, hasLeftover ? { item: 'flint_and_steel', count: 1 } : null, null, null, null, null]
                };
                addBlock(wx, wy, wz, 'dispenser', dim, state);
                finalDispUpdates.push({ x: wx, y: wy, z: wz, type: 'dispenser', dim, state });
            });
            if (finalDispUpdates.length > 0) broadcast({ type: 'world_sync', modifications: finalDispUpdates });
            setCh5MercatorDoorSealServer(false);

            st.phase = 'mercator_leap';
            st.phaseTimer = 0;
            st.trackedPlayers.clear();

            broadcastToDimension('ch5_garden', {
                type: 'ch5_mercator_survive_leap',
                mercatorId: st.mercatorId
            });
        }
    } else if (st.phase === 'mercator_leap') {
        st.phaseTimer += delta;
        const dur = 0.95;
        const p = Math.min(1, st.phaseTimer / dur);
        const bossM = mobs.find(m => m.id === st.mercatorId && !m.isDead);
        if (bossM) {
            const startZ = -385 * BLOCK_SIZE, endZ = -372 * BLOCK_SIZE;
            bossM.x = 517 * BLOCK_SIZE;
            bossM.z = startZ + (endZ - startZ) * p;
            bossM.y = 5 * BLOCK_SIZE + Math.sin(p * Math.PI) * 28;
        }
        if (p >= 1) {
            if (bossM) {
                bossM.x = 517 * BLOCK_SIZE;
                bossM.y = 5 * BLOCK_SIZE;
                bossM.z = -372 * BLOCK_SIZE;
            }
            st.phase = 'ready_for_battle';
            st.phaseTimer = 0;
        }
    }
}

const CH5_HAMMER_PEDESTALS = [
    { gx: 420, gy: 7, gz: -154, required: 'packed_ice' },
    { gx: 420, gy: 7, gz: -151, required: 'redstone_block' },
    { gx: 420, gy: 7, gz: -148, required: 'emerald' }
];

// Blueprint for the Flowery Secret Redstone Stash Cutscene (Portal Frame + Netherrack + Desert Market Blocks + Piston + Redstone Block)
const CH5_STASH_PORTAL_BLUEPRINT = [
    // 4x5 Obsidian Nether Portal Frame at gx = 432, gy = 7..11, gz = -152..-149
    { gx: 432, gy: 7, gz: -152, type: 'obsidian', state: {} },
    { gx: 432, gy: 7, gz: -151, type: 'obsidian', state: {} },
    { gx: 432, gy: 7, gz: -150, type: 'obsidian', state: {} },
    { gx: 432, gy: 7, gz: -149, type: 'obsidian', state: {} },
    { gx: 432, gy: 8, gz: -152, type: 'obsidian', state: {} },
    { gx: 432, gy: 9, gz: -152, type: 'obsidian', state: {} },
    { gx: 432, gy: 10, gz: -152, type: 'obsidian', state: {} },
    { gx: 432, gy: 8, gz: -149, type: 'obsidian', state: {} },
    { gx: 432, gy: 9, gz: -149, type: 'obsidian', state: {} },
    { gx: 432, gy: 10, gz: -149, type: 'obsidian', state: {} },
    { gx: 432, gy: 11, gz: -152, type: 'obsidian', state: {} },
    { gx: 432, gy: 11, gz: -151, type: 'obsidian', state: {} },
    { gx: 432, gy: 11, gz: -150, type: 'obsidian', state: {} },
    { gx: 432, gy: 11, gz: -149, type: 'obsidian', state: {} },
    // Scattered Netherrack & Desert Market debris around portal and breach
    { gx: 431, gy: 7, gz: -152, type: 'netherrack', state: {} },
    { gx: 431, gy: 7, gz: -149, type: 'netherrack', state: {} },
    { gx: 432, gy: 7, gz: -148, type: 'netherrack', state: {} },
    { gx: 431, gy: 7, gz: -147, type: 'netherrack', state: {} },
    { gx: 430, gy: 7, gz: -140, type: 'netherrack', state: {} },
    { gx: 431, gy: 7, gz: -139, type: 'netherrack', state: {} },
    { gx: 432, gy: 7, gz: -141, type: 'sandstone', state: {} },
    { gx: 431, gy: 7, gz: -142, type: 'market_awning', state: {} },
    { gx: 430, gy: 7, gz: -152, type: 'market_awning', state: {} },
    { gx: 430, gy: 7, gz: -148, type: 'market_sign', state: {} }
];

const CH5_STASH_PISTON_BLUEPRINT = [
    { gx: 429, gy: 7, gz: -150, type: 'sandstone', state: {} },
    { gx: 429, gy: 7, gz: -151, type: 'cobblestone', state: {} },
    { gx: 429, gy: 7, gz: -149, type: 'cobblestone', state: {} },
    { gx: 429, gy: 8, gz: -151, type: 'market_carpet_1', state: {} },
    { gx: 429, gy: 8, gz: -149, type: 'market_carpet_2', state: {} },
    { gx: 429, gy: 8, gz: -150, type: 'piston', state: { facing: 'east', powered: false } }
];

function startCh5StashCutsceneServer(triggerPlayer) {
    const dim = 'ch5_garden';
    ch5GardenCutsceneState.hammerSwinging = true;
    const hKey = getKey(423 * BLOCK_SIZE, 7 * BLOCK_SIZE, -151 * BLOCK_SIZE, dim);
    const hBlk = worldBlocks.get(hKey);
    if (hBlk) {
        hBlk.state = { ...(hBlk.state || {}), swinging: true };
        broadcast({ type: 'block_state_update', x: 423 * BLOCK_SIZE, y: 7 * BLOCK_SIZE, z: -151 * BLOCK_SIZE, dim, state: hBlk.state });
    }

    if (ch5GardenCutsceneState.stashCutsceneStarted) {
        broadcastToDimension(dim, { type: 'ch5_vault_sync', hammerSwinging: true, stashCutsceneStarted: true });
        return;
    }
    ch5GardenCutsceneState.stashCutsceneStarted = true;

    // 1. Pre-seal the lava layer (gz = -136) around the upcoming South wall explosion hole so ZERO lava is ever exposed!
    const sealUpdates = [];
    for (let gx = 428; gx <= 433; gx++) {
        for (let gy = 6; gy <= 12; gy++) {
            const onBorder = (gx === 428 || gx === 433 || gy === 6 || gy === 12);
            if (!onBorder) continue;
            const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = -136 * BLOCK_SIZE;
            addBlock(wx, wy, wz, 'bedrock', dim, {});
            sealUpdates.push({ x: wx, y: wy, z: wz, type: 'bedrock', dim, state: {} });
        }
    }
    if (sealUpdates.length > 0) broadcast({ type: 'world_sync', modifications: sealUpdates });

    broadcastToDimension(dim, {
        type: 'ch5_stash_cutscene_start',
        triggerPlayerName: (triggerPlayer && triggerPlayer.username) ? triggerPlayer.username : 'Player'
    });
}

function commitCh5StashWallBreachServer() {
    const dim = 'ch5_garden';
    const updates = [];
    // Ensure lava rim is sealed before carving the breach hole
    for (let gx = 428; gx <= 433; gx++) {
        for (let gy = 6; gy <= 12; gy++) {
            if (gx === 428 || gx === 433 || gy === 6 || gy === 12) {
                const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = -136 * BLOCK_SIZE;
                addBlock(wx, wy, wz, 'bedrock', dim, {});
                updates.push({ x: wx, y: wy, z: wz, type: 'bedrock', dim, state: {} });
            }
        }
    }
    // Explode clean hole through South wall (gx = 429..432, gy = 7..11, gz = -137..-135)
    for (let gx = 429; gx <= 432; gx++) {
        for (let gy = 7; gy <= 11; gy++) {
            for (let gz = -137; gz <= -135; gz++) {
                const wx = gx * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
                worldBlocks.delete(getKey(wx, wy, wz, dim));
                updates.push({ x: wx, y: wy, z: wz, type: 'air', dim });
            }
        }
    }
    // Blow away the bedrock covering the 3 marble pedestals
    for (const ped of CH5_HAMMER_PEDESTALS) {
        for (let dx = -1; dx <= 1; dx++) {
            for (let dz = -1; dz <= 1; dz++) {
                for (let gy = 7; gy <= 8; gy++) {
                    if (dx === 0 && dz === 0 && gy === 7) continue;
                    const wx = (ped.gx + dx) * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = (ped.gz + dz) * BLOCK_SIZE;
                    const k = getKey(wx, wy, wz, dim);
                    const blk = worldBlocks.get(k);
                    if (blk && blk.type === 'bedrock') {
                        worldBlocks.delete(k);
                        updates.push({ x: wx, y: wy, z: wz, type: 'air', dim });
                    }
                }
            }
        }
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function ensureCh5ColosseumFlowerySpawnedServer() {
    if (!ch5GardenCutsceneState.hammerBrokenOff || ch5GardenCutsceneState.colosseumFloweryVanished) return;
    const exists = mobs.some(m => m.type === 'flowery' && m.dim === 'ch5_garden' && m.isColosseumFlowery && !m.isDead);
    if (exists) return;
    const colF = spawnMob('flowery', 517 * BLOCK_SIZE, 4.5 * BLOCK_SIZE, -287 * BLOCK_SIZE, 'ch5_garden');
    colF.floweryEncounter = false;
    colF.isColosseumFlowery = true;
    colF.colosseumEncounter = true;
    colF.health = 1200;
}

function commitCh5EmeraldShatterServer() {
    if (ch5GardenCutsceneState.emeraldShattered) return;
    ch5GardenCutsceneState.emeraldShattered = true;
    ch5GardenCutsceneState.hammerBrokenOff = true;
    ch5GardenCutsceneState.hammerSwinging = false;
    ensureCh5ColosseumFlowerySpawnedServer();

    const dim = 'ch5_garden';
    const ex = 420 * BLOCK_SIZE, ey = 8 * BLOCK_SIZE, ez = -148 * BLOCK_SIZE;
    const ek = getKey(ex, ey, ez, dim);
    const eBlk = worldBlocks.get(ek);
    if (eBlk && eBlk.type === 'emerald') {
        worldBlocks.delete(ek);
        broadcast({ type: 'block_update', x: ex, y: ey, z: ez, blockType: 'air', dim });
    }

    const hKey = getKey(423 * BLOCK_SIZE, 7 * BLOCK_SIZE, -151 * BLOCK_SIZE, dim);
    const hBlk = worldBlocks.get(hKey);
    if (hBlk) {
        hBlk.state = { ...(hBlk.state || {}), swinging: false, brokenOff: true };
        broadcast({ type: 'block_state_update', x: 423 * BLOCK_SIZE, y: 7 * BLOCK_SIZE, z: -151 * BLOCK_SIZE, dim, state: hBlk.state });
    }

    // Spawn the Emerald Token fragment as a dropped item right where the emerald block shattered
    spawnDroppedItemServer('emerald_token', 1, ex, ey + 1.5, ez, dim, 10, 14, 0, 0.3);
    broadcastToDimension(dim, {
        type: 'ch5_vault_sync',
        hammerSwinging: false,
        stashCutsceneStarted: !!ch5GardenCutsceneState.stashCutsceneStarted,
        hammerOverloadStarted: true,
        hammerBrokenOff: true
    });
}

function checkCh5HammerPedestalsServer(triggerPlayer) {
    if (ch5GardenCutsceneState.hammerOverloadStarted) return;
    const dim = 'ch5_garden';
    for (const ped of CH5_HAMMER_PEDESTALS) {
        const base = worldBlocks.get(getKey(ped.gx * BLOCK_SIZE, ped.gy * BLOCK_SIZE, ped.gz * BLOCK_SIZE, dim));
        const placed = worldBlocks.get(getKey(ped.gx * BLOCK_SIZE, (ped.gy + 1) * BLOCK_SIZE, ped.gz * BLOCK_SIZE, dim));
        if (!base || base.type !== 'garden_marble') return;
        if (!placed || placed.type !== ped.required) return;
    }

    ch5GardenCutsceneState.hammerOverloadStarted = true;
    ch5GardenCutsceneState.hammerSwinging = true;
    broadcastToDimension(dim, {
        type: 'ch5_hammer_overload_start',
        triggerPlayerName: (triggerPlayer && triggerPlayer.username) ? triggerPlayer.username : 'Player'
    });

    // Server-side safety fallback in case triggering client disconnects before sending 'shatter'
    setTimeout(() => {
        if (!ch5GardenCutsceneState.emeraldShattered) commitCh5EmeraldShatterServer();
    }, 11500);
}

function commitCh5StashDebrisServer() {
    const dim = 'ch5_garden';
    const updates = [];
    const allBlocks = [
        ...CH5_STASH_PORTAL_BLUEPRINT,
        ...CH5_STASH_PISTON_BLUEPRINT,
        { gx: 429, gy: 9, gz: -150, type: 'redstone_block', state: {} }
    ];
    for (const b of allBlocks) {
        const wx = b.gx * BLOCK_SIZE, wy = b.gy * BLOCK_SIZE, wz = b.gz * BLOCK_SIZE;
        const st = JSON.parse(JSON.stringify(b.state || {}));
        addBlock(wx, wy, wz, b.type, dim, st);
        updates.push({ x: wx, y: wy, z: wz, type: b.type, dim, state: st });
    }
    // Make sure any temporary nether_portal panes are broken once cutscene completes
    for (let gy = 8; gy <= 10; gy++) {
        for (let gz = -151; gz <= -150; gz++) {
            const wx = 432 * BLOCK_SIZE, wy = gy * BLOCK_SIZE, wz = gz * BLOCK_SIZE;
            const k = getKey(wx, wy, wz, dim);
            if (worldBlocks.has(k)) {
                worldBlocks.delete(k);
                updates.push({ x: wx, y: wy, z: wz, type: 'air', dim });
            }
        }
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
    refreshRedstoneNetworkServer(dim);
}

const CH5_MYSTERIOUS_STATUE_POSITIONS = [
    { gx: 480, gy: 4, gz: -62, facing: 'north' },
    { gx: 480, gy: 5, gz: -149, facing: 'south' }
];

const CH5_JUNGLE_PARKOUR_PADS = [
    { gx: 480, gy: 3, gz: -67 },
    { gx: 482, gy: 4, gz: -72 },
    { gx: 480, gy: 5, gz: -77 },
    { gx: 477, gy: 5, gz: -82 },
    { gx: 479, gy: 6, gz: -87 },
    { gx: 482, gy: 6, gz: -92 },
    { gx: 480, gy: 7, gz: -97 },
    { gx: 477, gy: 6, gz: -102 },
    { gx: 480, gy: 6, gz: -107 },
    { gx: 483, gy: 5, gz: -112 },
    { gx: 481, gy: 4, gz: -117 },
    { gx: 479, gy: 3, gz: -122 },
    { gx: 480, gy: 2, gz: -127 }
];

function getCh5ParkourBlockCoords() {
    const coords = [];
    for (const pad of CH5_JUNGLE_PARKOUR_PADS) {
        for (let dx = 0; dx <= 1; dx++) {
            for (let dz = 0; dz <= 1; dz++) {
                coords.push({ x: (pad.gx + dx) * BLOCK_SIZE, y: pad.gy * BLOCK_SIZE, z: (pad.gz + dz) * BLOCK_SIZE });
            }
        }
    }
    return coords;
}

function toggleCh5JungleParkourServer() {
    const firstPt = CH5_JUNGLE_PARKOUR_PADS[0];
    const currentlyPresent = worldBlocks.has(getKey(firstPt.gx * BLOCK_SIZE, firstPt.gy * BLOCK_SIZE, firstPt.gz * BLOCK_SIZE, 'ch5_garden'));
    const nextActive = !currentlyPresent;
    ch5GardenCutsceneState.parkourActive = nextActive;

    const updates = [];
    for (const pt of getCh5ParkourBlockCoords()) {
        const k = getKey(pt.x, pt.y, pt.z, 'ch5_garden');
        if (nextActive) {
            addBlock(pt.x, pt.y, pt.z, 'unbreakable_stone', 'ch5_garden', {});
            updates.push({ x: pt.x, y: pt.y, z: pt.z, type: 'unbreakable_stone', dim: 'ch5_garden', state: {} });
        } else {
            if (worldBlocks.has(k)) worldBlocks.delete(k);
            updates.push({ x: pt.x, y: pt.y, z: pt.z, type: 'air', dim: 'ch5_garden' });
        }
    }

    for (const st of CH5_MYSTERIOUS_STATUE_POSITIONS) {
        const sx = st.gx * BLOCK_SIZE, sy = st.gy * BLOCK_SIZE, sz = st.gz * BLOCK_SIZE;
        const sk = getKey(sx, sy, sz, 'ch5_garden');
        const blk = worldBlocks.get(sk);
        const newState = { ...(blk?.state || {}), facing: st.facing, active: nextActive };
        addBlock(sx, sy, sz, 'mysterious_statue', 'ch5_garden', newState);
        broadcast({ type: 'block_state_update', x: sx, y: sy, z: sz, dim: 'ch5_garden', state: newState });
    }

    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
    return nextActive;
}

const CHEST_DESERT_TIER2_REQ = { wood: 10, stone: 10 };
const CHEST_DESERT_TIER3_REQ = { iron_ingot: 20, sandstone: 10, iron_pickaxe: 1 };
const CHEST_DESERT_TIER4_REQ = { iron_ingot: 15, pressure_plate: 5, lapis: 1 };
const CH5_GIANT_CHEST_SPECS = [
    { gx: 452, gz: 5, floating: false, facing: 'west' },
    { gx: 468, gz: -16, floating: false, facing: 'south' },
    { gx: 484, gz: 3, floating: false, facing: 'west' },
    { gx: 478, gz: 24, floating: false, facing: 'north' },
    { gx: 504, gz: -10, floating: false, facing: 'west' },
    { gx: 506, gz: 18, floating: false, facing: 'north' },
    { gx: 474, gy: 13, gz: -6, floating: true, facing: 'west' },
    { gx: 494, gy: 17, gz: -20, floating: true, facing: 'south' },
    { gx: 500, gy: 15, gz: 10, floating: true, facing: 'west' }
];

function getChestDesertHeight(gx, gz) {
    const dFromEntry = Math.hypot(gx - 440, gz);
    const blend = Math.min(1, Math.max(0, (dFromEntry - 5) / 11));
    const wave = Math.sin(gx * 0.08) * 1.7 + Math.cos(gz * 0.085) * 1.7 + Math.sin((gx - gz) * 0.05) * 1.1;
    const edgeX = Math.max(0, (gx - 514) * 0.45);
    const edgeZ = Math.max(0, (Math.abs(gz) - 36) * 0.45);
    return 2 + Math.round((wave + edgeX + edgeZ) * blend);
}

const chestDesertSkyBlocks = []; // { id, item, x, y, z, timer }
let chestDesertSpawnAccum = 0;
const MAX_CHEST_DESERT_VILLAGERS = 6;
let chestDesertVillagerSpawnAccum = 0;

function isPlayerInChestDesertServer(p) {
    return p && p.dim === 'ch5_garden' && p.x >= 438 * BLOCK_SIZE && p.x <= 525 * BLOCK_SIZE && Math.abs(p.z) <= 45 * BLOCK_SIZE;
}

function updateChestDesertServer(delta) {
    const desertPlayers = [];
    players.forEach(p => {
        if (!isPlayerInChestDesertServer(p) || p.health <= 0) return;
        desertPlayers.push(p);

        // Trigger Ralsei's bewildered reaction the first time the player steps into the Chest Desert
        if (!p.chestDesertIntroSeen && p.x >= 441 * BLOCK_SIZE) {
            p.chestDesertIntroSeen = true;
            const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === p.id && !m.isDead);
            if (pRalsei && Math.hypot(pRalsei.x - p.x, pRalsei.z - p.z) > 35) {
                pRalsei.dim = 'ch5_garden';
                pRalsei.x = p.x - 10; pRalsei.y = p.y; pRalsei.z = p.z - 6;
                broadcast({ type: 'entity_update', mob: pRalsei });
            }
            const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id && !m.isDead);
            if (pOwca && Math.hypot(pOwca.x - p.x, pOwca.z - p.z) > 35) {
                pOwca.dim = 'ch5_garden';
                pOwca.x = p.x - 10; pOwca.y = p.y; pOwca.z = p.z + 6;
                broadcast({ type: 'entity_update', mob: pOwca });
            }
            const client = getClientById(p.id);
            if (client) {
                const pName = (p.username || 'Player').trim() || 'Player';
                client.send(JSON.stringify({
                    type: 'deltarune_text',
                    text: [
                        "* W-wait a moment... why is it suddenly bright daylight?!",
                        `* What on earth IS this place, ${pName}?! Endless sand, gigantic chests, and... blocks materializing out of thin air?!`,
                        "* T-there's no way this is a normal Dark World anymore! A Dark Fountain shouldn't even BE able to make a sky like this...!",
                        "* Um... the signs on those huge chests mention depositing wood and stone to tier up... Should we try?"
                    ]
                }));
            }
        }
    });

    // Tick active spinning sky blocks -> poof and drop item on ground
    for (let i = chestDesertSkyBlocks.length - 1; i >= 0; i--) {
        const sb = chestDesertSkyBlocks[i];
        sb.timer -= delta;
        if (sb.timer <= 0) {
            chestDesertSkyBlocks.splice(i, 1);
            broadcastToDimension('ch5_garden', {
                type: 'chest_desert_sky_poof',
                id: sb.id,
                item: sb.item,
                x: sb.x, y: sb.y, z: sb.z
            });
            spawnDroppedItemServer(
                sb.item, 1,
                sb.x, sb.y, sb.z, 'ch5_garden',
                (Math.random() - 0.5) * 4, 4, (Math.random() - 0.5) * 4,
                0.2
            );
        }
    }

    if (desertPlayers.length === 0) return;

    chestDesertSpawnAccum += delta;
    if (chestDesertSpawnAccum >= 2.1 && chestDesertSkyBlocks.length < Math.min(12, desertPlayers.length * 5)) {
        chestDesertSpawnAccum = 0;
        const anchor = desertPlayers[Math.floor(Math.random() * desertPlayers.length)];
        const ang = Math.random() * Math.PI * 2;
        const dist = 12 + Math.random() * 34;
        const gx = Math.max(444, Math.min(518, Math.round((anchor.x + Math.cos(ang) * dist) / BLOCK_SIZE)));
        const gz = Math.max(-38, Math.min(38, Math.round((anchor.z + Math.sin(ang) * dist) / BLOCK_SIZE)));
        const wx = gx * BLOCK_SIZE;
        const wz = gz * BLOCK_SIZE;
        const wy = (getChestDesertHeight(gx, gz) + 4) * BLOCK_SIZE + Math.random() * 12;

        const tier = anchor.chestDesertTier || 1;
        const pool = tier >= 4
            ? ['wood', 'stone', 'iron_ingot', 'obsidian', 'sand', 'wooden_slab', 'redstone_wire', 'lapis', 'lapis', 'emerald', 'emerald_token']
            : (tier >= 3
                ? ['wood', 'stone', 'iron_ingot', 'obsidian', 'sand', 'wooden_slab', 'redstone_wire']
                : (tier >= 2 ? ['wood', 'stone', 'iron_ingot', 'obsidian'] : ['wood', 'stone']));
        const item = pool[Math.floor(Math.random() * pool.length)];
        const id = 'skyblk_' + Math.random().toString(36).substr(2, 9);
        const duration = 2.8;

        chestDesertSkyBlocks.push({ id, item, x: wx, y: wy, z: wz, timer: duration });
        broadcastToDimension('ch5_garden', {
            type: 'chest_desert_sky_spawn',
            id, item, x: wx, y: wy, z: wz, duration
        });
    }

    // Fixed-interval Chest Desert Villager spawning when at least one Ivory Door is placed in the Chest Desert
    chestDesertVillagerSpawnAccum += delta;
    if (chestDesertVillagerSpawnAccum >= 12.0) {
        chestDesertVillagerSpawnAccum = 0;
        const ivoryDoors = [];
        for (const [k, blk] of worldBlocks.entries()) {
            if (!k.endsWith(',ch5_garden') || blk.type !== 'ivory_door') continue;
            const parts = k.split(',');
            const bx = parseInt(parts[0]), by = parseInt(parts[1]), bz = parseInt(parts[2]);
            if (isInChestDesertCoords(bx, bz, 'ch5_garden')) {
                ivoryDoors.push({ x: bx, y: by, z: bz });
            }
        }
        if (ivoryDoors.length > 0) {
            const currentDesertVillagers = mobs.filter(m =>
                !m.isDead && m.type === 'villager' && m.dim === 'ch5_garden' && isInChestDesertCoords(m.x, m.z, 'ch5_garden')
            ).length;
            if (currentDesertVillagers < MAX_CHEST_DESERT_VILLAGERS) {
                const chosenDoor = ivoryDoors[Math.floor(Math.random() * ivoryDoors.length)];
                const ox = (Math.random() - 0.5) * 20;
                const oz = (Math.random() - 0.5) * 20;
                const sx = Math.max(442 * BLOCK_SIZE, Math.min(520 * BLOCK_SIZE, chosenDoor.x + ox));
                const sz = Math.max(-40 * BLOCK_SIZE, Math.min(40 * BLOCK_SIZE, chosenDoor.z + oz));
                const sy = (getChestDesertHeight(Math.round(sx / BLOCK_SIZE), Math.round(sz / BLOCK_SIZE)) + 2) * BLOCK_SIZE;
                spawnMob('villager', sx, sy, sz, 'ch5_garden');
            }
        }
    }
}

const CH5_MARKET_CANNON_BLUEPRINT = [
    { gx: 64, gy: 3, gz: -7, type: 'fence', state: {} },
    { gx: 63, gy: 3, gz: -6, type: 'cobblestone', state: {} },
    { gx: 65, gy: 3, gz: -6, type: 'cobblestone', state: {} },
    { gx: 64, gy: 3, gz: -6, type: 'sandstone', state: {} },
    { gx: 64, gy: 3, gz: -5, type: 'sandstone', state: {} },
    { gx: 63, gy: 3, gz: -4, type: 'cobblestone', state: {} },
    { gx: 65, gy: 3, gz: -4, type: 'cobblestone', state: {} },
    { gx: 64, gy: 3, gz: -4, type: 'cobblestone', state: {} },
    { gx: 63, gy: 3, gz: -5, type: 'market_sign', state: {} },
    { gx: 65, gy: 3, gz: -5, type: 'market_sign', state: {} },
    { gx: 63, gy: 4, gz: -6, type: 'market_carpet_1', state: {} },
    { gx: 65, gy: 4, gz: -6, type: 'market_carpet_1', state: {} },
    { gx: 63, gy: 4, gz: -4, type: 'market_carpet_2', state: {} },
    { gx: 65, gy: 4, gz: -4, type: 'market_carpet_2', state: {} },
    { gx: 64, gy: 4, gz: -6, type: 'market_awning', state: {} },
    { gx: 64, gy: 4, gz: -5, type: 'market_awning', state: {} },
    { gx: 64, gy: 5, gz: -6, type: 'stick_roof', state: {} },
    { gx: 64, gy: 4, gz: -4, type: 'sandstone', state: {} },
    { gx: 65, gy: 4, gz: -3, type: 'fence', state: {} },
    { gx: 65, gy: 5, gz: -3, type: 'fence', state: {} },
    { gx: 65, gy: 6, gz: -3, type: 'fence', state: {} },
    { gx: 65, gy: 7, gz: -3, type: 'fence', state: {} },
    { gx: 65, gy: 8, gz: -3, type: 'lantern', state: {} },
    {
        gx: 64, gy: 3, gz: -3, type: 'dispenser',
        state: {
            facing: 'south',
            slots: [null, null, null, null, { item: 'flint_and_steel', count: 10 }, null, null, null, null]
        }
    }
];

const WARDROBE_LANE_LINES = [
    ["* (It's a royal blue wardrobe. Inside hangs a huge suit of polished battle armor...)"],
    ["* (Inside the wardrobe are 500 POINTs.)", "* (...You have no idea what currency that is, so you leave them.)"],
    ["* (There's a torn half of an old family photograph facedown inside.)", "* (...You decide not to look at it.)"],
    ["* (It's stuffed with spare green wizard hats! Seems someone tumbled out of here recently.)"]
];

function broadcastToDimension(dim, payload) {
    players.forEach(pl => {
        if (pl.dim === dim) {
            const c = getClientById(pl.id);
            if (c) c.send(JSON.stringify(payload));
        }
    });
}

function triggerFloweryIntroServer(mob) {
    if (ch5GardenCutsceneState.introStarted) return;
    ch5GardenCutsceneState.introStarted = true;
    mob.floweryEncounter = false;
    broadcastToDimension('ch5_garden', {
        type: 'ch5_flowery_intro_start',
        floweryId: mob.id,
        x: mob.x, y: mob.y, z: mob.z
    });
}

function startCh5CannonCutsceneServer() {
    if (ch5GardenCutsceneState.cannonStarted) return;
    ch5GardenCutsceneState.cannonStarted = true;
    ch5GardenCutsceneState.introStarted = true;

    broadcastToDimension('ch5_garden', { type: 'ch5_cannon_cutscene_start' });

    // Commit permanent Desert Market Cannon blocks + Dispenser (with 10 leftover flint_and_steel) after barrage
    setTimeout(() => {
        const updates = [];
        for (const b of CH5_MARKET_CANNON_BLUEPRINT) {
            const wx = b.gx * BLOCK_SIZE, wy = b.gy * BLOCK_SIZE, wz = b.gz * BLOCK_SIZE;
            const clonedState = JSON.parse(JSON.stringify(b.state));
            addBlock(wx, wy, wz, b.type, 'ch5_garden', clonedState);
            updates.push({ x: wx, y: wy, z: wz, type: b.type, dim: 'ch5_garden', state: clonedState });
        }
        // Clear the 2 pavilion rim hedge blocks smashed by Flowery's knockback into the void
        for (const rimGz of [9, 10]) {
            const rx = 64 * BLOCK_SIZE, ry = 3 * BLOCK_SIZE, rz = rimGz * BLOCK_SIZE;
            const rk = getKey(rx, ry, rz, 'ch5_garden');
            if (worldBlocks.has(rk)) {
                worldBlocks.delete(rk);
                updates.push({ x: rx, y: ry, z: rz, type: 'air', dim: 'ch5_garden' });
            }
        }
        if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
        const dispBlock = worldBlocks.get(getKey(64 * BLOCK_SIZE, 3 * BLOCK_SIZE, -3 * BLOCK_SIZE, 'ch5_garden'));
        if (dispBlock) {
            broadcast({
                type: 'block_state_update',
                x: 64 * BLOCK_SIZE, y: 3 * BLOCK_SIZE, z: -3 * BLOCK_SIZE,
                dim: 'ch5_garden', state: dispBlock.state
            });
        }
    }, 5800);

    // Mark Pavilion Flowery defeated once he falls off the pavilion into the void (never touch Colosseum Flowery)
    setTimeout(() => {
        mobs.forEach(flowery => {
            if (flowery.type === 'flowery' && flowery.dim === 'ch5_garden' && !flowery.isDead && !flowery.isColosseumFlowery) {
                flowery.y = -250;
                flowery.isDead = true;
                broadcast({ type: 'entity_update', mob: flowery });
            }
        });
    }, 7500);
}

function triggerColosseumFloweryIntroServer(mob, triggerPlayer) {
    if (ch5GardenCutsceneState.colosseumIntroStarted) return;
    ch5GardenCutsceneState.colosseumIntroStarted = true;
    ch5GardenCutsceneState.colosseumTriggerPlayerId = triggerPlayer ? triggerPlayer.id : null;
    mob.colosseumEncounter = false;

    if (triggerPlayer) {
        const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === triggerPlayer.id && !m.isDead);
        if (pRalsei) {
            pRalsei.dim = 'ch5_garden';
            pRalsei.x = 515.2 * BLOCK_SIZE; pRalsei.y = 4.5 * BLOCK_SIZE; pRalsei.z = -279.2 * BLOCK_SIZE;
            broadcast({ type: 'entity_update', mob: pRalsei });
        }
        const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === triggerPlayer.id && !m.isDead);
        if (pOwca) {
            pOwca.dim = 'ch5_garden';
            pOwca.x = 518.8 * BLOCK_SIZE; pOwca.y = 4.5 * BLOCK_SIZE; pOwca.z = -279.2 * BLOCK_SIZE;
            broadcast({ type: 'entity_update', mob: pOwca });
        }
    }

    const pName = (triggerPlayer && triggerPlayer.username ? triggerPlayer.username.trim() : '') || 'Player';
    const leftViaPortal = !!(triggerPlayer && (triggerPlayer.leftCh5ViaDesertPortal || triggerPlayer.enteredEndFromCh5));
    broadcastToDimension('ch5_garden', {
        type: 'ch5_colosseum_flowery_start',
        floweryId: mob.id,
        playerName: pName,
        leftViaDesertPortal: leftViaPortal
    });
}

function openCh5GardenGateServer() {
    if (ch5GardenCutsceneState.gateOpened) return;
    ch5GardenCutsceneState.gateOpened = true;

    const updates = [];
    for (const [k, blockData] of Array.from(worldBlocks.entries())) {
        if (k.endsWith(',ch5_garden') && blockData.state && blockData.state.isGardenGate) {
            const parts = k.split(',');
            worldBlocks.delete(k);
            redstoneRegistry.delete(k);
            updates.push({
                x: parseInt(parts[0]),
                y: parseInt(parts[1]),
                z: parseInt(parts[2]),
                type: 'air',
                dim: 'ch5_garden'
            });
        }
    }
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
    broadcastToDimension('ch5_garden', { type: 'ch5_open_garden_gate' });
}

// --- EXTENSIBLE CHAPTER 5 BATTLE CONFIG REGISTRY ---
const RALSEI_FLORADINN_R_ACTIONS = [
    "* Ralsei waters daintily!",
    "* Ralsei pretends to be a bee!",
    "* Ralsei combs petals!"
];

const FLOWERY_PHASE1_FLAVOUR = [
    "* Flowery emits the fragrance of hope!",
    "* Flowery holds onto his dream.",
    "* Flowery blooms in bravery."
];

function getRandomFloweryFlavour() {
    return FLOWERY_PHASE1_FLAVOUR[Math.floor(Math.random() * FLOWERY_PHASE1_FLAVOUR.length)];
}

function countDownedBattleParty(player, ctx) {
    let downed = 0;
    if (player && player.health <= 0) downed++;
    if (ctx.pRalsei && ctx.pRalsei.health <= 0) downed++;
    if (ctx.pOwca && ctx.pOwca.health <= 0) downed++;
    return downed;
}

function evalFloweryPoseTiming(mob, ctx, introLine) {
    const offset = typeof ctx.timingOffset === 'number' ? Math.max(0, Math.min(50, ctx.timingOffset)) : 25;
    const ratio = 1 - (offset / 50);
    const rawGain = Math.max(5, Math.min(10, Math.round(5 + ratio * 5)));
    const prev = mob.battle.mercy || 0;

    // Preserve Deltarune's 10% Posey cap + 3% + 8% = 11% MERCY quirk
    if (prev === 3 && rawGain === 8) {
        mob.battle.mercy = 11;
    } else if (prev < 10) {
        mob.battle.mercy = Math.min(10, prev + rawGain);
    }
    const gained = mob.battle.mercy - prev;

    let ratingLine;
    if (offset <= 8) ratingLine = "* You engaged in a perfect pose! It was highly effective!";
    else if (offset <= 22) ratingLine = "* You engaged in a superior pose! It was very effective!";
    else ratingLine = "* The pose was mistaken! It wasn't very effective!";

    return {
        dialogue: [
            introLine,
            `${ratingLine} (+${gained}% MERCY -> ${mob.battle.mercy}%)`
        ]
    };
}

// Editable tech-item pitches for Owca's O-Action against Mercator
const OWCA_MERCATOR_TECH_PITCHES = [
    {
        item: 'RTX 5090',
        pitch: '* Owca enthusiastically pitches stocking the NVIDIA RTX 5090 at Mercator\'s stall!',
        reply: '* Mercator: "An RTX 5090?! I sell artisanal bottled scams, NOT glowing space heaters!! ...Wait, how much does it retail for?!"'
    },
    {
        item: 'Core Ultra 7 270K Plus',
        pitch: '* Owca tries to convince Mercator to become an authorized dealer for the Core Ultra 7 270K Plus!',
        replies: [
            '* Mercator: "A \'Core Ultra 7 270K Plus\'?! Stop making up ridiculous product names—that\'s MY job!!"',
            '* Mercator: "...Although it DOES sound pricey..."'
        ]
    },
    {
        item: 'Nokia E6',
        pitch: '* Owca passionately urges Mercator to start selling the Nokia E6!',
        replies: [
            '* Mercator: "I have NO idea what Nokia E6 is, and I am NOT putting it next to my scam flasks!!"',
            '* Mercator: "It sounds like something so ancient anyway!"'
        ]
    },
    {
        item: 'Fractal North',
        pitch: '* Owca waves a printed screenshot around and begs Mercator to stock Fractal North cases!',
        reply: '* Mercator: "Get Fractal North out of my desert market!! ...Still, that IS a catchy name..."'
    }
];

function executeMercatorFlaskPurchase(mob, player, opt) {
    const costItem = opt.costItem;
    const costCount = opt.costCount || 0;
    const currencyName = costItem === 'emerald' ? 'Emeralds' : 'Dark Dollars';

    if (player.mode === 'survival') {
        const have = player.inventory[costItem] || 0;
        if (have < costCount) {
            return {
                dialogue: [
                    `* You reached for the ${opt.productName}, but you don't have ${costCount} ${currencyName}!`,
                    `* Mercator: "HA! Window-shopping in the middle of a fight?! Come back with actual funds!!"`
                ]
            };
        }
        player.inventory[costItem] = have - costCount;
        player.inventory[opt.rewardItem] = (player.inventory[opt.rewardItem] || 0) + 1;
        const client = getClientById(player.id);
        if (client) client.send(JSON.stringify({ type: 'inventory_update', inventory: player.inventory }));
    }

    const prev = mob.battle.mercy || 0;
    mob.battle.mercy = Math.min(100, prev + 18);

    const lines = [];
    if (opt.haggleLine) lines.push(opt.haggleLine);
    lines.push(`* You bought the ${opt.productName} for ${costCount} ${currencyName}!`);
    lines.push(`${opt.mercatorShockLine} (+18% MERCY -> ${mob.battle.mercy}%)`);
    return { dialogue: lines };
}

function executeMercatorRAction(mob) {
    const mercy = mob.battle.mercy || 0;
    if (mob.battle.tired) {
        return {
            dialogue: [
                `* Ralsei gently tells Mercator he's welcome to sit down whenever he's ready.`,
                `* Mercator is already barely keeping his eyes open! (Use Pacify!)`
            ]
        };
    }

    // Scales from 2% at 0% MERCY up to 85% at 90% MERCY (5/6 items bought), capping at 95%
    const tiredChance = Math.min(0.95, 0.02 + Math.pow(Math.min(1, mercy / 90), 1.35) * 0.83);
    const rolledTired = Math.random() < tiredChance;

    let lines;
    if (mercy < 30) {
        const lowVariants = [
            [
                `* Ralsei compliments how neatly Mercator arranged the striped awnings on his stall!`,
                `* Mercator: "DON'T YOU DARE FLATTER MY AWNINGS WHILE I'M BUSY BEING FURIOUS!!"`
            ],
            [
                `* Ralsei politely remarks that the lanterns really give this desert stall a cozy glow.`,
                `* Mercator: "COZY?! THIS IS A BATTLEFIELD, NOT A BOUTIQUE!!"`
            ]
        ];
        lines = lowVariants[Math.floor(Math.random() * lowVariants.length)].slice();
    } else if (mercy < 70) {
        const midVariants = [
            [
                `* Ralsei warmly praises Mercator's craftsmanship and how hard he worked to set up shop all the way down here.`,
                `* Mercator: "Hmph... well, weaving that stick roof DID take all morning... W-wait, stop trying to butter me up!"`
            ],
            [
                `* Ralsei tells Mercator that even his questionable flasks have very eye-catching bottle designs.`,
                `* Mercator: "...Well, I DO hand-polish every stopper... *sigh*... HEY! I'm still mad at you!!"`
            ]
        ];
        lines = midVariants[Math.floor(Math.random() * midVariants.length)].slice();
    } else {
        const highVariants = [
            [
                `* Ralsei beams and tells Mercator that after making so many sales today, a hardworking shopkeeper truly deserves a nice rest.`,
                `* Mercator: "...*huff*... You know, shouting this loud DOES take a lot out of a guy... *yawn*... maybe just a quick break..."`
            ],
            [
                `* Ralsei gently compliments Mercator's unstoppable business spirit and offers to tidy up his counter while he rests.`,
                `* Mercator: "*yawn*... Honestly, my voice is completely shot anyway... why did I even yell that much...?"`
            ]
        ];
        lines = highVariants[Math.floor(Math.random() * highVariants.length)].slice();
    }

    if (rolledTired) {
        mob.battle.tired = true;
        lines.push(`* Ralsei's kind words finally got through to him... Mercator became TIRED!`);
    }
    return { dialogue: lines };
}

const SPAMTON_DEAL_LINES = [
    [
        "* You offered to help Spamton find a new flask supplier!",
        "* Spamton: \"NEW SUPPLIER?! NOBODY BREWS [[ Bottled Agony ]] LIKE THAT SCAMMER DID!!\""
    ],
    [
        "* You clicked [AGREE TO TERMS] without reading the fine print!",
        "* Spamton: \"EAHAEHAEHAEH!! PLEASURE DOING [[ Absolutely Nothing ]] WITH YOU!!\""
    ],
    [
        "* You tried to negotiate a [[Specil Deal]] with Spamton!",
        "* Spamton: \"SORRY KID, MY [[ Peace Treaty ]] EXPIRED IN 1997!!\""
    ]
];

const SPAMTON_O_ACTION_LINES = [
    [
        "* Owca tried installing a pop-up blocker right in front of Spamton!",
        "* Spamton: \"NICE TRY [[ Four-Legged Firewall ]]!! MY ADS BYPASS ALL [[ Modern Browsers ]]!!\""
    ],
    [
        "* Owca offered Spamton a vintage 56K Dial-Up Modem!",
        "* Spamton: \"56K?! NOW YOU'RE SPEAKING MY [[ Bandwidth ]]!! ...STILL GONNA [[ Disconnect ]] YOU THOUGH!!\""
    ],
    [
        "* Owca flagged Spamton's sales pitch as suspicious spam!",
        "* Spamton: \"ME?! [[ Junk Mail ]]?! I'LL PUT YOU IN THE [[ Recycle Bin ]]!!\""
    ]
];

const SPAMTON_R_ACTION_LINES = [
    [
        "* Ralsei politely suggests drinking herbal tea instead of Pain Flasks!",
        "* Spamton: \"TEA?! WHERE'S THE [[ Sharp Internal Damage ]] IN CHAMOMILE, [[ Fluffy Boy ]]?!\""
    ],
    [
        "* Ralsei offers to neatly organize Spamton's crumpled sales flyers!",
        "* Spamton: \"HANDS OFF MY [[ Portfolio ]]!! THOSE CREASES ARE [[ Load-Bearing ]]!!\""
    ],
    [
        "* Ralsei tries using his gentlest customer-service voice on Spamton!",
        "* Spamton: \"SAVE THE [[ Polite Hold Music ]]!! I WANT [[ Cold Hard Liquidation ]]!!\""
    ]
];

const CH5_BATTLE_CONFIGS = {
    spamton: {
        name: 'SPAMTON',
        maxHp: SPAMTON_MAX_HP,
        useMercy: true,
        actOptions: [
            {
                id: 'check',
                label: 'Check',
                availableWhen(mob) { return !mob.battle?.turkIntervened; },
                execute() {
                    return {
                        dialogue: [
                            "* SPAMTON - [[Number 1 Rated Salesman1997]] mourning his favorite flask supplier.",
                            "* Determined to make you a [[BIG SHOT]] the painful way."
                        ]
                    };
                }
            },
            {
                id: 'deal',
                label: 'Deal',
                availableWhen(mob) { return !mob.battle?.turkIntervened; },
                execute() {
                    const pick = SPAMTON_DEAL_LINES[Math.floor(Math.random() * SPAMTON_DEAL_LINES.length)];
                    return { dialogue: pick.slice() };
                }
            },
            {
                id: 'heal_deal',
                label: 'HealDeal',
                availableWhen(mob) { return !mob.battle?.turkIntervened; },
                execute(mob, player) {
                    const heal = 3 + Math.floor(Math.random() * 4);
                    player.health = Math.min(20, Math.max(1, player.health + heal));
                    const client = getClientById(player.id);
                    if (client) client.send(JSON.stringify({ type: 'damage', health: player.health }));
                    return {
                        dialogue: [
                            "* You bought Spamton's [[ Questionable Health Insurance ]]!",
                            `* Expired confetti burst out! You recovered ${heal} HP!`
                        ]
                    };
                }
            },
            {
                id: 'bargain_z',
                label: 'BargainZ',
                icons: ['owca', 'ralsei'],
                requiresParty: 'both',
                availableWhen(mob) { return !mob.battle?.turkIntervened; },
                execute() {
                    return {
                        dialogue: [
                            "* Everyone pitched a joint [[ Multi-Level Franchise ]] to Spamton!",
                            "* Spamton: \"EAHAEHAEHAEH!! A [[ Pyramid ]]?! I PREFER A [[ Tombstone ]]!!\""
                        ]
                    };
                }
            },
            {
                id: 'turks_idea',
                label: "Turk's Idea",
                icon: 'turk',
                availableWhen(mob) { return !!mob.battle?.turkIntervened; },
                execute(mob, player) {
                    startDeathByAiFromTurksIdeaServer(mob, player);
                    return { handled: true };
                }
            }
        ],
        magicOptions: [
            {
                id: 'pacify',
                label: 'Pacify',
                requiresParty: 'ralsei',
                glowBlueWhenTired: true,
                execute() {
                    return {
                        dialogue: ["* Ralsei tried to Pacify, but Spamton is not TIRED."]
                    };
                }
            },
            {
                id: 'o_action',
                label: 'O-Action',
                icon: 'owca',
                requiresParty: 'owca',
                execute() {
                    const pick = SPAMTON_O_ACTION_LINES[Math.floor(Math.random() * SPAMTON_O_ACTION_LINES.length)];
                    return { dialogue: pick.slice() };
                }
            },
            {
                id: 'r_action',
                label: 'R-Action',
                icon: 'ralsei',
                requiresParty: 'ralsei',
                execute() {
                    const pick = SPAMTON_R_ACTION_LINES[Math.floor(Math.random() * SPAMTON_R_ACTION_LINES.length)];
                    return { dialogue: pick.slice() };
                }
            }
        ],
        onSpare() {
            return {
                dialogue: [
                    "* You tried to spare Spamton...",
                    "* Spamton: \"NO [[ Free Samples ]]!! PAY WITH YOUR [[ HeartShapedObject ]]!!\""
                ]
            };
        },
        winText: [
            "* You won!"
        ]
    },
    mercator: {
        name: 'MERCATOR',
        maxHp: 350,
        useMercy: true,
        actOptions: [
            {
                id: 'check',
                label: 'Check',
                execute() {
                    return {
                        dialogue: [
                            "* MERCATOR - A livid desert peddler whose scam flasks accidentally fueled five Dark Worlds.",
                            "* Still deeply susceptible to terrible customer decisions and gentle retail flattery."
                        ]
                    };
                }
            },
            {
                id: 'buy_weakness',
                label: 'Weakness Flask (4)',
                icons: ['emerald'],
                costItem: 'emerald',
                costCount: 4,
                rewardItem: 'weakness_flask',
                productName: 'Weakness Flask',
                mercatorShockLine: '* Mercator: "WAIT—YOU ACTUALLY PAID 4 EMERALDS FOR A FLASK LITERALLY LABELED \'WEAKNESS\'?! WHO DOES THAT?!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_weakness_o',
                label: 'Weakness FlaskO (2)',
                icons: ['owca', 'emerald'],
                requiresParty: 'owca',
                costItem: 'emerald',
                costCount: 2,
                rewardItem: 'weakness_flask',
                productName: 'Weakness Flask',
                haggleLine: '* Owca aggressively haggled the price down—for a bottle of pure Weakness!',
                mercatorShockLine: '* Mercator: "HOLD ON, YOU HAGGLED ME DOWN TO 2 EMERALDS JUST TO BUY GARBAGE?! MY BRAIN HURTS!!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_jumpless',
                label: 'Jumpless Flask (40)',
                icons: ['dark_dollar'],
                costItem: 'dark_dollar',
                costCount: 40,
                rewardItem: 'jumpless_flask',
                productName: 'Jumpless Flask',
                mercatorShockLine: '* Mercator: "ARE YOU SERIOUS?! IT LITERALLY REMOVES YOUR ABILITY TO JUMP AND YOU STILL BOUGHT IT?!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_jumpless_r',
                label: 'Jumpless FlaskR (20)',
                icons: ['ralsei', 'dark_dollar'],
                requiresParty: 'ralsei',
                costItem: 'dark_dollar',
                costCount: 20,
                rewardItem: 'jumpless_flask',
                productName: 'Jumpless Flask',
                haggleLine: '* Ralsei politely asked for a group discount on the Jumpless Flask!',
                mercatorShockLine: '* Mercator: "WHY IS THE POLITE GOAT HELPING YOU BUY A FLASK THAT GLUES YOUR FEET TO THE FLOOR?!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_pain',
                label: 'Pain Flask (5)',
                icons: ['emerald'],
                costItem: 'emerald',
                costCount: 5,
                rewardItem: 'pain_flask',
                productName: 'Pain Flask',
                mercatorShockLine: '* Mercator: "IT\'S CALLED THE PAIN FLASK!! IT JUST HURTS YOU!! WHY WOULD YOU HAND ME 5 EMERALDS FOR THAT?!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_pain_z',
                label: 'Pain FlaskZ (2)',
                icons: ['owca', 'ralsei', 'emerald'],
                requiresParty: 'both',
                costItem: 'emerald',
                costCount: 2,
                rewardItem: 'pain_flask',
                productName: 'Pain Flask',
                haggleLine: '* The whole party teamed up to negotiate a 60% discount on a bottle of straight-up pain!',
                mercatorShockLine: '* Mercator: "ALL THREE OF YOU TEAMED UP TO BARGAIN FOR A BOTTLE OF PAIN?! I CAN\'T EVEN STAY MAD AT THIS LEVEL OF CONFUSION!!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_empty',
                label: 'Empty Flask (50)',
                icons: ['dark_dollar'],
                costItem: 'dark_dollar',
                costCount: 50,
                rewardItem: 'empty_flask',
                productName: 'Empty Flask',
                mercatorShockLine: '* Mercator: "THERE ISN\'T EVEN LIQUID IN IT!! YOU JUST PAID 50 DARK DOLLARS FOR AIR IN A JAR!!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            },
            {
                id: 'buy_empty_z',
                label: 'Empty FlaskZ (20)',
                icons: ['owca', 'ralsei', 'dark_dollar'],
                requiresParty: 'both',
                costItem: 'dark_dollar',
                costCount: 20,
                rewardItem: 'empty_flask',
                productName: 'Empty Flask',
                haggleLine: '* Everyone pooled their bargaining power to score a steal on a completely empty bottle!',
                mercatorShockLine: '* Mercator: "YOU USED THE POWER OF FRIENDSHIP TO BUY AN EMPTY BOTTLE AT HALF OFF?! WHAT IS WRONG WITH YOU PEOPLE?!"',
                execute(mob, player) { return executeMercatorFlaskPurchase(mob, player, this); }
            }
        ],
        magicOptions: [
            {
                id: 'pacify',
                label: 'Pacify',
                requiresParty: 'ralsei',
                glowBlueWhenTired: true,
                execute(mob) {
                    if (mob.battle.tired) {
                        return {
                            endBattle: true,
                            winText: [
                                "* Ralsei used Pacify!",
                                "* Mercator slumped over, muttering about non-refundable invoices as he drifted off to sleep...",
                                "* You won!"
                            ]
                        };
                    }
                    return {
                        dialogue: ["* Ralsei tried to Pacify, but Mercator is still far too livid to sleep!"]
                    };
                }
            },
            {
                id: 'o_action',
                label: 'O-Action',
                icon: 'owca',
                requiresParty: 'owca',
                execute(mob) {
                    const prev = mob.battle.mercy || 0;
                    mob.battle.mercy = Math.min(100, prev + 5);
                    const entry = OWCA_MERCATOR_TECH_PITCHES[Math.floor(Math.random() * OWCA_MERCATOR_TECH_PITCHES.length)];
                    const replyLines = Array.isArray(entry.replies) ? entry.replies.slice() : [entry.reply];
                    replyLines[replyLines.length - 1] += ` (+5% MERCY -> ${mob.battle.mercy}%)`;
                    return {
                        dialogue: [entry.pitch, ...replyLines]
                    };
                }
            },
            {
                id: 'r_action',
                label: 'R-Action',
                icon: 'ralsei',
                requiresParty: 'ralsei',
                execute(mob) {
                    return executeMercatorRAction(mob);
                }
            }
        ],
        onSpare(mob) {
            if ((mob.battle.mercy || 0) >= 100) {
                return {
                    endBattle: true,
                    winText: [
                        "* You spared Mercator!",
                        "* Mercator: \"Ugh... fine! Keep your Dark Worlds! At least I finally moved some dead inventory...\"",
                        "* You won!"
                    ]
                };
            }
            return {
                dialogue: [`* Mercator is still fuming and refuses to be spared yet! (MERCY: ${mob.battle.mercy || 0}%)`]
            };
        },
        winText: [
            "* Mercator collapsed in a dramatic heap of empty flasks and receipts!",
            "* You won!"
        ]
    },
    flowery: {
        name: 'FLOWERY',
        maxHp: 1200,
        useMercy: true,
        actOptions: [
            {
                id: 'check',
                label: 'Check',
                execute() {
                    return {
                        dialogue: [
                            "* FLOWERY - A being taken shape from the Golden Flower.",
                            "* Everything about him is an illusion... but, with hope, can he make it real!?"
                        ]
                    };
                }
            },
            {
                id: 'posey',
                label: 'Posey',
                timingMode: 'posey',
                availableWhen(mob) {
                    return (mob.battle?.mercy || 0) < 10;
                },
                execute(mob, player, ctx) {
                    return evalFloweryPoseTiming(mob, ctx, "* You posed alone!");
                }
            },
            {
                id: 'posey_z',
                label: 'PoseyZ',
                icons: ['owca', 'ralsei'],
                requiresParty: 'both',
                timingMode: 'posey_z',
                availableWhen(mob) {
                    return (mob.battle?.mercy || 0) < 10;
                },
                execute(mob, player, ctx) {
                    return evalFloweryPoseTiming(mob, ctx, "* Everyone posed together!");
                }
            }
        ],
        magicOptions: [
            {
                id: 'o_action',
                label: 'O-Action',
                icon: 'owca',
                requiresParty: 'owca',
                execute(mob, player, ctx) {
                    const downed = countDownedBattleParty(player, ctx);
                    const prev = mob.battle.mercy || 0;
                    if (downed >= 1 && prev < 40) {
                        const gain = downed >= 2 ? 5 : 3;
                        mob.battle.mercy = Math.min(100, prev + gain);
                        return {
                            dialogue: [
                                `* Owca gives his all! Mercy increased! (+${gain}% MERCY -> ${mob.battle.mercy}%)`
                            ]
                        };
                    }
                    return {
                        dialogue: [
                            "* Owca gives his all!",
                            getRandomFloweryFlavour()
                        ]
                    };
                }
            },
            {
                id: 'r_action',
                label: 'R-Action',
                icon: 'ralsei',
                requiresParty: 'ralsei',
                execute(mob, player, ctx) {
                    const downed = countDownedBattleParty(player, ctx);
                    const prev = mob.battle.mercy || 0;
                    if (downed >= 1 && prev < 30) {
                        const gain = downed >= 2 ? 5 : 3;
                        mob.battle.mercy = Math.min(100, prev + gain);
                        return {
                            dialogue: [
                                `* Ralsei gives his all! Mercy increased! (+${gain}% MERCY -> ${mob.battle.mercy}%)`
                            ]
                        };
                    }
                    return {
                        dialogue: [
                            "* Ralsei gives his all!",
                            getRandomFloweryFlavour()
                        ]
                    };
                }
            }
        ],
        onSpare(mob) {
            if ((mob.battle.mercy || 0) >= 100) {
                return {
                    endBattle: true,
                    winText: [
                        "* You spared Flowery!",
                        "* You won!"
                    ]
                };
            }
            return {
                dialogue: [
                    `* Flowery is not ready to be spared yet. (MERCY: ${mob.battle.mercy || 0}%)`,
                    getRandomFloweryFlavour()
                ]
            };
        },
        winText: [
            "* Flowery's golden petals scattered across the Colosseum!",
            "* You won!"
        ]
    },
    floradinn: {
        name: 'FLORADINN',
        maxHp: 120,
        useMercy: true,
        actOptions: [
            {
                id: 'flatter',
                label: 'Flatter',
                execute(mob, player, ctx) {
                    const prev = mob.battle.mercy || 0;
                    mob.battle.mercy = Math.min(100, prev + 60);
                    return {
                        dialogue: [
                            "* You gently pressed Floradinn inside a book!",
                            `* Floradinn feels flattered! (+60% MERCY -> ${mob.battle.mercy}%)`
                        ]
                    };
                }
            },
            {
                id: 'flirt_o',
                label: 'FlirtO',
                icon: 'owca',
                requiresParty: 'owca',
                execute(mob, player, ctx) {
                    if (ctx.pOwca) {
                        ctx.pOwca.flirtFleeing = true;
                        ctx.pOwca.flirtFleeTimer = 0;
                    }
                    mob.battle.mercy = 100;
                    return {
                        dialogue: [
                            "* You tried to get Owca to join you in flirting with Floradinn...",
                            "* Owca panicked and ran away!",
                            "* Left on your own, you quickly dressed up as a flower instead.",
                            "* Floradinn is completely charmed by your floral disguise! (+100% MERCY -> 100%)"
                        ]
                    };
                }
            },
            {
                id: 'convince',
                label: 'Convince',
                icon: 'ralsei',
                requiresParty: 'ralsei',
                execute(mob, player, ctx) {
                    mob.battle.tired = true;
                    return {
                        dialogue: [
                            "* You and Ralsei gently convinced Floradinn to take a nice rest.",
                            "* Floradinn became TIRED!"
                        ]
                    };
                }
            }
        ],
        magicOptions: [
            {
                id: 'pacify',
                label: 'Pacify',
                requiresParty: 'ralsei',
                glowBlueWhenTired: true,
                execute(mob, player, ctx) {
                    if (mob.battle.tired) {
                        return {
                            endBattle: true,
                            winText: [
                                "* Ralsei used Pacify!",
                                "* Floradinn drifted off into a peaceful nap...",
                                "* You won!"
                            ]
                        };
                    }
                    return {
                        dialogue: ["* Ralsei tried to Pacify, but Floradinn is not TIRED."]
                    };
                }
            },
            {
                id: 'o_action',
                label: 'O-Action',
                icon: 'owca',
                requiresParty: 'owca',
                execute(mob, player, ctx) {
                    const prev = mob.battle.mercy || 0;
                    mob.battle.mercy = Math.min(100, prev + 40);
                    return {
                        dialogue: [
                            "* Owca pulled out an NVIDIA RTX 5090 GPU and showed it to Floradinn!",
                            `* Floradinn: "Whoa... is that really a 5090?! That's seriously cool!!" (+40% MERCY -> ${mob.battle.mercy}%)`
                        ]
                    };
                }
            },
            {
                id: 'r_action',
                label: 'R-Action',
                icon: 'ralsei',
                requiresParty: 'ralsei',
                execute(mob, player, ctx) {
                    const prev = mob.battle.mercy || 0;
                    mob.battle.mercy = Math.min(100, prev + 40);
                    const line = RALSEI_FLORADINN_R_ACTIONS[Math.floor(Math.random() * RALSEI_FLORADINN_R_ACTIONS.length)];
                    return {
                        dialogue: [`${line} (+40% MERCY -> ${mob.battle.mercy}%)`]
                    };
                }
            }
        ],
        onSpare(mob, player, ctx) {
            if ((mob.battle.mercy || 0) >= 100) {
                return {
                    endBattle: true,
                    winText: [
                        "* You spared Floradinn!",
                        "* Floradinn bowed graciously and fluttered back into the Garden.",
                        "* You won!"
                    ]
                };
            }
            return {
                dialogue: [`* Floradinn is not ready to be spared yet. (MERCY: ${mob.battle.mercy || 0}%)`]
            };
        },
        winText: [
            "* Floradinn scattered into a swirl of glowing petals!",
            "* You won!"
        ]
    }
};

function restoreFleeingOwca(player) {
    if (!player) return;
    const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id && !m.isDead);
    if (pOwca && pOwca.flirtFleeing) {
        pOwca.flirtFleeing = false;
        pOwca.x = player.x - 6;
        pOwca.y = player.y;
        pOwca.z = player.z + 6;
        pOwca.vx = 0; pOwca.vy = 0; pOwca.vz = 0;
        broadcast({ type: 'entity_update', mob: pOwca });
        broadcast({ type: 'spawner_particles', x: pOwca.x, y: pOwca.y + 3, z: pOwca.z, dim: pOwca.dim });
    }
}

// --- DELTARUNE BATTLE SYSTEM ---
function sendBattleState(player, mob, stateOverride = null, extraPayload = {}) {
    if (!mob.battle || !player) return;
    const pRalsei = mobs.find(m => m.type === 'ralsei' && m.inParty && m.ownerId === player.id && !m.isDead);
    const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id && !m.isDead);
    const cfg = CH5_BATTLE_CONFIGS[mob.type] || null;
    
    const client = getClientById(player.id);
    if (client) {
        const payload = {
            type: 'battle_state',
            state: stateOverride || mob.battle.state,
            mobId: mob.id,
            mobType: mob.type,
            playerHp: player.health,
            ralseiHp: pRalsei ? pRalsei.health : 0,
            owcaHp: pOwca ? pOwca.health : 0,
            hasRalsei: !!pRalsei,
            hasOwca: !!pOwca,
            ...extraPayload
        };

        if (cfg) {
            payload.isCustomBattle = true;
            payload.enemyName = cfg.name;
            payload.enemyHp = Math.max(0, mob.health);
            payload.enemyMaxHp = cfg.maxHp || 100;
            payload.mercy = Math.max(0, Math.min(100, mob.battle.mercy || 0));
            payload.tired = !!mob.battle.tired;
            payload.useMercy = !!cfg.useMercy;
            payload.actOptions = (cfg.actOptions || [])
                .filter(o => typeof o.availableWhen !== 'function' || o.availableWhen(mob))
                .map(o => ({
                    id: o.id,
                    label: o.label,
                    icon: o.icon || null,
                    icons: o.icons || null,
                    requiresParty: o.requiresParty || null,
                    timingMode: o.timingMode || null,
                    costItem: o.costItem || null,
                    costCount: o.costCount || 0
                }));
            payload.magicOptions = (cfg.magicOptions || []).map(o => ({
                id: o.id,
                label: o.label,
                icon: o.icon || null,
                requiresParty: o.requiresParty || null,
                glowBlueWhenTired: !!o.glowBlueWhenTired
            }));
        }

        client.send(JSON.stringify(payload));
    }
}

function startDeltaruneBattle(mob, player) {
    mob.battle = {
        active: true,
        playerId: player.id,
        state: 'menu',
        timer: 0,
        vulnerable: false,
        tired: false,
        mercy: 0,
        savedSurvivalInventory: (mob.type === 'mercator' && mob.isCh5BossMercator && player.mode === 'survival')
            ? JSON.parse(JSON.stringify(player.inventory))
            : null
    };
    mob.isManicAttacking = false;
    player.battleId = mob.id;
    const partyOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id && !m.isDead);
    // Owca only skips non-Chapter 5 battles!
    if (partyOwca && mob.dim !== 'ch5_garden') {
        const client = getClientById(player.id);
        if (client) client.send(JSON.stringify({ type: 'deltarune_text', text: ['* You watch owca play deltarune. He plays the game for you.' ]}));
        mob.health = 0;
        endDeltaruneBattle(mob);
        return;
    }
    sendBattleState(player, mob, 'menu');
}

function beginEnemyTurnServer(mob) {
    if (!mob || !mob.battle || !mob.battle.active) return;
    const player = players.get(mob.battle.playerId);
    const client = getClientById(mob.battle.playerId);

    // Flowery's Turn 1 attack always begins with his BRAVELY COLORED HEART announcement
    if (mob.type === 'flowery' && !mob.battle.bravelyHeartAnnounced) {
        mob.battle.bravelyHeartAnnounced = true;
        mob.battle.state = 'pre_attack_dialogue';
        mob.battle.vulnerable = false;
        mob.battle.timer = 25.0;
        const pName = (player && player.username ? player.username.trim() : '') || 'Player';
        sendBattleState(player, mob, 'dialogue_wait', {
            dialogue: [
                `* Alright, ${pName}... If you want to prove your worth...`,
                `* Charge up your BRAVELY COLORED HEART!`
            ]
        });
        return;
    }

    // Right after Colosseum Flowery announces BRAVELY COLORED HEART, trigger the 2FA Totem & Void Weaver cutscene!
    if (mob.type === 'flowery' && mob.isColosseumFlowery && mob.battle.bravelyHeartAnnounced) {
        triggerColosseumTotemCutsceneServer(mob, player);
        return;
    }

    mob.battle.state = 'enemy_turn_realtime';
    mob.battle.vulnerable = false;
    mob.battle.timer = 7.0;
    if (mob.type === 'mercator' && mob.isCh5BossMercator) {
        mob.isManicAttacking = true;
        broadcast({ type: 'entity_update', mob });
    } else if (mob.type === 'spamton') {
        mob.isSpamtonAttacking = true;
        broadcast({ type: 'entity_update', mob });
    }
    if (client) client.send(JSON.stringify({ type: 'battle_state', state: 'enemy_turn_realtime', mobId: mob.id, mobType: mob.type }));
}

function endDeltaruneBattle(mob, customWinText = null, playerDefeated = false) {
    if (mob && (mob.isManicAttacking || mob.isSpamtonAttacking)) {
        mob.isManicAttacking = false;
        mob.isSpamtonAttacking = false;
        broadcast({ type: 'entity_update', mob });
    }
    if (!mob.battle) return;
    const player = players.get(mob.battle.playerId);
    if (player) {
        player.battleId = null;
        restoreFleeingOwca(player);
    }
    const cfg = CH5_BATTLE_CONFIGS[mob.type] || null;
    const winText = customWinText || (cfg && cfg.winText ? cfg.winText : null);
    const client = getClientById(mob.battle.playerId);
    if (client) {
        const endMsg = { type: 'battle_state', state: 'ended' };
        if (winText) endMsg.winText = winText;
        client.send(JSON.stringify(endMsg));
    }
    mob.battle.active = false;
    
    if (mob.type === 'lancer') {
        mob.health = 200; // Keep him alive for cutscene
        broadcast({ type: 'entity_update', mob: mob });
        if (client) {
            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                "* My bike ran out of fuel!",
                "* I'll get you next time, clowns!",
                "* (Lancer retreats...)"
            ]}));
        }
        setTimeout(() => {
            mob.isDead = true;
            broadcast({ type: 'entity_update', mob: mob });
            if (client) {
                client.send(JSON.stringify({ type: 'deltarune_text', text: [
                    "* Well, that was strange.",
                    "* Come on, let's keep moving forward!"
                ]}));
            }
            setTimeout(() => {
                if (player) {
                    player.x = 80000; player.y = 20; player.z = 80000;
                    if (client) {
                        client.send(JSON.stringify({ type: 'teleport', x: player.x, y: player.y, z: player.z, dim: 'dark_world' }));
                        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You have entered the Cyber Field.' }));
                    }
                    const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === player.id);
                    if (pRalsei) { pRalsei.x = player.x + 5; pRalsei.y = player.y; pRalsei.z = player.z; broadcast({ type: 'entity_update', mob: pRalsei }); }
                    const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id);
                    if (pOwca) { pOwca.x = player.x - 5; pOwca.y = player.y; pOwca.z = player.z; broadcast({ type: 'entity_update', mob: pOwca }); }
                }
            }, 6000);
        }, 8000);
    } else if (mob.type === 'queen') {
            mob.health = 300; 
            broadcast({ type: 'entity_update', mob: mob });
            if (client) {
                client.send(JSON.stringify({ type: 'deltarune_text', text: [
                    "* Okay You Win",
                    "* Here Is Your Currency",
                    "* (You got 100 Emeralds!)",
                    "* Wait...",
                    "* Who Is That Television Man?"
                ]}));
                if (player) {
                    player.inventory['emerald'] = (player.inventory['emerald'] || 0) + 100;
                    client.send(JSON.stringify({ type: 'inventory_update', inventory: player.inventory }));
                }
            }
            setTimeout(() => {
                mob.isDead = true;
                if (player) {
                    for (const k of worldBlocks.keys()) { if (k.endsWith(',dark_world')) worldBlocks.delete(k); }
                    for (let i = mobs.length - 1; i >= 0; i--) { if (mobs[i].dim === 'dark_world' && !mobs[i].inParty) mobs[i].isDead = true; }
                    broadcast({ type: 'reset_dimension', dim: 'dark_world' });
                    
                    // Build Ch 3 Room and Sync to Client
                    const updates = [];
                    for(let x=-10; x<=10; x++) { 
                        for(let z=-10; z<=10; z++) { 
                            addBlock(x*5, 0, z*5, 'obsidian', 'dark_world'); 
                            updates.push({ x: x*5, y: 0, z: z*5, type: 'obsidian', dim: 'dark_world' });
                        } 
                    }
                    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });

                    const t = spawnMob('tenna', 0, 5, 20, 'dark_world');
                    t.tennaEncounter = true;
                    
                    player.x = 0; player.y = 20; player.z = 0; player.dim = 'dark_world';
                    if (client) {
                        client.send(JSON.stringify({ type: 'teleport', x: 0, y: 20, z: 0, dim: 'dark_world' }));
                        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You have entered Mike\'s Studio.' }));
                    }
                    
                    const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === player.id);
                    if (pRalsei) { pRalsei.x = 5; pRalsei.y = 20; pRalsei.z = 0; broadcast({ type: 'entity_update', mob: pRalsei }); }
                    const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id);
                    if (pOwca) { pOwca.x = -5; pOwca.y = 20; pOwca.z = 0; broadcast({ type: 'entity_update', mob: pOwca }); }
                }
            }, 8000);
        } else if (mob.type === 'titan') {
        mob.health = 500; 
        broadcast({ type: 'entity_update', mob: mob });
        if (client) {
            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                "* The Titan falls.",
                "* You got 100 Emeralds!",
                "* The Dark Fountain is sealing..."
            ]}));
            if (player) {
                player.inventory['emerald'] = (player.inventory['emerald'] || 0) + 100;
                client.send(JSON.stringify({ type: 'inventory_update', inventory: player.inventory }));
            }
        }
        setTimeout(() => {
            mob.isDead = true;
            if (player) {
                player.x = 0; player.y = 60; player.z = 0; player.dim = 'overworld';
                if (client) client.send(JSON.stringify({ type: 'teleport', x: 0, y: 60, z: 0, dim: 'overworld' }));
                
                const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === player.id);
                if (pRalsei) { pRalsei.dim = 'overworld'; pRalsei.x = 5; pRalsei.y = 60; pRalsei.z = 0; broadcast({ type: 'entity_update', mob: pRalsei }); }
                const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === player.id);
                if (pOwca) { pOwca.dim = 'overworld'; pOwca.x = -5; pOwca.y = 60; pOwca.z = 0; broadcast({ type: 'entity_update', mob: pOwca }); }
                
                for (const k of worldBlocks.keys()) { if (k.endsWith(',dark_world')) worldBlocks.delete(k); }
                for (let i = mobs.length - 1; i >= 0; i--) { if (mobs[i].dim === 'dark_world' && !mobs[i].inParty) mobs[i].isDead = true; }
                broadcast({ type: 'reset_dimension', dim: 'dark_world' });
                generateDarkWorldServer(); 
            }
        }, 8000);
    } else if (playerDefeated && mob.isColosseumFlowery) {
        mob.health = 1200;
        ch5GardenCutsceneState.colosseumBattleStarted = false;
        broadcast({ type: 'entity_update', mob: mob });
    } else if (playerDefeated && mob.type === 'spamton') {
        mob.spamtonRawDmg = 0;
        mob.health = SPAMTON_MAX_HP;
        mob.x = 517 * BLOCK_SIZE;
        mob.y = 4.5 * BLOCK_SIZE;
        mob.z = -290 * BLOCK_SIZE;
        ch5GardenCutsceneState.spamtonIntroActive = false;
        broadcast({ type: 'entity_update', mob: mob });
    } else if (playerDefeated && mob.type === 'mercator' && mob.isCh5BossMercator) {
        // Room reset will clean up the boss Mercator and restore the Dark Jungle room
    } else {
        if (mob.type === 'mercator' && mob.isCh5BossMercator) {
            ch5MercatorRoomState.phase = 'defeated';
            spawnCh5ColosseumGlitchBlocksServer();
            broadcastToDimension('ch5_garden', { type: 'ch5_mercator_defeated', colosseumBeamGone: true });
        }
        mob.isDead = true; 
        broadcast({ type: 'entity_update', mob: mob });
    }
}

function damagePlayerInBattle(pl, amount) {
    if (pl.battleId) {
        const mob = mobs.find(m => m.id === pl.battleId);
        if (mob && mob.battle && mob.battle.active) {
            if (mob.battle.state === 'turk_intro_dialogue') return true; // Remaining projectiles cannot hurt the player
            let targets = [{type: 'player', ref: pl}];
            const pRalsei = mobs.find(m => m.type === 'ralsei' && m.inParty && m.ownerId === pl.id && !m.isDead && m.health > 0);
            if (pRalsei) targets.push({type: 'mob', ref: pRalsei});
            const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === pl.id && !m.isDead && m.health > 0);
            if (pOwca) targets.push({type: 'mob', ref: pOwca});

            let target;
            const partyTargets = targets.slice(1);
            if (mob.type === 'spamton' && partyTargets.length > 0) {
                const clampedHp = Math.max(3, Math.min(20, pl.health));
                const partyRedirectChance = (pl.health <= 3 || pl.health <= amount)
                    ? 1.0
                    : (0.5 + ((20 - clampedHp) / 17) * 0.5);
                target = (Math.random() < partyRedirectChance)
                    ? partyTargets[Math.floor(Math.random() * partyTargets.length)]
                    : targets[0];
            } else {
                target = targets[Math.floor(Math.random() * targets.length)];
            }
            if (target.type === 'player') {
                target.ref.health -= amount;
                if (target.ref.health < 0) target.ref.health = 0;
                const client = getClientById(target.ref.id);
                if (client) client.send(JSON.stringify({ type: 'damage', health: target.ref.health }));
                
                const completelyDead = (target.ref.health <= 0) && (!pRalsei || pRalsei.health <= 0) && (!pOwca || pOwca.health <= 0);
                if (completelyDead) {
                    const diedToBossMercator = (mob.type === 'mercator' && mob.isCh5BossMercator);
                    const diedToSpamton = (mob.type === 'spamton');
                    if (diedToSpamton && turkAiFixed) {
                        // Player survives on 1 HP and Turk intervenes!
                        target.ref.health = 1;
                        if (client) client.send(JSON.stringify({ type: 'damage', health: 1 }));
                        clearMobProjectilesServer(mob.id);
                        if (mob.isSpamtonAttacking) {
                            mob.isSpamtonAttacking = false;
                            broadcast({ type: 'entity_update', mob });
                        }
                        const alreadyIntervened = !!mob.battle.turkIntervened;
                        mob.battle.turkIntervened = true;
                        mob.battle.state = 'turk_intro_dialogue';
                        mob.battle.vulnerable = false;
                        mob.battle.timer = 40.0;
                        moveTurkToColosseumServer();

                        const turkLines = alreadyIntervened
                            ? [
                                "* (You barely clung to 1 HP!)",
                                "* Turk: \"Whoa, careful! Don't forget—try picking 'Turk's Idea' in ACT!\""
                            ]
                            : [
                                "* (At the last second, you survived on 1 HP!)",
                                "* Turk: \"Hold on—WAIT A SECOND!!\"",
                                "* Turk: \"I was back at the Flower Market when I noticed that giant beam of light in the sky suddenly disappeared!\"",
                                "* Turk: \"I came over curious to see why... and I find YOU fighting this glitchy salesman?!\"",
                                "* Turk: \"Hey, mind if I help resolve this conflict? Now that my AI's fixed... I've got an IDEA!\""
                            ];
                        sendBattleState(target.ref, mob, 'dialogue_wait', { dialogue: turkLines });
                        return true;
                    }
                    if (diedToBossMercator && target.ref.mode === 'survival' && mob.battle.savedSurvivalInventory) {
                        target.ref.inventory = JSON.parse(JSON.stringify(mob.battle.savedSurvivalInventory));
                        if (client) client.send(JSON.stringify({ type: 'inventory_update', inventory: target.ref.inventory }));
                    }
                    if (target.ref.in2FAFlow) fail2FAServer(target.ref);
                    else if (diedToBossMercator) {
                        const rp = getCh5MercatorDeathRespawnPos(target.ref);
                        target.ref.health = 20; target.ref.x = rp.x; target.ref.y = rp.y; target.ref.z = rp.z;
                        ch5MercatorRoomState.trackedPlayers.delete(target.ref.id);
                        if (client) client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                    } else if (target.ref.dim === 'ch5_garden') {
                        const rp = getCh5RespawnPos(target.ref);
                        target.ref.health = 20; target.ref.x = rp.x; target.ref.y = rp.y; target.ref.z = rp.z;
                        if (client) client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                        if (diedToSpamton) {
                            const rMob = mobs.find(m => m.type === 'ralsei' && m.ownerId === target.ref.id && !m.isDead);
                            if (rMob) { rMob.dim = 'ch5_garden'; rMob.x = rp.x + 6; rMob.y = rp.y - 10; rMob.z = rp.z; broadcast({ type: 'entity_update', mob: rMob }); }
                            const oMob = mobs.find(m => m.type === 'owca' && m.ownerId === target.ref.id && !m.isDead);
                            if (oMob) { oMob.dim = 'ch5_garden'; oMob.x = rp.x - 6; oMob.y = rp.y - 10; oMob.z = rp.z; broadcast({ type: 'entity_update', mob: oMob }); }
                        }
                    } else {
                        target.ref.health = 20; target.ref.x=0; target.ref.y=60; target.ref.z=0;
                        if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                    }
                    const defeatLines = diedToSpamton
                        ? ["* Your party fell in battle...", ...getRandomRalseiSpamtonDefeatLines()]
                        : ["* Your party fell in battle..."];
                    endDeltaruneBattle(mob, defeatLines, true);
                    if (diedToBossMercator) {
                        resetCh5MercatorRoomServer();
                    }
                } else {
                    sendBattleState(target.ref, mob, 'update_hp');
                }
            } else {
                target.ref.health -= (amount * 3); // Party takes scaling damage
                if (target.ref.health < 0) target.ref.health = 0;
                broadcast({ type: 'entity_update', mob: target.ref });
                sendBattleState(pl, mob, 'update_hp');
            }
            return true; 
        }
    }
    return false; 
}

function generate2FAArenaServer(cx, cy, cz) {
    const dim = 'pocket_2fa';
    const radius = 15;
    const updates = [];
    
    // Optimization: check if already generated for this coordinate
    if (worldBlocks.has(getKey(cx, cy - BLOCK_SIZE, cz, dim))) return;

    for(let x=-radius; x<=radius; x++) {
        for(let z=-radius; z<=radius; z++) {
            const dist = Math.sqrt(x*x + z*z);
            if (dist <= radius) {
                const bx = cx + x*BLOCK_SIZE;
                const bz = cz + z*BLOCK_SIZE;
                
                addBlock(bx, cy - BLOCK_SIZE, bz, 'bedrock', dim);
                updates.push({ x: bx, y: cy - BLOCK_SIZE, z: bz, type: 'bedrock', dim });
                
                if (dist > radius - 1) {
                    for(let py=0; py<4; py++) {
                        addBlock(bx, cy + py*BLOCK_SIZE, bz, 'obsidian', dim);
                        updates.push({ x: bx, y: cy + py*BLOCK_SIZE, z: bz, type: 'obsidian', dim });
                    }
                    addBlock(bx, cy + 4*BLOCK_SIZE, bz, 'glowstone', dim);
                    updates.push({ x: bx, y: cy + 4*BLOCK_SIZE, z: bz, type: 'glowstone', dim });
                } else if (Math.random() < 0.02) {
                    const h = Math.floor(Math.random() * 3) + 1;
                    for(let py=0; py<h; py++) {
                        addBlock(bx, cy + py*BLOCK_SIZE, bz, 'bedrock', dim);
                        updates.push({ x: bx, y: cy + py*BLOCK_SIZE, z: bz, type: 'bedrock', dim });
                    }
                }
            }
        }
    }
    
    if (updates.length > 0) {
        broadcast({ type: 'world_sync', modifications: updates });
    }
}

function generateCitadel(cx, cy, cz, dim) {
    console.log(`Generating Citadel at ${cx}, ${cy}, ${cz}`);
    // Base Platform (11x11)
    for(let x=-5; x<=5; x++) {
        for(let z=-5; z<=5; z++) {
            addBlock(cx + x*BLOCK_SIZE, cy, cz + z*BLOCK_SIZE, 'nether_brick', dim);
        }
    }
    
    // Pillars at corners
    const corners = [[-5,-5], [5,-5], [-5,5], [5,5]];
    corners.forEach(c => {
        for(let y=1; y<=5; y++) {
            addBlock(cx + c[0]*BLOCK_SIZE, cy + y*BLOCK_SIZE, cz + c[1]*BLOCK_SIZE, 'nether_brick', dim);
        }
        addBlock(cx + c[0]*BLOCK_SIZE, cy + 6*BLOCK_SIZE, cz + c[1]*BLOCK_SIZE, 'glowstone', dim);
    });

    // Central Spawner Altar
    addBlock(cx, cy + 1*BLOCK_SIZE, cz, 'nether_brick', dim);
    addBlock(cx, cy + 2*BLOCK_SIZE, cz, '2fa_block', dim);
    // The Spawner
    addBlock(cx, cy + 3*BLOCK_SIZE, cz, 'spawner', dim);
    spawners.push({ x: cx, y: cy + 3*BLOCK_SIZE, z: cz, dim: dim, timer: 0, mobType: 'blaze' });

    // Roof Ring
    for(let x=-3; x<=3; x++) {
        for(let z=-3; z<=3; z++) {
            if (Math.abs(x) === 3 || Math.abs(z) === 3) {
                addBlock(cx + x*BLOCK_SIZE, cy + 5*BLOCK_SIZE, cz + z*BLOCK_SIZE, 'nether_brick', dim);
            }
        }
    }
}

function updateSpawners(delta) {
    spawners.forEach(spawner => {
        // Check if spawner block still exists
        const k = getKey(spawner.x, spawner.y, spawner.z, spawner.dim);
        if (!worldBlocks.has(k) || worldBlocks.get(k).type !== 'spawner') {
            // Spawner broken
            spawner.broken = true; 
            return;
        }

        spawner.timer += delta;
        if (spawner.timer < 5.0) return; // Cooldown (5s)

        // Check for nearby player
        let playerNear = false;
        for(let p of players.values()) {
            if (p.dim === spawner.dim) {
                const dist = Math.hypot(p.x - spawner.x, p.y - spawner.y, p.z - spawner.z);
                if (dist < 16 * BLOCK_SIZE) { // 16 block activation range
                    playerNear = true;
                    break;
                }
            }
        }

        if (playerNear) {
            // Count existing mobs of type in area to prevent spam
            const nearbyMobs = mobs.filter(m => 
                !m.isDead && m.type === spawner.mobType && 
                Math.hypot(m.x - spawner.x, m.z - spawner.z) < 20 * BLOCK_SIZE
            ).length;

            if (nearbyMobs < 3) {
                // Spawn!
                spawner.timer = 0;
                
                // Random offset
                const ox = (Math.random() - 0.5) * 8 * BLOCK_SIZE;
                const oz = (Math.random() - 0.5) * 8 * BLOCK_SIZE;
                const spawnX = spawner.x + ox;
                const spawnZ = spawner.z + oz;
                const checkK = getKey(spawner.x + ox, spawner.y, spawner.z + oz, spawner.dim);
                const blockAtSpawn = worldBlocks.get(checkK);
                
                if (!blockAtSpawn || blockAtSpawn.type === 'air' || blockAtSpawn.type === 'water') {
                    // Spawn mob
                    spawnMob(spawner.mobType, spawnX, spawner.y, spawnZ, spawner.dim);
                    
                    // Visual FX
                    broadcast({ type: 'spawner_particles', x: spawner.x, y: spawner.y, z: spawner.z, dim: spawner.dim });
                }
            }
        }
    });
}

function generateEndWorld() {
    const size = 15;
    for (let x = -size; x < size; x++) {
        for (let z = -size; z < size; z++) {
            const dist = Math.sqrt(x*x + z*z);
            if (dist < size - Math.random() * 3) {
                const xp = x * BLOCK_SIZE;
                const zp = z * BLOCK_SIZE;
                addBlock(xp, 0, zp, 'end_stone', 'the_end');
                addBlock(xp, -BLOCK_SIZE, zp, 'end_stone', 'the_end');
            }
        }
    }
    const pillars = [[8, 8], [-8, -8], [8, -8], [-8, 8]];
    pillars.forEach(coord => {
        const h = 5 + Math.floor(Math.random() * 5);
        for(let y=1; y<h; y++) addBlock(coord[0] * BLOCK_SIZE, y * BLOCK_SIZE, coord[1] * BLOCK_SIZE, 'obsidian', 'the_end');
        spawnMob('end_crystal', coord[0] * BLOCK_SIZE, (h) * BLOCK_SIZE + 1.5, coord[1] * BLOCK_SIZE, 'the_end');
    });
    //addBlock(0, BLOCK_SIZE, -5 * BLOCK_SIZE, 'network_block', 'the_end'); Do not generate a network block in multiplayer
    addBlock(0, 0, -5 * BLOCK_SIZE, '2fa_block', 'the_end');
}

function createTree(x, y, z, dim) {
    for(let i=0; i<4; i++) addBlock(x, y + (i*BLOCK_SIZE), z, 'wood', dim);
    const topY = y + (4*BLOCK_SIZE);
    for(let lx=-1; lx<=1; lx++) {
        for(let lz=-1; lz<=1; lz++) {
            for(let ly=0; ly<=1; ly++) {
                    if(lx===0 && lz===0 && ly===0) continue;
                    addBlock(x + (lx*BLOCK_SIZE), topY + (ly*BLOCK_SIZE), z + (lz*BLOCK_SIZE), 'leaves', dim);
            }
        }
    }
    addBlock(x, topY + (2*BLOCK_SIZE), z, 'leaves', dim);
}

// --- FLUID SIMULATION ---
function triggerObservers(x, y, z, dim) {
    const offsets = [{x:5,y:0,z:0}, {x:-5,y:0,z:0}, {x:0,y:5,z:0}, {x:0,y:-5,z:0}, {x:0,y:0,z:5}, {x:0,y:0,z:-5}];
    let changed = false;
    for (let o of offsets) {
        const k = getKey(x+o.x, y+o.y, z+o.z, dim);
        const b = worldBlocks.get(k);
        if (b && b.type === 'observer') {
            b.state = b.state || {};
            if (!b.state.active) {
                b.state.active = true;
                b.state.timer = 0.5;
                broadcast({ type: 'block_update', x: x+o.x, y: y+o.y, z: z+o.z, blockType: 'observer', state: b.state, dim });
                changed = true;
            }
        }
    }
    if (changed) scheduleRedstoneUpdate(dim);
}

function tickRedstoneSensors(delta) {
    const timeRatio = (worldTime % DAY_DURATION) / DAY_DURATION;
    const isDay = timeRatio < 0.45 || timeRatio > 0.95;
    
    const activePlayers = Array.from(players.values());
    const aliveMobs = mobs.filter(m => !m.isDead);

    for (let k of redstoneRegistry) {
        const b = worldBlocks.get(k);
        if (!b) continue;
        const parts = k.split(',');
        const bx = parseInt(parts[0]), by = parseInt(parts[1]), bz = parseInt(parts[2]), dim = parts[3];

        let shouldBeActive = b.state?.active || false;
        let powerLevel = b.state?.powerOutput || 15;

        // Handle Timers
        if (b.state?.timer > 0) {
            b.state.timer -= delta;
            if (b.state.timer <= 0) shouldBeActive = false;
        }

        // Handle Dynamic Sensors
        if (b.type === 'pressure_plate' || b.type === 'auth_plate' || b.type === 'midas_plate') {
            shouldBeActive = false;
            const plateSurfaceY = by - BLOCK_SIZE * 0.45;
            const ents = [...activePlayers, ...aliveMobs];
            for (let e of ents) {
                if (e.dim !== dim) continue;
                const d = Math.hypot(e.x - bx, e.z - bz);
                const entFeetY = e.username ? (e.y - 10) : e.y;
                if (d < 4.5 && Math.abs(entFeetY - plateSurfaceY) < 3.5) {
                    if (b.type === 'auth_plate' && !e.authenticated) continue;
                    if (b.type === 'midas_plate' && !(e.midasTimer > 0)) continue;
                    shouldBeActive = true;
                    break;
                }
            }
        } else if (b.type === 'daylight_detector') {
            shouldBeActive = (dim === 'overworld' && isDay);
        } else if (b.type === 'fluid_sensor') {
            shouldBeActive = false;
            const offsets = [{x:5,y:0,z:0}, {x:-5,y:0,z:0}, {x:0,y:5,z:0}, {x:0,y:-5,z:0}, {x:0,y:0,z:5}, {x:0,y:0,z:-5}];
            for (let o of offsets) {
                const nk = getKey(bx+o.x, by+o.y, bz+o.z, dim);
                const nb = worldBlocks.get(nk);
                if (nb && isFluidBlockType(nb.type)) { shouldBeActive = true; break; }
            }
        } else if (b.type === 'corruption_sensor') {
            shouldBeActive = false;
            const rad = 10 * BLOCK_SIZE;
            for (let sx = bx - rad; sx <= bx + rad; sx+=BLOCK_SIZE) {
                for (let sz = bz - rad; sz <= bz + rad; sz+=BLOCK_SIZE) {
                    for (let sy = by - rad; sy <= by + rad; sy+=BLOCK_SIZE) {
                        const cb = worldBlocks.get(getKey(sx, sy, sz, dim));
                        if (cb && cb.type === 'corrupted_2fa_block') { shouldBeActive = true; break; }
                    }
                    if (shouldBeActive) break;
                }
                if (shouldBeActive) break;
            }
        } else if (b.type === 'void_sensor') {
            shouldBeActive = by < 0;
            powerLevel = Math.max(0, Math.min(15, Math.floor(-by / (10 * BLOCK_SIZE))));
        }

        if (shouldBeActive !== (b.state?.active || false) || powerLevel !== (b.state?.powerOutput || 15)) {
            b.state = b.state || {};
            b.state.active = shouldBeActive;
            b.state.powerOutput = powerLevel;
            broadcast({ type: 'block_update', x: bx, y: by, z: bz, blockType: b.type, state: b.state, dim });
            scheduleRedstoneUpdate(dim);
        }
    }
}

function scheduleRedstoneUpdate(dim) {
    pendingRedstone.add(dim);
}

function refreshRedstoneNetworkServer(dim) {
    const activeSensors = new Set(['redstone_block', 'redstone_torch', 'lever', 'button', 'observer', 'pressure_plate', 'auth_plate', 'daylight_detector', 'target_block', 'chat_detector', 'kromer_toll', 'fluid_sensor', 'void_sensor', 'midas_plate', 'corruption_sensor']);
    const floorPoweringInputs = new Set(['button', 'lever', 'pressure_plate', 'auth_plate', 'midas_plate']);
    const offsets = [{x:5,y:0,z:0}, {x:-5,y:0,z:0}, {x:0,y:5,z:0}, {x:0,y:-5,z:0}, {x:0,y:0,z:5}, {x:0,y:0,z:-5}];

    const dimEntries = [];
    const torchKeys = [];
    const workingUnlit = new Map();

    for (const k of Array.from(redstoneRegistry)) {
        if (!k.endsWith(',' + dim)) continue;
        const b = worldBlocks.get(k);
        if (!b) { redstoneRegistry.delete(k); continue; }
        dimEntries.push({ k, b });
        if (b.type === 'redstone_torch') {
            torchKeys.push(k);
            workingUnlit.set(k, !!b.state?.unlit);
        }
    }

    const isPowerCarrier = (blk) => blk && (blk.type === 'redstone_wire' || blk.type.startsWith('redstone_wire_') || activeSensors.has(blk.type));

    let powerMap = new Map();
    const seenTorchStates = new Set();
    const MAX_PASSES = 12;

    for (let pass = 0; pass < MAX_PASSES; pass++) {
        powerMap = new Map();
        const queue = [];

        // 1. Find sources
        for (const { k, b } of dimEntries) {
            let power = 0;
            if (activeSensors.has(b.type)) {
                if (b.type === 'redstone_block') power = 15;
                else if (b.type === 'redstone_torch') power = workingUnlit.get(k) ? 0 : 15;
                else if (b.state?.active) power = b.state.powerOutput || 15;
            }
            if (power > 0) {
                if (power > (powerMap.get(k) || 0)) {
                    powerMap.set(k, power);
                    queue.push({ k, p: power });
                }
                if (floorPoweringInputs.has(b.type)) {
                    const parts = k.split(',');
                    const underKey = getKey(parseInt(parts[0]), parseInt(parts[1]) - BLOCK_SIZE, parseInt(parts[2]), dim);
                    const underBlock = worldBlocks.get(underKey);
                    if (underBlock && underBlock.type !== 'air' && !isFluidBlockType(underBlock.type) && underBlock.type !== 'redstone_torch') {
                        if (power > (powerMap.get(underKey) || 0)) {
                            powerMap.set(underKey, power);
                            queue.push({ k: underKey, p: power });
                        }
                    }
                }
            }
        }

        // 2. Flood fill power
        while (queue.length > 0) {
            const { k, p } = queue.shift();
            if (p <= 0) continue;
            const parts = k.split(',');
            const x = parseInt(parts[0]), y = parseInt(parts[1]), z = parseInt(parts[2]);
            const srcBlock = worldBlocks.get(k);

            for (const o of offsets) {
                // Redstone torches never power the block directly underneath them
                if (srcBlock && srcBlock.type === 'redstone_torch' && o.y < 0) continue;
                const nk = getKey(x + o.x, y + o.y, z + o.z, dim);
                const nb = worldBlocks.get(nk);
                if (nb) {
                    if (nb.type === 'redstone_wire' || nb.type.startsWith('redstone_wire_')) {
                        if (p > 1) {
                            const cur = powerMap.get(nk) || 0;
                            if (p - 1 > cur) {
                                powerMap.set(nk, p - 1);
                                queue.push({ k: nk, p: p - 1 });
                            }
                        }
                    } else if (REDSTONE_OUTPUT_TYPES.has(nb.type)) {
                        powerMap.set(nk, Math.max(powerMap.get(nk) || 0, p));
                    }
                }
            }
        }

        if (torchKeys.length === 0) break;

        // 2b. Evaluate redstone torch inversion from block underneath
        let anyTorchFlipped = false;
        const nextUnlit = new Map();
        for (const tk of torchKeys) {
            const parts = tk.split(',');
            const tx = parseInt(parts[0]), ty = parseInt(parts[1]), tz = parseInt(parts[2]);
            const underKey = getKey(tx, ty - BLOCK_SIZE, tz, dim);
            const underBlock = worldBlocks.get(underKey);

            let underPowered = false;
            if (underBlock && underBlock.type !== 'air') {
                if ((powerMap.get(underKey) || 0) > 0) {
                    underPowered = true;
                } else if (!isFluidBlockType(underBlock.type) && underBlock.type !== 'redstone_torch') {
                    for (const o of offsets) {
                        if (o.x === 0 && o.y > 0 && o.z === 0) continue; // Ignore the torch itself above
                        const adjKey = getKey(tx + o.x, ty - BLOCK_SIZE + o.y, tz + o.z, dim);
                        const adjBlock = worldBlocks.get(adjKey);
                        if (isPowerCarrier(adjBlock) && (powerMap.get(adjKey) || 0) > 0) {
                            underPowered = true;
                            break;
                        }
                    }
                }
            }
            nextUnlit.set(tk, underPowered);
            if (underPowered !== workingUnlit.get(tk)) anyTorchFlipped = true;
        }

        if (!anyTorchFlipped) break;
        const sig = torchKeys.map(tk => nextUnlit.get(tk) ? '1' : '0').join('');
        if (seenTorchStates.has(sig)) break;
        seenTorchStates.add(sig);
        nextUnlit.forEach((val, tk) => workingUnlit.set(tk, val));
    }

    // 3. Apply changes
    const registrySnapshot = Array.from(redstoneRegistry);
    for (const k of registrySnapshot) {
        if (!k.endsWith(',' + dim)) continue;
        const b = worldBlocks.get(k);
        if (!b) { redstoneRegistry.delete(k); continue; }
        
        const newP = powerMap.get(k) || 0;
        const parts = k.split(',');
        const bx = parseInt(parts[0]), by = parseInt(parts[1]), bz = parseInt(parts[2]);

        if (b.type === 'redstone_torch') {
            const isUnlit = !!workingUnlit.get(k);
            if (!!b.state?.unlit !== isUnlit) {
                b.state = b.state || {};
                b.state.unlit = isUnlit;
                broadcast({ type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim });
            }
        } else if (b.type === 'redstone_wire' || b.type.startsWith('redstone_wire_')) {
            if ((b.state?.power || 0) !== newP) {
                b.state = b.state || {};
                b.state.power = newP;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
            }
        } else if (DOOR_TYPES.has(b.type)) {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (wasPowered !== isPowered) {
                b.state = b.state || {};
                b.state.powered = isPowered;
                b.state.open = isPowered;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
            }
        } else if (b.type === 'redstone_lamp_amber' || b.type === 'redstone_lamp_cyan' || b.type === 'redstone_lamp_magenta' || b.type === 'fluid_drainer' || b.type === 'jump_pad' || b.type === 'physics_normalizer') {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (wasPowered !== isPowered) {
                b.state = b.state || {};
                b.state.powered = isPowered;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
            }
        } else if (b.type === 'note_synth') {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (wasPowered !== isPowered) {
                b.state = b.state || {};
                b.state.powered = isPowered;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
                if (!wasPowered && isPowered) {
                    const inst = getNoteSynthInstrumentServer(bx, by, bz, dim);
                    broadcast({ type: 'play_note_synth', x: bx, y: by, z: bz, dim, note: b.state.note || 0, instrument: inst });
                }
            }
        } else if (b.type === 'piston') {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (!wasPowered && isPowered) {
                if (tryExtendPistonServer(bx, by, bz, dim, b)) {
                    b.state = b.state || {};
                    b.state.powered = true;
                    broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
                    broadcast({type: 'play_piston', x: bx, y: by, z: bz, dim, extend: true});
                }
            } else if (wasPowered && !isPowered) {
                retractPistonServer(bx, by, bz, dim, b);
                b.state = b.state || {};
                b.state.powered = false;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
                broadcast({type: 'play_piston', x: bx, y: by, z: bz, dim, extend: false});
            }
        } else if (b.type === 'spotify_block') {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (wasPowered !== isPowered) {
                b.state = b.state || {};
                b.state.powered = isPowered;
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
                if (!wasPowered && isPowered && b.state.songQuery && b.state.songQuery.trim()) {
                    const query = b.state.songQuery.trim();
                    players.forEach(pl => {
                        if (pl.dim === dim && Math.hypot(pl.x - bx, pl.y - by, pl.z - bz) <= 15 * BLOCK_SIZE) {
                            const client = getClientById(pl.id);
                            if (client) client.send(JSON.stringify({ type: 'trigger_spotify_block', query }));
                        }
                    });
                }
            }
        } else if (b.type === 'dispenser') {
            const wasPowered = b.state?.powered || false;
            const isPowered = newP > 0;
            if (wasPowered !== isPowered) {
                b.state = b.state || {};
                b.state.powered = isPowered;
                if (!wasPowered && isPowered) {
                    fireDispenserServer(bx, by, bz, dim, b);
                }
                broadcast({type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim});
            }
        }
    }
}

function spawnDroppedItemServer(item, count, x, y, z, dim, vx = 0, vy = 15, vz = 0, pickupDelay = 0.6) {
    if (!item || count <= 0) return;
    droppedItems.push({
        id: 'drop_' + Math.random().toString(36).substr(2, 9),
        item,
        count,
        x, y, z,
        vx, vy, vz,
        dim,
        pickupDelay,
        life: 120
    });
}

const MAX_OVERWORLD_CHICKENS = 8;
const NON_FULL_GRASS_EXCLUDE = new Set([
    'air', 'water', 'lava', 'garden_cyan_water', 'crop', 'cactus', 'fence', 'wooden_slab',
    'lantern', 'vine', 'chain', 'lily_pad', 'red_mushroom', 'ice_shard', 'button', 'lever',
    'redstone_wire', 'redstone_torch', 'pressure_plate', 'auth_plate', 'daylight_detector',
    'midas_plate', 'piston_head', 'door', 'mysterious_door', 'market_carpet_1',
    'market_carpet_2', 'red_carpet', 'market_sign', 'void_sign',
    'flower_white', 'flower_pink', 'flower_golden', 'flower_pale'
]);
let chickenSpawnTimerServer = 0;

function isSolidGrassBlockServer(type) {
    return typeof type === 'string' && type.includes('grass') && !NON_FULL_GRASS_EXCLUDE.has(type);
}

function updateChickenSpawningServer(delta) {
    chickenSpawnTimerServer += delta;
    if (chickenSpawnTimerServer < 4.0) return;
    chickenSpawnTimerServer = 0;

    const overworldPlayers = Array.from(players.values()).filter(p => p.dim === 'overworld' && p.health > 0);
    if (overworldPlayers.length === 0) return;

    // Count existing overworld chickens under their dedicated cap & gently despawn distant natural ones
    let chickenCount = 0;
    for (let i = mobs.length - 1; i >= 0; i--) {
        const m = mobs[i];
        if (m.isDead || m.dim !== 'overworld' || m.type !== 'chicken') continue;
        const nearAny = overworldPlayers.some(p => Math.hypot(p.x - m.x, p.z - m.z) < 260);
        if (m.naturalSpawn && !nearAny) {
            m.isDead = true;
            broadcast({ type: 'entity_update', mob: m });
            continue;
        }
        chickenCount++;
    }
    if (chickenCount >= MAX_OVERWORLD_CHICKENS) return;

    const anchor = overworldPlayers[Math.floor(Math.random() * overworldPlayers.length)];
    for (let attempt = 0; attempt < 8; attempt++) {
        const ang = Math.random() * Math.PI * 2;
        const dist = 30 + Math.random() * 75;
        const sx = Math.round((anchor.x + Math.cos(ang) * dist) / BLOCK_SIZE) * BLOCK_SIZE;
        const sz = Math.round((anchor.z + Math.sin(ang) * dist) / BLOCK_SIZE) * BLOCK_SIZE;

        const topY = Math.round((anchor.y + 40) / BLOCK_SIZE) * BLOCK_SIZE;
        for (let gy = topY; gy >= -20; gy -= BLOCK_SIZE) {
            const b = worldBlocks.get(getKey(sx, gy, sz, 'overworld'));
            if (!b || b.type === 'air') continue;
            if (isSolidGrassBlockServer(b.type)) {
                const above1 = worldBlocks.get(getKey(sx, gy + BLOCK_SIZE, sz, 'overworld'));
                const above2 = worldBlocks.get(getKey(sx, gy + 2 * BLOCK_SIZE, sz, 'overworld'));
                if ((!above1 || above1.type === 'air') && (!above2 || above2.type === 'air')) {
                    const ch = spawnMob('chicken', sx, gy + BLOCK_SIZE, sz, 'overworld');
                    ch.naturalSpawn = true;
                    return;
                }
            }
            break; // Highest non-air surface wasn't an open solid grass block
        }
    }
}

function updateDroppedItemsServer(delta) {
    const survivalPlayers = Array.from(players.values()).filter(p => p.mode === 'survival' && p.health > 0);
    for (let i = droppedItems.length - 1; i >= 0; i--) {
        const d = droppedItems[i];
        d.life -= delta;
        if (d.pickupDelay > 0) d.pickupDelay -= delta;

        d.vy -= 9.8 * 35.0 * delta;
        d.vx *= 0.92;
        d.vz *= 0.92;

        d.x += d.vx * delta;
        d.z += d.vz * delta;

        let groundY = -601;
        const bx = Math.round(d.x / BLOCK_SIZE) * BLOCK_SIZE;
        const bz = Math.round(d.z / BLOCK_SIZE) * BLOCK_SIZE;
        for (let gy = Math.floor(d.y / BLOCK_SIZE) * BLOCK_SIZE; gy > -600; gy -= BLOCK_SIZE) {
            const b = worldBlocks.get(getKey(bx, gy, bz, d.dim));
            if (b && b.type !== 'air' && !isFluidBlockType(b.type) && b.type !== 'crop' && b.type !== 'crop_seed' && b.type !== 'dead_bush' && b.type !== 'jungle_charm' && !b.type.startsWith('flower_')) {
                groundY = gy + BLOCK_SIZE * 0.65;
                break;
            }
            if (gy === 0 && d.dim === 'the_void') {
                groundY = gy + BLOCK_SIZE * 0.65;
                break;
            }
        }

        if (d.y + d.vy * delta < groundY) {
            d.y = groundY;
            d.vy = 0;
            d.vx *= 0.7;
            d.vz *= 0.7;
        } else {
            d.y += d.vy * delta;
        }

        if (d.life <= 0 || d.y < -600) {
            droppedItems.splice(i, 1);
            continue;
        }

        if (d.pickupDelay <= 0) {
            let pickedUp = false;
            for (const p of survivalPlayers) {
                if (p.dim !== d.dim) continue;
                const dist = Math.hypot(p.x - d.x, (p.y - 6) - d.y, p.z - d.z);
                if (dist <= 7.5) {
                    p.inventory[d.item] = (p.inventory[d.item] || 0) + d.count;
                    const client = getClientById(p.id);
                    if (client) {
                        client.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        client.send(JSON.stringify({ type: 'item_pickup' }));
                    }
                    pickedUp = true;
                    break;
                }
            }
            if (pickedUp) {
                droppedItems.splice(i, 1);
            }
        }
    }
}

function spawnArrowProjectileServer({ x, y, z, vx, vy, vz, dim, ownerId = 'mob', ownerType = 'mob', damage = 4, isCrit = false, effect = null, punch = 0, life = 8.0 }) {
    const proj = {
        id: 'arr_' + Math.random().toString(36).substr(2, 9),
        type: 'arrow',
        x, y, z,
        vx, vy, vz,
        dim,
        ownerId,
        ownerType,
        damage,
        isCrit: !!isCrit,
        effect: effect || null,
        punch: Number(punch) || 0,
        life
    };
    projectiles.push(proj);
    return proj;
}

function fireMobParabolicArrowServer(mob, targetX, targetY, targetZ, speed = 110, effect = null) {
    const sx = mob.x, sy = mob.y + 5.0, sz = mob.z;
    const dx = targetX - sx, dy = targetY - sy, dz = targetZ - sz;
    const horizDist = Math.max(1.0, Math.hypot(dx, dz));
    const flightTime = Math.max(0.14, Math.min(1.65, horizDist / (speed * 0.92)));
    const spread = () => (Math.random() - 0.5) * 9;
    const vx = (dx / flightTime) + spread();
    const vz = (dz / flightTime) + spread();
    const vy = (dy / flightTime) + 0.5 * ARROW_GRAVITY * flightTime + (Math.random() - 0.5) * 5;
    const hLen = Math.max(0.01, Math.hypot(dx, dz));

    spawnArrowProjectileServer({
        x: sx + (dx / hLen) * 3.0,
        y: sy,
        z: sz + (dz / hLen) * 3.0,
        vx, vy, vz,
        dim: mob.dim,
        ownerId: mob.id,
        ownerType: 'mob',
        damage: effect === 'weakness' ? 3 : 4,
        isCrit: false,
        effect,
        life: 7.0
    });
}

function fireDispenserServer(x, y, z, dim, block) {
    if (!block.state) block.state = {};
    if (!Array.isArray(block.state.slots)) block.state.slots = Array(9).fill(null);

    const nonEmptyIndices = [];
    for (let i = 0; i < 9; i++) {
        if (block.state.slots[i] && block.state.slots[i].item && block.state.slots[i].count > 0) {
            nonEmptyIndices.push(i);
        }
    }
    if (nonEmptyIndices.length === 0) return;

    const chosenIdx = nonEmptyIndices[Math.floor(Math.random() * nonEmptyIndices.length)];
    const slot = block.state.slots[chosenIdx];
    const item = slot.item;
    slot.count--;
    if (slot.count <= 0) block.state.slots[chosenIdx] = null;

    const dir = getFacingVector(block.state.facing || 'north');
    const fx = x + dir.x * BLOCK_SIZE;
    const fy = y + dir.y * BLOCK_SIZE;
    const fz = z + dir.z * BLOCK_SIZE;

    if (item.startsWith('spawn_egg_')) {
        const mobType = item.replace('spawn_egg_', '');
        spawnMob(mobType, fx, fy, fz, dim);
    } else if (item === 'flint_and_steel' || item === 'blaze_rod') {
        projectiles.push({
            id: Math.random().toString(36).substr(2, 9),
            type: 'fireball',
            x: fx, y: fy + 1, z: fz,
            vx: dir.x * 40, vy: dir.y * 40, vz: dir.z * 40,
            dim, ownerId: 'dispenser', ownerType: 'dispenser', life: 5.0
        });
    } else if (item === 'arrow') {
        const spread = () => (Math.random() - 0.5) * 6;
        const speed = 135;
        spawnArrowProjectileServer({
            x: fx, y: fy + 1, z: fz,
            vx: dir.x * speed + spread(),
            vy: dir.y * speed + (dir.y === 0 ? 18 : 0) + spread(),
            vz: dir.z * speed + spread(),
            dim,
            ownerId: 'dispenser',
            ownerType: 'dispenser',
            damage: 4,
            isCrit: false,
            life: 8.0
        });
    } else if (isFluidBlockType(item)) {
        const fk = getKey(fx, fy, fz, dim);
        const existing = worldBlocks.get(fk);
        if (!existing || existing.type === 'air') {
            addBlock(fx, fy, fz, item, dim, { level: 8 });
            broadcast({ type: 'block_update', x: fx, y: fy, z: fz, blockType: item, dim, state: { level: 8 } });
            scheduleFluidUpdate(fx, fy, fz, dim);
        }
    } else if (item === 'potent_sulfur') {
        createExplosion(fx + dir.x * BLOCK_SIZE, fy, fz + dir.z * BLOCK_SIZE, dim, 2.5);
    } else if (item === 'martyr_flask') {
        createVoidExplosion(fx + dir.x * BLOCK_SIZE, fy, fz + dir.z * BLOCK_SIZE, dim);
    } else if (item === 'void_flask') {
        spawnDroppedItemServer(item, 1, fx, fy + 1, fz, dim, dir.x * 18, 15, dir.z * 18, 0.6);
    } else if (item === 'healing_salve' || item === 'dark_candy' || item.endsWith('_flask')) {
        players.forEach(pl => {
            if (pl.dim !== dim) return;
            if (Math.hypot(pl.x - fx, (pl.y - 5) - fy, pl.z - fz) <= 18) {
                const client = getClientById(pl.id);
                if (item === 'healing_salve') { pl.regenTimer = 30.0; pl.regenTick = 0; }
                else if (item === 'dark_candy') {
                    pl.health = Math.min(20, (pl.health || 20) + 5);
                    if (client) client.send(JSON.stringify({ type: 'damage', health: pl.health }));
                }
                else if (item === 'lead_flask') pl.immovableTimer = 30.0;
                else if (item === 'helium_flask') pl.heliumTimer = 30.0;
                else if (item === 'midas_flask') pl.midasTimer = 30.0;
                else if (item === 'determination_flask') pl.determinationTimer = 30.0;
                if (client) {
                    client.send(JSON.stringify({
                        type: 'status_sync',
                        regenTimer: pl.regenTimer,
                        voidWalkerTimer: pl.voidWalkerTimer,
                        immovableTimer: pl.immovableTimer,
                        heliumTimer: pl.heliumTimer,
                        midasTimer: pl.midasTimer,
                        determinationTimer: pl.determinationTimer
                    }));
                }
            }
        });
    } else {
        spawnDroppedItemServer(item, 1, fx, fy + 1, fz, dim, dir.x * 18, 15, dir.z * 18, 0.6);
    }
}

function getFacingVector(facing) {
    switch (facing) {
        case 'down': return { x: 0, y: -1, z: 0 };
        case 'north': return { x: 0, y: 0, z: -1 };
        case 'south': return { x: 0, y: 0, z: 1 };
        case 'east': return { x: 1, y: 0, z: 0 };
        case 'west': return { x: -1, y: 0, z: 0 };
        default: return { x: 0, y: 1, z: 0 };
    }
}

function getNoteSynthInstrumentServer(x, y, z, dim) {
    const below = worldBlocks.get(getKey(x, y - BLOCK_SIZE, z, dim));
    if (!below) return 'default';
    const t = below.type;
    if (['stone', 'cobblestone', 'obsidian', 'netherrack', 'end_stone', 'bedrock'].includes(t)) return 'stone';
    if (['sand', 'sandstone'].includes(t)) return 'sand';
    if (['wood', 'wooden_slab', 'fence', 'dark_tree_log'].includes(t)) return 'wood';
    if (['glowstone', 'lantern'].includes(t) || t.startsWith('redstone_lamp')) return 'glowstone';
    return 'default';
}

function tryExtendPistonServer(px, py, pz, dim, pistonBlock) {
    const facing = pistonBlock.state?.facing || 'up';
    const dir = getFacingVector(facing);
    const line = [];
    let foundSpace = false;

    for (let i = 1; i <= 8; i++) {
        const cx = px + dir.x * i * BLOCK_SIZE;
        const cy = py + dir.y * i * BLOCK_SIZE;
        const cz = pz + dir.z * i * BLOCK_SIZE;
        const ck = getKey(cx, cy, cz, dim);
        const cb = worldBlocks.get(ck);
        if (!cb || cb.type === 'air' || isFluidBlockType(cb.type)) {
            foundSpace = true;
            break;
        }
        if (UNBREAKABLE_BLOCKS.includes(cb.type) || cb.type === 'piston_head' || (cb.type === 'piston' && cb.state?.powered)) {
            return false;
        }
        line.push({ x: cx, y: cy, z: cz, key: ck, block: cb });
    }
    if (!foundSpace) return false;

    const updates = [];
    for (let i = line.length - 1; i >= 0; i--) {
        const item = line[i];
        const nx = item.x + dir.x * BLOCK_SIZE;
        const ny = item.y + dir.y * BLOCK_SIZE;
        const nz = item.z + dir.z * BLOCK_SIZE;
        const nk = getKey(nx, ny, nz, dim);

        worldBlocks.delete(item.key);
        redstoneRegistry.delete(item.key);
        addBlock(nx, ny, nz, item.block.type, dim, item.block.state || {});
        updates.push({ x: nx, y: ny, z: nz, type: item.block.type, dim, state: item.block.state || {} });
    }

    const hx = px + dir.x * BLOCK_SIZE;
    const hy = py + dir.y * BLOCK_SIZE;
    const hz = pz + dir.z * BLOCK_SIZE;
    const headState = { facing, parentKey: getKey(px, py, pz, dim) };
    addBlock(hx, hy, hz, 'piston_head', dim, headState);
    updates.push({ x: hx, y: hy, z: hz, type: 'piston_head', dim, state: headState });

    broadcast({ type: 'world_sync', modifications: updates });

    // Push players and mobs occupying any pushed space or the head space
    const pushedBoxes = [{ x: hx, y: hy, z: hz }, ...line.map(l => ({ x: l.x + dir.x * BLOCK_SIZE, y: l.y + dir.y * BLOCK_SIZE, z: l.z + dir.z * BLOCK_SIZE }))];
    players.forEach(pl => {
        if (pl.dim !== dim) return;
        for (const box of pushedBoxes) {
            if (Math.abs(pl.x - box.x) < 4 && Math.abs((pl.y - 5) - box.y) < 6 && Math.abs(pl.z - box.z) < 4) {
                pl.x += dir.x * BLOCK_SIZE;
                pl.y += dir.y * BLOCK_SIZE;
                pl.z += dir.z * BLOCK_SIZE;
                const client = getClientById(pl.id);
                if (client) {
                    client.send(JSON.stringify({ type: 'teleport', x: pl.x, y: pl.y, z: pl.z, dim: pl.dim }));
                    client.send(JSON.stringify({ type: 'knockback', vx: dir.x * 80, vy: Math.max(0, dir.y * 120), vz: dir.z * 80 }));
                }
                break;
            }
        }
    });
    mobs.forEach(m => {
        if (m.isDead || m.dim !== dim) return;
        for (const box of pushedBoxes) {
            if (Math.abs(m.x - box.x) < 4 && Math.abs(m.y - box.y) < 6 && Math.abs(m.z - box.z) < 4) {
                m.x += dir.x * BLOCK_SIZE;
                m.y += dir.y * BLOCK_SIZE;
                m.z += dir.z * BLOCK_SIZE;
                m.vx += dir.x * 40;
                m.vy += Math.max(0, dir.y * 60);
                m.vz += dir.z * 40;
                broadcast({ type: 'entity_update', mob: m });
                break;
            }
        }
    });

    scheduleRedstoneUpdate(dim);
    return true;
}

function retractPistonServer(px, py, pz, dim, pistonBlock) {
    const facing = pistonBlock.state?.facing || 'up';
    const dir = getFacingVector(facing);
    const hx = px + dir.x * BLOCK_SIZE;
    const hy = py + dir.y * BLOCK_SIZE;
    const hz = pz + dir.z * BLOCK_SIZE;
    const hk = getKey(hx, hy, hz, dim);
    const hb = worldBlocks.get(hk);
    if (hb && hb.type === 'piston_head') {
        worldBlocks.delete(hk);
        broadcast({ type: 'block_update', x: hx, y: hy, z: hz, blockType: 'air', dim });
        wakeNeighbors(hx, hy, hz, dim);
    }
}

function isPointInPhysicsNormalizerServer(x, y, z, dim) {
    const halfExtent = 7.5 * BLOCK_SIZE; // 15x15x15 block cube
    for (const k of redstoneRegistry) {
        if (!k.endsWith(',' + dim)) continue;
        const b = worldBlocks.get(k);
        if (b && b.type === 'physics_normalizer' && b.state?.powered) {
            const parts = k.split(',');
            const nx = parseInt(parts[0]), ny = parseInt(parts[1]), nz = parseInt(parts[2]);
            if (Math.abs(x - nx) <= halfExtent && Math.abs(y - ny) <= halfExtent && Math.abs(z - nz) <= halfExtent) {
                return true;
            }
        }
    }
    return false;
}

function isBlockedByFluidDrainer(x, y, z, dim) {
    const maxDist = 4 * BLOCK_SIZE;
    for (const k of redstoneRegistry) {
        if (!k.endsWith(dim)) continue;
        const b = worldBlocks.get(k);
        if (b && b.type === 'fluid_drainer' && b.state?.powered) {
            const parts = k.split(',');
            const dx = parseInt(parts[0]), dy = parseInt(parts[1]), dz = parseInt(parts[2]);
            if (Math.max(Math.abs(x - dx), Math.abs(y - dy), Math.abs(z - dz)) <= maxDist) {
                return true;
            }
        }
    }
    return false;
}

function tickFluidDrainersServer() {
    const maxDist = 4 * BLOCK_SIZE;
    for (const k of redstoneRegistry) {
        const b = worldBlocks.get(k);
        if (!b || b.type !== 'fluid_drainer' || !b.state?.powered) continue;
        const parts = k.split(',');
        const dx = parseInt(parts[0]), dy = parseInt(parts[1]), dz = parseInt(parts[2]), dim = parts[3];

        let drained = 0;
        for (let sy = dy + maxDist; sy >= dy - maxDist && drained < 3; sy -= BLOCK_SIZE) {
            for (let sx = dx - maxDist; sx <= dx + maxDist && drained < 3; sx += BLOCK_SIZE) {
                for (let sz = dz - maxDist; sz <= dz + maxDist && drained < 3; sz += BLOCK_SIZE) {
                    const fk = getKey(sx, sy, sz, dim);
                    const fb = worldBlocks.get(fk);
                    if (fb && isFluidBlockType(fb.type)) {
                        worldBlocks.delete(fk);
                        broadcast({ type: 'block_update', x: sx, y: sy, z: sz, blockType: 'air', dim });
                        wakeNeighbors(sx, sy, sz, dim);
                        drained++;
                    }
                }
            }
        }
    }
}

function scheduleFluidUpdate(x, y, z, dim) {
    fluidQueue.add(getKey(x, y, z, dim));
}

function wakeNeighbors(x, y, z, dim) {
    const offsets = [
        {x:0, y:1, z:0}, {x:0, y:-1, z:0},
        {x:1, y:0, z:0}, {x:-1, y:0, z:0},
        {x:0, y:0, z:1}, {x:0, y:0, z:-1}
    ];
    offsets.forEach(o => {
        const k = getKey(x + o.x*BLOCK_SIZE, y + o.y*BLOCK_SIZE, z + o.z*BLOCK_SIZE, dim);
        const b = worldBlocks.get(k);
        if (b && isFluidBlockType(b.type)) {
            fluidQueue.add(k);
        }
    });
}

// --- FLUID SIMULATION ---
let fluidTickTimer = 0;
let fluidDrainerTickCounter = 0;
const FLUID_TICK_RATE = 0.1; // Update fluids every 0.1s (slower flow)

function updateFluids(delta) {
    // Accumulate time to slow down flow
    fluidTickTimer += delta;
    if (fluidTickTimer < FLUID_TICK_RATE) return;
    fluidTickTimer = 0;

    fluidDrainerTickCounter++;
    if (fluidDrainerTickCounter >= 4) {
        fluidDrainerTickCounter = 0;
        tickFluidDrainersServer();
    }

    if (fluidQueue.size === 0) return;

    const processing = Array.from(fluidQueue);
    fluidQueue.clear();

    processing.forEach(key => {
        const parts = key.split(',');
        const x = parseInt(parts[0]);
        const y = parseInt(parts[1]);
        const z = parseInt(parts[2]);
        const dim = parts[3];

        const block = worldBlocks.get(key);
        if (!block || !isFluidBlockType(block.type)) return;

        const level = block.state?.level !== undefined ? block.state.level : 8; // Default to 8
        const type = block.type;

        // 1. Try Flowing Down
        const downY = y - BLOCK_SIZE;
        if (downY < FLUID_MIN_Y) return;
        const downKey = getKey(x, downY, z, dim);
        const downBlock = worldBlocks.get(downKey);

        if (!downBlock || downBlock.type === 'air' || (downBlock.type === type && (downBlock.state?.level || 8) < 8)) {
             if (isBlockedByFluidDrainer(x, downY, z, dim)) return;
             // If air, place source. If liquid is not full, fill it.
             if (!downBlock || downBlock.type !== type || (downBlock.state?.level || 8) < 8) {
                addBlock(x, downY, z, type, dim, { level: 8 });
                broadcast({ type: 'block_update', x, y: downY, z, blockType: type, dim, state: { level: 8 } });
                scheduleFluidUpdate(x, downY, z, dim);
                return; 
             }
        }

        // 2. Flowing Sideways (Only if on solid ground or full liquid)
        // If we can't go down, try spreading
        if (level > 1) {
            const offsets = [{x:1, z:0}, {x:-1, z:0}, {x:0, z:1}, {x:0, z:-1}];
            offsets.forEach(o => {
                const nx = x + o.x * BLOCK_SIZE;
                const nz = z + o.z * BLOCK_SIZE;
                const nKey = getKey(nx, y, nz, dim);
                const nBlock = worldBlocks.get(nKey);
                if (isBlockedByFluidDrainer(nx, y, nz, dim)) return;

                if (!nBlock || nBlock.type === 'air') {
                    // Flow to empty space with decayed strength
                    const newLevel = level - 1;
                    addBlock(nx, y, nz, type, dim, { level: newLevel });
                    broadcast({ type: 'block_update', x: nx, y, z: nz, blockType: type, dim, state: { level: newLevel } });
                    scheduleFluidUpdate(nx, y, nz, dim);
                } else if (nBlock.type === type) {
                    // Equalize or fill if neighbor is much lower
                    const nLevel = nBlock.state?.level || 0;
                    if (nLevel < level - 1) {
                         // Update neighbor to be higher
                         const newLevel = level - 1;
                         addBlock(nx, y, nz, type, dim, { level: newLevel });
                         broadcast({ type: 'block_update', x: nx, y, z: nz, blockType: type, dim, state: { level: newLevel } });
                         scheduleFluidUpdate(nx, y, nz, dim);
                    }
                }
            });
        }
    });
}

// --- LAKE GENERATION ---
function generateLake(dim) {
    console.log("Generating Lake...");

    const cx = (Math.random() > 0.5 ? 1 : -1) * (8 + Math.random() * 8) * BLOCK_SIZE;
    const cz = (Math.random() > 0.5 ? 1 : -1) * (8 + Math.random() * 8) * BLOCK_SIZE;
    const radius = 6 + Math.random() * 6;

    for (let x = -radius; x <= radius; x++) {
        for (let z = -radius; z <= radius; z++) {
            const dist = Math.sqrt(x*x + z*z);
            if (dist > radius) continue;

            const wx = cx + x * BLOCK_SIZE;
            const wz = cz + z * BLOCK_SIZE;
            
            // Bowl shape depth
            const depth = Math.floor(radius - dist) * 0.6; 
            
            // Find surface (IGNORING TREES)
            let surfaceY = -100;
            // Scan from top down
            for(let y=30; y>-10; y--) {
                const k = getKey(Math.round(wx/5)*5, y*5, Math.round(wz/5)*5, dim);
                const block = worldBlocks.get(k);
                // Ignore leaves, wood, and existing water/air when finding "Ground"
                if (block && block.type !== 'air' && block.type !== 'leaves' && block.type !== 'wood' && block.type !== 'cactus') { 
                    surfaceY = y*5; 
                    break; 
                }
            }
            if(surfaceY === -100) continue; // No ground found

            // Carve Air and Fill Water
            for (let d = 0; d < depth + 2; d++) {
                const dy = surfaceY - (d * BLOCK_SIZE);
                const bx = Math.round(wx/5)*5;
                const bz = Math.round(wz/5)*5;

                // 1. Remove whatever is there (Tree parts, dirt, stone)
                const k = getKey(bx, dy, bz, dim);
                if (worldBlocks.has(k)) {
                    worldBlocks.delete(k);
                    broadcast({ type: 'block_update', x: bx, y: dy, z: bz, blockType: 'air', dim });
                }
                
                // 2. Fill Water (only up to slightly below surface)
                if (d > 0) {
                     addBlock(bx, dy, bz, 'water', dim, { level: 8 });
                     broadcast({ type: 'block_update', x: bx, y: dy, z: bz, blockType: 'water', dim, state: { level: 8 } });
                }
                
                // 3. Ensure Solid Bottom
                // If this is the bottom-most layer of the lake, place sand below it
                if (d === Math.floor(depth + 2) - 1 || d > depth) {
                    const belowY = dy - BLOCK_SIZE;
                    const belowK = getKey(bx, belowY, bz, dim);
                    const belowBlock = worldBlocks.get(belowK);
                    // If below is air or water (leaking), plug it with sand
                    if (!belowBlock || belowBlock.type === 'air' || belowBlock.type === 'water' || belowBlock.type === 'leaves') {
                         addBlock(bx, belowY, bz, 'sand', dim);
                         broadcast({ type: 'block_update', x: bx, y: belowY, z: bz, blockType: 'sand', dim });
                    }
                }
            }
        }
        
        // Generate Sky Lift in the center of the lake
        const lakeBx = Math.round(cx/5)*5; const lakeBz = Math.round(cz/5)*5;
        for(let y=30; y>-10; y--) {
            const k = getKey(lakeBx, y*5, lakeBz, dim);
            const b = worldBlocks.get(k);
            if (b && b.type === 'water') {
                addBlock(lakeBx, y*5 + BLOCK_SIZE, lakeBz, 'lily_pad', dim, { isSkyLift: true });
                broadcast({ type: 'block_update', x: lakeBx, y: y*5 + BLOCK_SIZE, z: lakeBz, blockType: 'lily_pad', dim, state: { isSkyLift: true } });
                
                for(let dy=y*5; dy>-50; dy-=BLOCK_SIZE) {
                    const bk = getKey(lakeBx, dy, lakeBz, dim);
                    const bb = worldBlocks.get(bk);
                    if (bb && bb.type !== 'water') {
                        worldBlocks.delete(bk);
                        addBlock(lakeBx, dy, lakeBz, 'magma', dim);
                        broadcast({ type: 'block_update', x: lakeBx, y: dy, z: lakeBz, blockType: 'magma', dim });
                        break;
                    }
                }
                break;
            }
        }
    }
}

function saveWorld(overrideSnapshot = null, filename = 'world_save.json') {
    try {
        // Persist both currently online players and offline players in pendingSessions
        const savedPlayersMap = new Map();
        pendingSessions.forEach((pData, sId) => savedPlayersMap.set(sId, pData));
        players.forEach(pData => {
            if (pData && pData.sessionId) savedPlayersMap.set(pData.sessionId, pData);
        });

        const state = {
            blocks: Array.from(worldBlocks.entries()).map(([k, v]) => ({ key: k, val: v })),
            mobs: mobs,
            players: Array.from(savedPlayersMap.values()),
            projectiles: projectiles,
            spawners: spawners,
            worldTime: worldTime,
            turkAiFixed: !!turkAiFixed,
            mercatorDefeated: ch5MercatorRoomState.phase === 'defeated',
            spamtonDefeated: !!spamtonDefeated,
            turkAiLapisGiven: !!turkAiLapisGiven,
            colosseumBeamGone: !!ch5GardenCutsceneState.colosseumBeamGone,
            spamtonGlitchSpawned: !!ch5GardenCutsceneState.spamtonGlitchSpawned,
            hammerBrokenOff: !!ch5GardenCutsceneState.hammerBrokenOff,
            colosseumTotemStarted: !!ch5GardenCutsceneState.colosseumTotemStarted,
            colosseumWeaverSpawned: !!ch5GardenCutsceneState.colosseumWeaverSpawned,
            voidSeaGenerated: !!voidSeaGenerated,
            voidCathedralPos: voidCathedralPos || null,
            voidEvaluatedSectors: Array.from(voidEvaluatedSectors),
            hostSessionId: players.get(hostId)?.sessionId || hostSessionId,
            hostHTMLSnapshot: overrideSnapshot || hostHTMLSnapshot,
            hostCoreClientCode: hostCoreClientCode
        };
        fs.writeFileSync(filename, JSON.stringify(state));
        console.log(`World saved successfully to ${filename}.`);
    } catch (e) {
        console.error(`Failed to save world to ${filename}:`, e);
    }
}

function loadWorld(filename) {
    console.log(`Loading World State from ${filename}...`);
    try {
        const state = JSON.parse(fs.readFileSync(filename, 'utf8'));
        redstoneRegistry.clear();
        let prunedFluids = 0;
        state.blocks.forEach(b => {
            if (b.val && isFluidBlockType(b.val.type)) {
                const by = parseInt(b.key.split(',')[1]);
                if (by < FLUID_MIN_Y) { prunedFluids++; return; }
            }
            worldBlocks.set(b.key, b.val);
            if (b.val && (REDSTONE_BLOCK_TYPES.has(b.val.type) || b.val.type.startsWith('redstone_wire'))) {
                redstoneRegistry.add(b.key);
            }
        });
        if (prunedFluids > 0) console.log(`Pruned ${prunedFluids} out-of-bounds fluid blocks below Y=${FLUID_MIN_Y}.`);
        mobs.push(...state.mobs);
        if (state.players) {
            state.players.forEach(p => {
                p.inventory = mergeStarterInventory(p.inventory);
                pendingSessions.set(p.sessionId, p);
            });
        }
        if (state.projectiles) projectiles.push(...state.projectiles);
        if (state.spawners) spawners.push(...state.spawners);
        hostSessionId = state.hostSessionId;
        worldTime = state.worldTime || 0;
        turkAiFixed = !!state.turkAiFixed;
        spamtonDefeated = !!state.spamtonDefeated;
        turkAiLapisGiven = !!state.turkAiLapisGiven;
        if (state.colosseumBeamGone) ch5GardenCutsceneState.colosseumBeamGone = true;
        if (state.spamtonGlitchSpawned) ch5GardenCutsceneState.spamtonGlitchSpawned = true;
        if (state.mercatorDefeated || state.spamtonGlitchSpawned || state.colosseumBeamGone || state.spamtonDefeated) {
            ch5MercatorRoomState.phase = 'defeated';
        }
        if (state.hammerBrokenOff) ch5GardenCutsceneState.hammerBrokenOff = true;
        if (state.colosseumTotemStarted) ch5GardenCutsceneState.colosseumTotemStarted = true;
        if (state.colosseumWeaverSpawned) ch5GardenCutsceneState.colosseumWeaverSpawned = true;
        if (state.voidSeaGenerated) voidSeaGenerated = true;
        if (state.voidCathedralPos && typeof state.voidCathedralPos.x === 'number' && typeof state.voidCathedralPos.z === 'number') {
            voidCathedralPos = { x: state.voidCathedralPos.x, z: state.voidCathedralPos.z };
        }
        if (Array.isArray(state.voidEvaluatedSectors)) {
            voidEvaluatedSectors.clear();
            state.voidEvaluatedSectors.forEach(k => voidEvaluatedSectors.add(k));
        }
        if (spamtonDefeated) ensureDeathByAiBotAtMarketServer();
        hostHTMLSnapshot = state.hostHTMLSnapshot;
        hostCoreClientCode = state.hostCoreClientCode || null;
        mobs.forEach(m => protectImmortalPartyMob(m));
        return true;
    } catch (e) {
        console.error(`Failed to load world from ${filename}:`, e);
        return false;
    }
}

// --- SPOTIFY SERVER TOKEN & MIRROR ENGINE ---
let spotifyServerToken = null;
let spotifyServerTokenExpiresAt = 0;
let spotifyTokenInflight = null;

async function getServerSpotifyToken() {
    const now = Date.now();
    if (spotifyServerToken && now < spotifyServerTokenExpiresAt - 30_000) {
        return { accessToken: spotifyServerToken, expiresAt: spotifyServerTokenExpiresAt };
    }
    if (!spotifyClientId || !spotifyClientSecret) {
        throw new Error('spotify_credentials_unconfigured');
    }
    if (spotifyTokenInflight) return spotifyTokenInflight;

    spotifyTokenInflight = (async () => {
        try {
            const basicAuth = Buffer.from(`${spotifyClientId}:${spotifyClientSecret}`).toString('base64');
            const response = await fetch('https://accounts.spotify.com/api/token', {
                method: 'POST',
                headers: {
                    Authorization: `Basic ${basicAuth}`,
                    'Content-Type': 'application/x-www-form-urlencoded'
                },
                body: 'grant_type=client_credentials'
            });
            if (!response.ok) throw new Error(`spotify_token_http_${response.status}`);
            const data = await response.json();
            if (!data || !data.access_token) throw new Error('spotify_token_missing');

            spotifyServerToken = data.access_token;
            spotifyServerTokenExpiresAt = Date.now() + ((Number(data.expires_in) || 3600) * 1000);
            return { accessToken: spotifyServerToken, expiresAt: spotifyServerTokenExpiresAt };
        } finally {
            spotifyTokenInflight = null;
        }
    })();

    return spotifyTokenInflight;
}

function initWorld() {
    if (fs.existsSync('anomaly_server_state.json')) {
        console.log("Loading Anomalous Server State (Override)...");
        if (loadWorld('anomaly_server_state.json')) {
            fs.unlinkSync('anomaly_server_state.json');
            saveWorld(); // Persist the anomaly state to standard save
            return;
        }
    } 
    
    if (fs.existsSync('world_save.json')) {
        if (loadWorld('world_save.json')) return;
    } 
    
    console.log("Generating Server World...");
    generateOverworld();
    generateEndWorld();
    generateNether();
    generateDesertMarketServer('overworld');
    generateSkyIslandsServer('overworld');
    generateFrostedTaigaServer('overworld');
    generateDarkWorldServer();
    generateCh5GardenServer();
}

function addBlock(x, y, z, type, dim, state = {}) {
    const k = getKey(x,y,z,dim);
    worldBlocks.set(k, { type, state });
    if (REDSTONE_BLOCK_TYPES.has(type) || type.startsWith('redstone_wire')) {
        redstoneRegistry.add(k);
    }
}

function checkMarketQuestServer(dim) {
    if (dim !== 'overworld') return;
    const cx = 300; const cz = 0; const y = 10;
    
    const b1 = worldBlocks.get(getKey(cx + 15, y + 5, cz + 15, dim));
    const b2 = worldBlocks.get(getKey(cx - 15, y + 5, cz + 15, dim));
    const b3 = worldBlocks.get(getKey(cx, y + 5, cz - 15, dim));

    if (b1 && b1.type === 'packed_ice' && b2 && b2.type === 'red_mushroom' && b3 && b3.type === 'end_stone') {
        const cBlock = worldBlocks.get(getKey(cx, y + 5, cz, dim));
        if (!cBlock || cBlock.type !== 'market_carpet_2') {
            const updates = [];
            for(let dx=-5; dx<=5; dx+=5) {
                for(let dz=-5; dz<=5; dz+=5) {
                    addBlock(cx+dx, y + 5, cz+dz, 'market_carpet_2', dim, { isMagicCarpet: true });
                    updates.push({ x: cx+dx, y: y + 5, z: cz+dz, type: 'market_carpet_2', dim: dim, state: { isMagicCarpet: true } });
                }
            }
            const mx = 50000; const mz = 50000;
            for(let dx=-5; dx<=5; dx+=5) {
                for(let dz=-5; dz<=5; dz+=5) {
                    addBlock(mx+dx, 5, mz+dz, 'market_carpet_2', dim, { isMagicCarpet: true });
                    updates.push({ x: mx+dx, y: 5, z: mz+dz, type: 'market_carpet_2', dim: dim, state: { isMagicCarpet: true } });
                }
            }
            broadcast({ type: 'world_sync', modifications: updates });
            broadcast({ type: 'quest_complete', x: cx, y: y + 5, z: cz, dim });
        }
    }
}

function trySummonDiddyGolemServer(x, y, z, dim) {
    const topKey = getKey(x, y, z, dim);
    const midKey = getKey(x, y - BLOCK_SIZE, z, dim);
    const baseKey = getKey(x, y - 2 * BLOCK_SIZE, z, dim);

    const top = worldBlocks.get(topKey);
    const mid = worldBlocks.get(midKey);
    const base = worldBlocks.get(baseKey);

    if (!top || top.type !== 'obsidian') return false;
    if (!mid || mid.type !== 'dirt') return false;
    if (!base || base.type !== 'dirt') return false;

    worldBlocks.delete(topKey);
    worldBlocks.delete(midKey);
    worldBlocks.delete(baseKey);

    broadcast({ type:'block_update', x, y, z, blockType:'air', dim });
    broadcast({ type:'block_update', x, y: y - BLOCK_SIZE, z, blockType:'air', dim });
    broadcast({ type:'block_update', x, y: y - 2 * BLOCK_SIZE, z, blockType:'air', dim });

    const mob = spawnMob('diddy', x, y + BLOCK_SIZE, z, dim);
    mob.health = 20;
    mob.naturalSpawn = false;
    mob.isGolem = true;

    return true;
}

function trySummonRedstoneGolemServer(x, y, z, dim) {
    const topKey = getKey(x, y, z, dim);
    const midKey = getKey(x, y - BLOCK_SIZE, z, dim);
    const baseKey = getKey(x, y - 2 * BLOCK_SIZE, z, dim);

    const top = worldBlocks.get(topKey);
    const mid = worldBlocks.get(midKey);
    const base = worldBlocks.get(baseKey);

    if (!top || top.type !== 'redstone_block') return false;
    if (!mid || mid.type !== 'redstone_block') return false;
    if (!base || base.type !== 'redstone_block') return false;

    worldBlocks.delete(topKey);
    worldBlocks.delete(midKey);
    worldBlocks.delete(baseKey);

    broadcast({ type:'block_update', x, y, z, blockType:'air', dim });
    broadcast({ type:'block_update', x, y: y - BLOCK_SIZE, z, blockType:'air', dim });
    broadcast({ type:'block_update', x, y: y - 2 * BLOCK_SIZE, z, blockType:'air', dim });

    const mob = spawnMob('diddy', x, y + BLOCK_SIZE, z, dim);
    mob.health = 20;
    mob.naturalSpawn = false;
    mob.isGolem = true;
    mob.isRedstone = true;

    return true;
}

function spawnMob(type, x, y, z, dim) {
    let health = 3;
    if (type === 'villager' || type === 'merchant' || type === 'mercator') health = 5;
    if (type === 'diddy') health = 4;
    if (type === 'end_crystal') health = 1;
    if (type === 'blaze') health = 20;
    if (type === 'pigman') health = 20;
    if (type === 'voidling') health = 50;
    if (type === 'void_weaver') health = 40;
    if (type === 'void_behemoth') health = 100;
    if (type === 'frostbound') health = 40;
    if (type === 'lynx') health = 15;
    if (type === 'tork') health = 100;
    if (type === 'owca') health = 30;
    if (type === 'ralsei') health = 50;
    if (type === 'lancer') health = 200;
    if (type === 'scc') health = 100;
    if (type === 'queen') health = 300;
    if (type === 'berdly') health = 150;
    if (type === 'flowery') health = 250;
    if (type === 'turk') health = 100;
    if (type === 'chicken') health = 4;
    if (type === 'flower_chicken') health = 12;
    if (type === 'floradinn') health = 120;
    if (type === 'spamton') health = SPAMTON_MAX_HP;
    if (type === 'death_by_ai_bot') health = 100;
    if (type === 'tork_spirit') health = 9999;
    
    let trades = [];
    if (type === 'villager') {
        const tradePool = [
            { costItem: 'dirt', costCount: 10, rewardItem: 'emerald', rewardCount: 1 },
            { costItem: 'emerald', costCount: 2, rewardItem: 'door', rewardCount: 1 },
            { costItem: 'stone', costCount: 20, rewardItem: 'emerald', rewardCount: 1 },
            { costItem: 'wooden_slab', costCount: 1, costItem2: 'ice_shard', costCount2: 1, rewardItem: 'ice_knife', rewardCount: 1 },
            { costItem: 'wooden_slab', costCount: 1, costItem2: 'iron_ingot', costCount2: 1, rewardItem: 'iron_sword', rewardCount: 1 },
            { costItem: 'wooden_slab', costCount: 1, costItem2: 'iron_ingot', costCount2: 1, rewardItem: 'iron_pickaxe', rewardCount: 1 },
            { costItem: 'emerald', costCount: 5, rewardItem: 'mysterious_door', rewardCount: 1 },
            { costItem: 'wood', costCount: 10, rewardItem: 'emerald', rewardCount: 1 },
            { costItem: 'crop', costCount: 8, rewardItem: 'emerald', rewardCount: 1 },
            { costItem: 'feather', costCount: 1, costItem2: 'wood', costCount2: 1, rewardItem: 'arrow', rewardCount: 4 },
            { costItem: 'wood', costCount: 4, rewardItem: 'crafting_table', rewardCount: 1 }
        ];
        trades = tradePool.sort(() => 0.5 - Math.random()).slice(0, 3);
    }
    else if (type === 'merchant') {
            const tradePool = [
                { costItem: 'gold_nugget', costCount: 5, rewardItem: 'healing_salve', rewardCount: 1 },
                { costItem: 'emerald', costCount: 15, rewardItem: 'void_charm', rewardCount: 1 },
                { costItem: 'sand', costCount: 20, rewardItem: 'market_carpet_1', rewardCount: 4 },
                { costItem: 'cobblestone', costCount: 15, rewardItem: 'market_awning', rewardCount: 2 },
                { costItem: 'emerald', costCount: 20, rewardItem: 'spawn_egg_voidling', rewardCount: 1 },
                { costItem: 'void_sign', costCount: 1, costItem2: 'wood', costCount2: 1, rewardItem: 'void_sign', rewardCount: 2 },
                { costItem: 'garden_marble', costCount: 1, costItem2: 'door', costCount2: 1, rewardItem: 'ivory_door', rewardCount: 1 },
                { costItem: 'emerald', costCount: 8, rewardItem: 'bow', rewardCount: 1 }
            ];
            trades = tradePool.sort(() => 0.5 - Math.random()).slice(0, 4);
        }
        else if (type === 'mercator') {
            trades = [
                { costItem: 'emerald', costCount: 5, rewardItem: 'lead_flask', rewardCount: 1 },
                { costItem: 'emerald', costCount: 5, rewardItem: 'helium_flask', rewardCount: 1 },
                { costItem: 'emerald', costCount: 5, rewardItem: 'midas_flask', rewardCount: 1 },
                { costItem: 'emerald', costCount: 5, rewardItem: 'martyr_flask', rewardCount: 1 },
                { costItem: 'emerald', costCount: 5, rewardItem: 'determination_flask', rewardCount: 1 }
            ];
        }
        else if (type === 'tork') {
            trades = [
                { costItem: 'packed_ice', costCount: 10, rewardItem: 'void_charm', rewardCount: 1 },
                { costItem: 'void_charm', costCount: 1, rewardItem: 'emerald', rewardCount: 15 },
                { costItem: 'emerald', costCount: 5, rewardItem: 'corrupted_2fa_block', rewardCount: 1 },
                { costItem: 'dirt', costCount: 32, rewardItem: 'hammer', rewardCount: 1 }
            ];
        }
        else if (type === 'turk') {
            trades = getTurkTrades();
        }

    const mob = {
        id: Math.random().toString(36).substr(2, 9),
        type: type,
        x: x, y: y, z: z,
        vx: 0, vy: 0, vz: 0,
        dim: dim,
        yaw: 0,
        isDead: false,
        lookAt: {x: 0, y: 0, z: 0},
        health: health,
        lastAttackTime: 0,
        lastDamageTime: 0,
        aiState: { mode: 'idle', target: null, timer: 0 }, 
        trades: trades,
        // Blaze Specific
        chargeTick: 0,
        isCharging: false,
        shotsFired: 0,
        shotTimer: 0,
        // Sulfur Cube Specific
        archetype: 'default',
        eatenBlock: null,
        explodeTimer: 0,
        inParty: false,
        ownerId: null,
        isAngry: false,
        crosshairLookTimer: 0,
        crosshairDodgeSign: 0,
        shootCooldown: 1.5 + Math.random() * 1.0,
        strafeDir: Math.random() < 0.5 ? 1 : -1,
        floweryEncounter: type === 'flowery'
    };
    if (type === 'parched') mob.health = 16;
    if (type === 'skeleton') mob.health = 20;
    protectImmortalPartyMob(mob);
    mobs.push(mob);
    return mob;
}

function getLightPowerAt(x, y, z, dim) {
    let maxLight = 0;
    let negativeDrain = 0;
    if (dim === 'overworld' && isExposedToSun(x, y, z, dim)) {
        const tr = (worldTime % DAY_DURATION) / DAY_DURATION;
        if (tr < 0.45 || tr > 0.95) maxLight = 15;
    }

    const bx = Math.round(x / BLOCK_SIZE) * BLOCK_SIZE;
    const by = Math.round(y / BLOCK_SIZE) * BLOCK_SIZE;
    const bz = Math.round(z / BLOCK_SIZE) * BLOCK_SIZE;
    const rad = 10 * BLOCK_SIZE;

    for (let sx = bx - rad; sx <= bx + rad; sx += BLOCK_SIZE) {
        for (let sy = by - rad; sy <= by + rad; sy += BLOCK_SIZE) {
            for (let sz = bz - rad; sz <= bz + rad; sz += BLOCK_SIZE) {
                const k = getKey(sx, sy, sz, dim);
                const b = worldBlocks.get(k);
                if (!b) continue;

                let emit = 0;
                const t = b.type;
                if (['glowstone', 'lantern', 'lava', 'network_block', 'portal', 'nether_portal', 'chest_desert_portal'].includes(t)) {
                    emit = 12;
                } else if (
                    b.state?.powered &&
                    (t.startsWith('redstone_lamp') || t === 'spotify_block' || t === 'jump_pad' || t === 'fluid_drainer' || t === 'physics_normalizer')
                ) {
                    emit = 12;
                } else if (t === 'redstone_torch') {
                    if (!b.state?.unlit) emit = 7;
                } else if (t === 'mysterious_statue') {
                    emit = b.state?.active ? 9 : 4;
                } else if ([
                    'redstone_block', 'magma', 'spawner', 'potent_sulfur',
                    'corrupted_2fa_block', '2fa_block', 'ice_shard', 'end_frame_filled',
                    'frozen_chest', 'wool_chest', 'deltarune_chest', 'radio_chest', 'mysterious_door', 'enchanting_table'
                ].includes(t)) {
                    emit = 7;
                } else if (
                    ['cyber_floor', 'cyber_wire', 'cyber_building', 'dark_tree_leaves', 'garden_cyan_water', 'flower_golden', 'flower_pale', 'jungle_charm'].includes(t) ||
                    ((t === 'redstone_wire' || t.startsWith('redstone_wire_')) && b.state?.power >= 4) ||
                    (t === 'lever' && b.state?.active) ||
                    (['auth_plate', 'kromer_toll', 'observer', 'void_sensor', 'corruption_sensor'].includes(t) && b.state?.active)
                ) {
                    emit = 4;
                }

                if (t === 'glitch_block') {
                    const dist = Math.hypot(sx - bx, sy - by, sz - bz) / BLOCK_SIZE;
                    const drain = 18 - dist;
                    if (drain > negativeDrain) negativeDrain = drain;
                } else if (emit > 0) {
                    const dist = Math.hypot(sx - bx, sy - by, sz - bz) / BLOCK_SIZE;
                    const pwr = emit - dist;
                    if (pwr > maxLight) maxLight = pwr;
                }
            }
        }
    }
    return maxLight - negativeDrain;
}

// --- HELPER: Check for Direct Sunlight (High sky check) ---
function isExposedToSun(x, y, z, dim) {
    const bx = Math.round(x / BLOCK_SIZE) * BLOCK_SIZE;
    const bz = Math.round(z / BLOCK_SIZE) * BLOCK_SIZE;
    // Start checking from just above the entity
    const startY = Math.round(y / BLOCK_SIZE) * BLOCK_SIZE + BLOCK_SIZE;
    
    // Check up to height 200 (arbitrary sky limit)
    for(let checkY = startY; checkY < 200; checkY += BLOCK_SIZE) {
        const k = getKey(bx, checkY, bz, dim);
        const block = worldBlocks.get(k);
        if (block && block.type !== 'air' && block.type !== 'barrier') {
             // Leaves usually block sunlight in MC logic, so we treat them as cover
            return false;
        }
    }
    return true;
}

function fail2FAServer(player) {
    player.in2FAFlow = false;
    player.totpSecret = null;
    
    // Kill auth zombies
    if (player.authZombies) {
        player.authZombies.forEach(zid => {
            const m = mobs.find(mob => mob.id === zid);
            if (m) {
                m.isDead = true;
                broadcast({ type: 'entity_update', mob: m });
            }
        });
    }
    
    // Respawn in previous world
    player.health = 20;
    player.dim = player.pre2FAPos.dim;
    player.x = 0; player.y = 60; player.z = 0;
    
    const client = getClientById(player.id);
    if (client) {
        client.send(JSON.stringify({ type: 'respawn', x: 0, y: 60, z: 0 }));
        client.send(JSON.stringify({ type: 'teleport', x: 0, y: 60, z: 0, dim: player.dim }));
        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '2FA FAILED: You have died or timed out.' }));
        client.send(JSON.stringify({ type: 'close_totp' }));
    }
}

function start2FAServer(player) {
    player.in2FAFlow = true;
    player.pre2FAPos = { x: player.x, y: player.y, z: player.z, dim: player.dim };
    
    // Give each player their own offset arena in the pocket dimension
    const arenaX = 1000 + (Array.from(players.values()).indexOf(player) * 100 * BLOCK_SIZE);
    const arenaY = 50 * BLOCK_SIZE;
    generate2FAArenaServer(arenaX, arenaY, 0);
    
    player.dim = 'pocket_2fa';
    player.x = arenaX; player.y = arenaY + BLOCK_SIZE; player.z = 0;
    player.vx = 0; player.vy = 0; player.vz = 0;
    
    player.authZombies = [];
    for(let i=0; i<3; i++) {
        const z = spawnMob('zombie', arenaX + (Math.random()-0.5)*10, arenaY + 5*BLOCK_SIZE, (Math.random()-0.5)*10, 'pocket_2fa');
        player.authZombies.push(z.id);
    }
    
    const client = getClientById(player.id);
    if (client) {
        client.send(JSON.stringify({ type: 'teleport', x: player.x, y: player.y, z: player.z, dim: player.dim }));
        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '2FA INITIALIZED: Defeat 3 Zombies to authenticate.' }));
    }
}

function checkHazardDamage(entity) {
    let feetY = entity.y;
    if (entity.username) feetY = entity.y - 10;

    const bx = Math.round(entity.x / BLOCK_SIZE) * BLOCK_SIZE;
    const by = Math.round(feetY / BLOCK_SIZE) * BLOCK_SIZE;
    const bz = Math.round(entity.z / BLOCK_SIZE) * BLOCK_SIZE;

    for (let ox = -1; ox <= 1; ox++) {
        for (let oy = -1; oy <= 1; oy++) {
            for (let oz = -1; oz <= 1; oz++) {
                const blockX = bx + ox * BLOCK_SIZE;
                const blockY = by + oy * BLOCK_SIZE;
                const blockZ = bz + oz * BLOCK_SIZE;
                const k = getKey(blockX, blockY, blockZ, entity.dim);
                const block = worldBlocks.get(k);

                if (block) {
                    const type = block.type;
                    if (type === 'magma' || type === 'cactus' || type === 'lava' || type === '2fa_block' || type === 'corrupted_2fa_block') {
                        const dx = Math.abs(entity.x - blockX);
                        const dz = Math.abs(entity.z - blockZ);
                        const dy = feetY - blockY;

                        let hit = false;
                        if (type === 'magma') {
                            if (dx < 4 && dz < 4 && dy > -2 && dy < 6) hit = true;
                        } else if (type === 'cactus' || type === 'lava' || type === '2fa_block' || type === 'corrupted_2fa_block') {
                            if (dx < 4 && dz < 4 && dy > -2 && dy < 6) hit = true;
                        }

                        if (hit) {
                            if (type === '2fa_block') {
                                if ((entity.type && entity.type.startsWith('void')) || entity.type === 'owca') {
                                    worldBlocks.set(k, { type: 'corrupted_2fa_block', state: {} });
                                    broadcast({ type: 'block_update', x: blockX, y: blockY, z: blockZ, blockType: 'corrupted_2fa_block', dim: entity.dim });
                                    createVoidExplosion(blockX, blockY, blockZ, entity.dim);
                                    if (entity.type === 'owca') {
                                        entity.health = 30; entity.x += 10000;
                                    } else {
                                        entity.isDead = true;
                                    }
                                    broadcast({ type: 'entity_update', mob: entity });
                                    return false; 
                                }
                                if (entity.username && !entity.in2FAFlow && !entity.authenticated) {
                                    start2FAServer(entity);
                                }
                                return false; // Does not deal standard damage
                            }
                            
                            if (type === 'corrupted_2fa_block') {
                                if (!entity.username) {
                                    entity.vy = 120; // Extreme Void Trampoline for mobs (players bounce client-side for zero latency)
                                    broadcast({ type: 'entity_update', mob: entity });
                                }
                                return false;
                            }

                            const now = performance.now();
                            if (now - (entity.lastDamageTime || 0) > 500) {
                                if (entity.type === 'spamton') {
                                    if (entity.battle && entity.battle.active && entity.battle.vulnerable) {
                                        applySpamtonBattleDamage(entity, 1);
                                        broadcast({ type: 'entity_update', mob: entity });
                                    }
                                    entity.lastDamageTime = now;
                                    return false;
                                }
                                entity.health--;
                                if (entity.health <= 0 && !entity.username) entity.isDead = true;
                                entity.lastDamageTime = now;
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

function createVoidExplosion(x, y, z, dim) {
    const damageRadius = 15;
    players.forEach(p => {
        if (p.dim !== dim || p.mode === 'creative') return;
        const dist = Math.hypot(p.x - x, p.y - y, p.z - z);
        if (dist < damageRadius) {
            const dmg = p.authenticated ? 3 : 15; // Auth players resist void energy
            p.health -= dmg;
            const client = getClientById(p.id);
            if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
            if (p.health <= 0) {
                if (p.in2FAFlow) fail2FAServer(p);
                else {
                    p.health = 20; p.x = 0; p.y = 60; p.z = 0;
                    if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                }
            }
        }
    });
    broadcast({ type: 'void_explosion', x, y, z, dim });
}

function createExplosion(x, y, z, dim, radius) {
    const damageRadius = radius * 2.5;
    
    players.forEach(p => {
        if (p.dim !== dim || p.mode === 'creative') return;
        const dist = Math.hypot(p.x - x, p.y - y, p.z - z);
        if (dist < damageRadius) {
            const dmg = Math.floor((1 - dist/damageRadius) * 20);
            if (dmg > 0) {
                p.health -= dmg;
                const client = getClientById(p.id);
                if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                if (p.health <= 0) {
                    if (p.in2FAFlow) fail2FAServer(p);
                    else {
                        p.health = 20;
                        p.x = 0; p.y = 60; p.z = 0;
                        if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                    }
                }
            }
        }
    });

    mobs.forEach(m => {
        if (m.dim !== dim || m.isDead || m.type === 'end_crystal') return;
        const dist = Math.hypot(m.x - x, m.y - y, m.z - z);
        if (dist < damageRadius) {
            const dmg = Math.floor((1 - dist/damageRadius) * 20);
            if (dmg > 0) {
                if (m.type === 'spamton') {
                    if (m.battle && m.battle.active && m.battle.vulnerable) {
                        applySpamtonBattleDamage(m, dmg);
                        broadcast({ type: 'entity_update', mob: m });
                    }
                    return;
                }
                m.health -= dmg;
                if (m.health <= 0) m.isDead = true;
                broadcast({ type: 'entity_update', mob: m });
            }
        }
    });

    const updates = [];
    const r = Math.ceil(radius);
    const centerBx = Math.round(x / BLOCK_SIZE) * BLOCK_SIZE;
    const centerBy = Math.round(y / BLOCK_SIZE) * BLOCK_SIZE;
    const centerBz = Math.round(z / BLOCK_SIZE) * BLOCK_SIZE;

    for (let bx = centerBx - r*BLOCK_SIZE; bx <= centerBx + r*BLOCK_SIZE; bx+=BLOCK_SIZE) {
        for (let by = centerBy - r*BLOCK_SIZE; by <= centerBy + r*BLOCK_SIZE; by+=BLOCK_SIZE) {
            for (let bz = centerBz - r*BLOCK_SIZE; bz <= centerBz + r*BLOCK_SIZE; bz+=BLOCK_SIZE) {
                const dist = Math.hypot(bx - x, by - y, bz - z);
                if (dist <= radius * BLOCK_SIZE) {
                    const k = getKey(bx, by, bz, dim);
                    const blockData = worldBlocks.get(k);
                    if (blockData && !UNBREAKABLE_BLOCKS.includes(blockData.type) && blockData.type !== 'air') {
                        worldBlocks.delete(k); 
                        updates.push({ x: bx, y: by, z: bz, type: 'air', dim: dim });
                    }
                }
            }
        }
    }

    if (updates.length > 0) {
        broadcast({ type: 'world_sync', modifications: updates });
    }
    if (dim === 'ch5_garden') checkChestDesertPortalLinksServer();
    broadcast({ type: 'explosion', x, y, z, dim });
}

function attemptLynxSpawning() {
    const count = mobs.filter(m => !m.isDead && m.type === 'lynx').length;
    if (count >= 1) return;
    
    if (Math.random() < 0.05) {
        const sx = 20000 + (Math.random()-0.5) * 40 * BLOCK_SIZE;
        const sz = 20000 + (Math.random()-0.5) * 40 * BLOCK_SIZE;
        const checkX = Math.round(sx/BLOCK_SIZE)*BLOCK_SIZE;
        const checkZ = Math.round(sz/BLOCK_SIZE)*BLOCK_SIZE;
        let spawnY = -1000;
        
        for(let y = 130 * BLOCK_SIZE; y > 115 * BLOCK_SIZE; y -= BLOCK_SIZE) {
            const b = worldBlocks.get(getKey(checkX,y,checkZ,'overworld'));
            if (b && b.type !== 'air' && b.type !== 'leaves' && b.type !== 'flower_pink' && b.type !== 'flower_white') { 
                spawnY = y + BLOCK_SIZE; break; 
            }
        }
        
        if (spawnY > 110 * BLOCK_SIZE) spawnMob('lynx', checkX, spawnY, checkZ, 'overworld');
    }
}

function attemptMercatorSpawning() {
    const count = mobs.filter(m => !m.isDead && m.type === 'mercator').length;
    if (count >= 4) return;
    
    if (Math.random() < 0.05) {
        const sx = 50000 + (Math.random()-0.5) * 100;
        const sz = 50000 + (Math.random()-0.5) * 100;
        const checkX = Math.round(sx/BLOCK_SIZE)*BLOCK_SIZE;
        const checkZ = Math.round(sz/BLOCK_SIZE)*BLOCK_SIZE;
        let spawnY = -1000;
        
        for(let y = 30 * BLOCK_SIZE; y > -10 * BLOCK_SIZE; y -= BLOCK_SIZE) {
            const b = worldBlocks.get(getKey(checkX,y,checkZ,'overworld'));
            if (b && b.type !== 'air' && b.type !== 'market_awning' && !b.type.includes('carpet')) { 
                spawnY = y + BLOCK_SIZE; break; 
            }
        }
        
        if (spawnY > -900) spawnMob('mercator', checkX, spawnY, checkZ, 'overworld');
    }
}

function attemptSulfurCubeSpawning() {
    const count = mobs.filter(m => !m.isDead && m.type === 'sulfur_cube').length;
    if (count >= 4) return;
    
    if (Math.random() < 0.05) {
        const sx = (Math.random()-0.5) * 20 * BLOCK_SIZE;
        const sz = (Math.random()-0.5) * 20 * BLOCK_SIZE;
        
        const checkX = Math.round(sx/BLOCK_SIZE)*BLOCK_SIZE;
        const checkZ = Math.round(sz/BLOCK_SIZE)*BLOCK_SIZE;
        let spawnY = -1000;
        
        for(let y = -95 * BLOCK_SIZE; y > -130 * BLOCK_SIZE; y -= BLOCK_SIZE) {
            const b = worldBlocks.get(getKey(checkX,y,checkZ,'overworld'));
            if (b && b.type !== 'air') { spawnY = y + BLOCK_SIZE; break; }
        }
        
        if (spawnY > -900) spawnMob('sulfur_cube', checkX, spawnY, checkZ, 'overworld');
    }
}

function attemptCaveMobSpawning() {
    // Limit to 5 cave zombies
    const caveZombies = mobs.filter(m => !m.isDead && m.type === 'zombie' && m.isCaveZombie).length;
    if (caveZombies >= 5) return;

    if (Math.random() < 0.05) {
        const activePlayers = Array.from(players.values()).filter(p => p.dim === 'overworld');
        if (activePlayers.length === 0) return;

        // Random position within the Abyss (radius ~15)
        const angle = Math.random() * Math.PI * 2;
        const dist = Math.random() * 15 * BLOCK_SIZE;
        const checkX = Math.round((Math.cos(angle) * dist) / BLOCK_SIZE) * BLOCK_SIZE;
        const checkZ = Math.round((Math.sin(angle) * dist) / BLOCK_SIZE) * BLOCK_SIZE;

        // Start scanning from a random depth in the cave
        const startY = -Math.random() * 75 * BLOCK_SIZE;
        let spawnY = -1000;

        for(let y = Math.round(startY / BLOCK_SIZE) * BLOCK_SIZE; y > -85 * BLOCK_SIZE; y -= BLOCK_SIZE) {
             const blockData = worldBlocks.get(getKey(checkX, y, checkZ, 'overworld'));
             if (blockData && blockData.type !== 'air' && blockData.type !== 'water' && blockData.type !== 'lava') {
                 spawnY = y + BLOCK_SIZE;
                 break;
             }
        }

        if (spawnY > -900) {
            if (getLightPowerAt(checkX, spawnY, checkZ, 'overworld') > 0) return;
            const newMob = spawnMob('zombie', checkX, spawnY, checkZ, 'overworld');
            newMob.naturalSpawn = true; // Tag for sunlight burning
            newMob.isCaveZombie = true; // Tag for spawn limit
        }
    }
}

function attemptVoidlingSpawning() {
    const activePlayers = Array.from(players.values());
    if (activePlayers.length === 0) return;
    const p = activePlayers[Math.floor(Math.random() * activePlayers.length)];
    
    const isMarket = p.x > 40000 && p.z > 40000;
    const count = mobs.filter(m => !m.isDead && m.type.startsWith('void')).length;
    const limit = isMarket ? 8 : 3;
    if (count >= limit) return;
    
    const timeRatio = (worldTime % DAY_DURATION) / DAY_DURATION;
    const isEnd = p.dim === 'the_end';
    const isDeepAbyss = p.y < -80 * BLOCK_SIZE;
    const isOverworldNight = p.dim === 'overworld' && (timeRatio > 0.45 && timeRatio < 0.95);

    if (!isEnd && !isDeepAbyss && !isOverworldNight) return;

    const spawnChance = isMarket ? 0.05 : 0.005;
    if (Math.random() < spawnChance) {
        const angle = Math.random() * Math.PI * 2;
        const dist = 20 * BLOCK_SIZE + Math.random() * 20 * BLOCK_SIZE;
        const checkX = Math.round((p.x + Math.cos(angle) * dist) / BLOCK_SIZE) * BLOCK_SIZE;
        const checkZ = Math.round((p.z + Math.sin(angle) * dist) / BLOCK_SIZE) * BLOCK_SIZE;

        let spawnY = p.y + 10 * BLOCK_SIZE;
        if (isMarket && Math.random() > 0.5) spawnY = 2 * BLOCK_SIZE; // Drop them under the roof
        if (getLightPowerAt(checkX, spawnY, checkZ, p.dim) > 0) return;

        const types = ['voidling', 'void_weaver', 'void_behemoth'];
        const type = types[Math.floor(Math.random() * types.length)];
        spawnMob(type, checkX, spawnY, checkZ, p.dim);
    }
}

function attemptNaturalMobSpawning() {
    const timeRatio = (worldTime % DAY_DURATION) / DAY_DURATION;
    
    const activePlayers = Array.from(players.values()).filter(p => p.dim === 'overworld');
    if (activePlayers.length === 0) return;
    const p = activePlayers[Math.floor(Math.random() * activePlayers.length)];
    
    const isTaiga = p.x < -600;
    if (timeRatio < 0.5 && !isTaiga) return;
    
    const naturalMobs = mobs.filter(m => !m.isDead && !m.isCaveZombie && m.type !== 'merchant' && m.type !== 'villager');
    const taigaMobs = naturalMobs.filter(m => m.x < -600).length;
    const regularMobs = naturalMobs.filter(m => m.x >= -600).length;

    if (isTaiga && taigaMobs >= 50) return;
    if (!isTaiga && regularMobs >= 50) return;

    if (Math.random() < 0.05) {
        
        const angle = Math.random() * Math.PI * 2;
        const dist = 15 * BLOCK_SIZE + Math.random() * 15 * BLOCK_SIZE;
        const sx = p.x + Math.cos(angle) * dist;
        const sz = p.z + Math.sin(angle) * dist;

        let spawnY = -1000;
        const checkX = Math.round(sx / BLOCK_SIZE) * BLOCK_SIZE;
        const checkZ = Math.round(sz / BLOCK_SIZE) * BLOCK_SIZE;
        const isMarket = checkX > 40000 && checkZ > 40000;

        for(let y=30 * BLOCK_SIZE; y > -90 * BLOCK_SIZE; y-=BLOCK_SIZE) {
             const blockData = worldBlocks.get(getKey(checkX, y, checkZ, 'overworld'));
             if (blockData && blockData.type !== 'air') {
                 if (isMarket && (blockData.type === 'stick_roof' || blockData.type === 'market_awning') && Math.random() > 0.3) {
                     continue; // 70% chance to pierce through roof to spawn inside market
                 }
                 spawnY = y + BLOCK_SIZE;
                 break;
             }
        }

        if (spawnY > -900) {
            if (checkX > 40000 && checkZ > 40000 && Math.random() > 0.2) return; // Reduce market zombies
            if (getLightPowerAt(checkX, spawnY, checkZ, 'overworld') > 0) return;

            const roll = Math.random();
            const spawnType = roll < 0.10 ? 'skeleton' : (roll < 0.30 ? 'diddy' : 'zombie');
            const newMob = spawnMob(spawnType, checkX, spawnY, checkZ, 'overworld');
            newMob.naturalSpawn = true;
        }
    }
}

// --- SERVER-SIDE VILLAGER AI ---
function updateVillagerAI(mob, delta, timeRatio) {
    // Chest Desert Villager AI (persistent daylight wandering)
    if (mob.type === 'villager' && mob.dim === 'ch5_garden') {
        if (mob.tradingWith) {
            mob.vx = 0; mob.vz = 0;
            const p = players.get(mob.tradingWith);
            if (p) mob.yaw = Math.atan2(p.x - mob.x, p.z - mob.z);
            return;
        }
        if (!mob.aiState) mob.aiState = { mode: 'wandering', target: null, timer: 0 };
        mob.aiState.timer -= delta;
        if (mob.aiState.timer <= 0) {
            mob.aiState.timer = 4 + Math.random() * 8;
            mob.aiState.target = {
                x: Math.max(444 * BLOCK_SIZE, Math.min(518 * BLOCK_SIZE, mob.x + (Math.random() - 0.5) * 60)),
                z: Math.max(-38 * BLOCK_SIZE, Math.min(38 * BLOCK_SIZE, mob.z + (Math.random() - 0.5) * 60))
            };
        }
        if (mob.aiState.target) {
            const dx = mob.aiState.target.x - mob.x, dz = mob.aiState.target.z - mob.z;
            const dist = Math.hypot(dx, dz);
            if (dist > 3) {
                mob.vx = (dx / dist) * 12; mob.vz = (dz / dist) * 12;
                mob.yaw = Math.atan2(dx, dz);
                mob.lookAt = { x: mob.aiState.target.x, y: mob.y, z: mob.aiState.target.z };
                const lookX = mob.x + (dx / dist) * 3;
                const lookZ = mob.z + (dz / dist) * 3;
                const wallBlock = worldBlocks.get(getKey(Math.round(lookX / BLOCK_SIZE) * BLOCK_SIZE, Math.round(mob.y / BLOCK_SIZE) * BLOCK_SIZE, Math.round(lookZ / BLOCK_SIZE) * BLOCK_SIZE, mob.dim));
                if (wallBlock && wallBlock.type !== 'air' && wallBlock.type !== 'dead_bush' && !DOOR_TYPES.has(wallBlock.type) && mob.vy === 0) {
                    mob.vy = 25;
                }
            } else {
                mob.vx = 0; mob.vz = 0;
            }
        }
        return;
    }

    // Only AI for villagers/mercators in overworld
    if ((mob.type !== 'villager' && mob.type !== 'mercator') || mob.dim !== 'overworld') return;

    // --- MERCATOR SPECIFIC AI ---
    if (mob.type === 'mercator') {
        if (mob.tradingWith) {
            mob.vx = 0; mob.vz = 0;
            const p = players.get(mob.tradingWith);
            if (p) mob.yaw = Math.atan2(p.x - mob.x, p.z - mob.z);
            return;
        }
        if (!mob.aiState) mob.aiState = { mode: 'wandering', target: null, timer: 0 };
        mob.aiState.timer -= delta;
        if (mob.aiState.timer <= 0) {
            mob.aiState.timer = 5 + Math.random() * 10;
            mob.aiState.target = { x: 50000 + (Math.random() - 0.5) * 100, z: 50000 + (Math.random() - 0.5) * 100 };
        }
        if (mob.aiState.target) {
            const dx = mob.aiState.target.x - mob.x; const dz = mob.aiState.target.z - mob.z;
            const dist = Math.hypot(dx, dz);
            if (dist > 3) {
                mob.vx = (dx / dist) * 12; mob.vz = (dz / dist) * 12;
                mob.yaw = Math.atan2(dx, dz);
                
                // Simple Auto Jump for Mercators
                const lookX = mob.x + (dx/dist) * 3;
                const lookZ = mob.z + (dz/dist) * 3;
                const bx = Math.round(lookX / BLOCK_SIZE) * BLOCK_SIZE;
                const by = Math.round(mob.y / BLOCK_SIZE) * BLOCK_SIZE;
                const bz = Math.round(lookZ / BLOCK_SIZE) * BLOCK_SIZE;
                const wallBlock = worldBlocks.get(getKey(bx, by, bz, mob.dim));
                if (wallBlock && wallBlock.type !== 'air' && !wallBlock.type.includes('door') && mob.vy === 0) {
                    mob.vy = 25;
                }
            } else { mob.vx = 0; mob.vz = 0; }
        }
        return;
    }

    // --- NEW: TRADING FREEZE ---
    if (mob.tradingWith) {
        mob.vx = 0;
        mob.vz = 0;
        // Optionally turn to face player (requires knowing player position)
        const p = players.get(mob.tradingWith);
        if (p) {
            const dx = p.x - mob.x;
            const dz = p.z - mob.z;
            mob.yaw = Math.atan2(dx, dz);
        }
        return;
    }

    if (!mob.aiState) mob.aiState = { mode: 'idle', target: null, timer: 0 };
    mob.aiState.timer -= delta;

    // FIX: Extend night time to 0.99 so they stay in while zombies burn (0.95+)
    const isNight = timeRatio > 0.45 && timeRatio < 0.99;

    // 1. DECISION MAKING
    if (isNight && mob.aiState.mode !== 'sleeping') {
        mob.aiState.mode = 'sleeping';
        if (villagePOIs.length > 0) {
            const houses = villagePOIs.filter(p => p.type === 'house');
            if (houses.length > 0) {
                mob.aiState.target = houses[Math.floor(Math.random() * houses.length)];
            }
        }
    } 
    else if (!isNight && mob.aiState.mode === 'sleeping') {
        mob.aiState.mode = 'idle';
        mob.aiState.timer = 0; 
    }

    if (!isNight && mob.aiState.timer <= 0) {
        mob.aiState.timer = 5 + Math.random() * 15; 
        const roll = Math.random();
        if (roll < 0.6) {
            mob.aiState.mode = 'farming';
            const farms = villagePOIs.filter(p => p.type === 'farm');
            if (farms.length > 0) mob.aiState.target = farms[Math.floor(Math.random() * farms.length)];
        } else {
            mob.aiState.mode = 'wandering';
            const targetX = 300 * BLOCK_SIZE + (Math.random() - 0.5) * 100; 
            const targetZ = 0 + (Math.random() - 0.5) * 100;
            mob.aiState.target = { x: targetX, z: targetZ };
        }
    }

    // 2. MOVEMENT
    if (mob.aiState.target) {
        // Use mesh position for client, raw x/z for server
        const currentX = mob.x !== undefined ? mob.x : mob.mesh.position.x;
        const currentZ = mob.z !== undefined ? mob.z : mob.mesh.position.z;
        const currentY = mob.y !== undefined ? mob.y : mob.mesh.position.y;
        
        const tx = mob.aiState.target.x;
        const tz = mob.aiState.target.z;
        const dx = tx - currentX;
        const dz = tz - currentZ;
        const dist = Math.sqrt(dx*dx + dz*dz);

        if (dist > 3) { 
            const speed = 15;
            // Update velocity
            if (mob.vx !== undefined) {
                // Server object
                mob.vx = (dx / dist) * speed;
                mob.vz = (dz / dist) * speed;
                mob.yaw = Math.atan2(dx, dz);
            } else {
                // Client object
                mob.velocity.x = (dx / dist) * speed;
                mob.velocity.z = (dz / dist) * speed;
                mob.mesh.lookAt(tx, currentY, tz);
            }

            // --- JUMP / COLLISION LOGIC ---
            const lookX = currentX + (dx/dist) * 3;
            const lookZ = currentZ + (dz/dist) * 3;
            const bx = Math.round(lookX / BLOCK_SIZE) * BLOCK_SIZE;
            const by = Math.round(currentY / BLOCK_SIZE) * BLOCK_SIZE;
            const bz = Math.round(lookZ / BLOCK_SIZE) * BLOCK_SIZE;
            
            // 1. Cactus Check (Body Level)
            const wallKey = getKey(bx, by, bz, mob.dim);
            const wallBlock = worldBlocks.get(wallKey);
            if (wallBlock && wallBlock.type === 'cactus') {
                mob.vx *= -1; mob.vz *= -1; mob.aiState.timer = 0; return;
            }

            // 2. Void/Cliff Check (Feet Level)
            let hasFloor = false;
            for (let y = by - BLOCK_SIZE; y > -601; y -= BLOCK_SIZE) {
                const floorKey = getKey(bx, y, bz, mob.dim);
                const floorBlock = worldBlocks.get(floorKey);
                if (floorBlock && floorBlock.type !== 'air') {
                    hasFloor = true;
                }
            }
            if (!hasFloor) {
                mob.vx = 0; mob.vz = 0; mob.aiState.timer = 0; return;
            }

            // 3. Auto Jump (WITH ROOF GLITCH FIX)
            // If we are sleeping and hit a house wall (sand/stone/wood), DO NOT JUMP.
            // This forces them to slide along the wall until they find the door.
            const isHouseBlock = wallBlock && (wallBlock.type === 'sand' || wallBlock.type === 'wood');
            const preventJump = mob.aiState.mode === 'sleeping' && isHouseBlock;

            if (wallBlock && wallBlock.type !== 'air' && wallBlock.type !== 'crop' && !wallBlock.type.includes('door')) {
                 if (!preventJump) {
                     // Server vs Client Velocity
                     if (mob.vy !== undefined && mob.vy === 0) mob.vy = 25;
                     if (mob.velocity && mob.velocity.y === 0) mob.velocity.y = 25;
                 }
            }

        } else {
            // Arrived
            if (mob.vx !== undefined) { mob.vx = 0; mob.vz = 0; }
            else { mob.velocity.x = 0; mob.velocity.z = 0; }
            
            if (mob.aiState.mode === 'farming') {
                if(mob.yaw !== undefined) mob.yaw += delta * 2;
                else mob.mesh.rotation.y += delta * 2;
            }
        }
    }
}

// --- HELPER: Check if a location is "Indoors" (Has a solid block above it) ---
function isLocationIndoors(x, y, z, dim) {
    const bx = Math.round(x / BLOCK_SIZE) * BLOCK_SIZE;
    const bz = Math.round(z / BLOCK_SIZE) * BLOCK_SIZE;
    const startY = Math.round(y / BLOCK_SIZE) * BLOCK_SIZE;

    // Scan 5 blocks up. If we hit a solid block (stone, wood, etc), it's a house/cave.
    // We ignore leaves so they still attack under trees.
    for(let i = 1; i <= 5; i++) {
        const checkY = startY + (i * BLOCK_SIZE);
        const k = getKey(bx, checkY, bz, dim);
        const block = worldBlocks.get(k);
        if (block && block.type !== 'air' && block.type !== 'leaves' && block.type !== 'barrier') {
            return true; // Found a roof
        }
    }
    return false;
}

function updateMobs(delta) {
    updateCh5PavilionAmbushServer();
    const prevTimeRatio = (worldTime % DAY_DURATION) / DAY_DURATION;
    worldTime += delta;
    updateVoidDimensionServer(delta, Array.from(players.values()));
    if (worldTime >= DAY_DURATION) worldTime = 0;
    const timeRatio = (worldTime % DAY_DURATION) / DAY_DURATION;

    if (prevTimeRatio > 0.95 && timeRatio < 0.05) {
        let hasDoor = false;
        const grownCrops = [];
        const adjWaterOffsets = [
            [BLOCK_SIZE, 0, 0], [-BLOCK_SIZE, 0, 0],
            [0, 0, BLOCK_SIZE], [0, 0, -BLOCK_SIZE],
            [0, -BLOCK_SIZE, 0]
        ];

        worldBlocks.forEach((b, k) => {
            if (!hasDoor && DOOR_TYPES.has(b.type)) {
                const parts = k.split(',');
                const dist = Math.hypot(parseInt(parts[0]) - 300, parseInt(parts[2]) - 0);
                if (dist < 200) hasDoor = true;
            }
            if (b.type === 'crop_seed' && k.endsWith(',overworld')) {
                const parts = k.split(',');
                const cx = parseInt(parts[0]), cy = parseInt(parts[1]), cz = parseInt(parts[2]);
                const dirtY = cy - BLOCK_SIZE;
                const below = worldBlocks.get(getKey(cx, dirtY, cz, 'overworld'));
                if (below && below.type === 'dirt') {
                    const hasAdjWater = adjWaterOffsets.some(([ox, oy, oz]) => {
                        const nb = worldBlocks.get(getKey(cx + ox, dirtY + oy, cz + oz, 'overworld'));
                        return nb && (nb.type === 'water' || nb.type === 'garden_cyan_water');
                    });
                    if (hasAdjWater) {
                        grownCrops.push({ key: k, x: cx, y: cy, z: cz });
                    }
                }
            }
        });

        if (grownCrops.length > 0) {
            const cropMods = [];
            for (const g of grownCrops) {
                worldBlocks.set(g.key, { type: 'crop', state: {} });
                cropMods.push({ x: g.x, y: g.y, z: g.z, type: 'crop', dim: 'overworld', state: {} });
            }
            broadcast({ type: 'world_sync', modifications: cropMods });
        }
        
        if (hasDoor && global.villageInitialCap) {
            const vCount = mobs.filter(m => m.type === 'villager' && !m.isDead && m.dim === 'overworld').length;
            const toSpawn = global.villageInitialCap - vCount;
            for (let i = 0; i < toSpawn; i++) {
                spawnMob('villager', 300 + (Math.random()-0.5)*100, 10, (Math.random()-0.5)*100, 'overworld');
            }
        }
    }

    attemptNaturalMobSpawning();

    const activePlayers = Array.from(players.values());
    const survivalPlayers = activePlayers.filter(p => p.mode === 'survival' && p.health > 0);
    const aliveMobs = mobs.filter(m => !m.isDead);

    // Brittle block stepping check (players & grounded mobs shatter Brittle blocks)
    const checkBrittleStepServer = (ex, feetY, ez, dim) => {
        const bx = Math.round(ex / BLOCK_SIZE) * BLOCK_SIZE;
        const bz = Math.round(ez / BLOCK_SIZE) * BLOCK_SIZE;
        if (Math.abs(ex - bx) > BLOCK_SIZE * 0.55 || Math.abs(ez - bz) > BLOCK_SIZE * 0.55) return;
        const candYs = [
            Math.round((feetY - BLOCK_SIZE * 0.5) / BLOCK_SIZE) * BLOCK_SIZE,
            Math.round((feetY - BLOCK_SIZE) / BLOCK_SIZE) * BLOCK_SIZE
        ];
        for (const by of candYs) {
            if (feetY < by + 1.0 || feetY > by + BLOCK_SIZE + 1.2) continue;
            const k = getKey(bx, by, bz, dim);
            const blk = worldBlocks.get(k);
            if (blk && getItemEnchantsServer(blk.type).brittle > 0) {
                worldBlocks.delete(k);
                redstoneRegistry.delete(k);
                broadcast({ type: 'block_update', x: bx, y: by, z: bz, blockType: 'air', dim });
                broadcast({ type: 'brittle_break', x: bx, y: by, z: bz, dim });
                triggerObservers(bx, by, bz, dim);
                scheduleRedstoneUpdate(dim);
                wakeNeighbors(bx, by, bz, dim);
                return;
            }
        }
    };
    activePlayers.forEach(p => {
        if (p.health > 0) checkBrittleStepServer(p.x, p.y - 10, p.z, p.dim);
    });
    aliveMobs.forEach(m => {
        if (m.type !== 'end_crystal' && m.type !== 'blaze') {
            checkBrittleStepServer(m.x, m.y, m.z, m.dim);
        }
    });

    // ... (Player hazard check code) ...
    activePlayers.forEach(p => {
        if (p.mode === 'survival') {
            if (checkHazardDamage(p)) {
                const client = getClientById(p.id);
                if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                if (p.health <= 0) {
                    if (p.in2FAFlow) fail2FAServer(p);
                    else {
                        p.health = 20;
                        p.x=0; p.y=60; p.z=0;
                        if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                    }
                }
            }
        }
    });

    // Update Projectiles (with substepped parabolic trajectory for arrows)
    let pendingMercatorRoomReset = false;
    for (let i = projectiles.length - 1; i >= 0; i--) {
        const p = projectiles[i];
        if (!p) continue;
        p.life -= delta;
        const isArrow = p.type === 'arrow';
        const steps = isArrow ? Math.max(1, Math.min(6, Math.ceil((Math.hypot(p.vx, p.vy, p.vz) * delta) / 2.2))) : 1;
        const subDt = delta / steps;
        let hit = false;

        for (let s = 0; s < steps && !hit; s++) {
            if (isArrow) p.vy -= ARROW_GRAVITY * subDt;
            p.x += p.vx * subDt;
            p.y += p.vy * subDt;
            p.z += p.vz * subDt;

            // 1. Block Collision
            const bx = Math.round(p.x / 5) * 5;
            const by = Math.round(p.y / 5) * 5;
            const bz = Math.round(p.z / 5) * 5;
            const b = worldBlocks.get(getKey(bx, by, bz, p.dim));
            if (b && b.type !== 'air' && !isFluidBlockType(b.type) && b.type !== 'crop' && b.type !== 'crop_seed' && b.type !== 'dead_bush' && b.type !== 'jungle_charm' && !b.type.startsWith('flower_')) {
                hit = true;
                if (b.type === 'target_block') {
                    b.state = b.state || {};
                    b.state.active = true;
                    b.state.timer = 1.5;
                    broadcast({ type: 'block_state_update', x: bx, y: by, z: bz, state: b.state, dim: p.dim });
                    scheduleRedstoneUpdate(p.dim);
                }
                if (isArrow) {
                    broadcast({ type: 'arrow_impact', x: p.x, y: p.y, z: p.z, dim: p.dim });
                }
                break;
            }

            // 2. Player Collision (skip shooter so players never hit themselves)
            for (const pl of survivalPlayers) {
                if (pl.dim !== p.dim) continue;
                if (p.ownerType === 'player' && pl.id === p.ownerId) continue;
                const centerY = isArrow ? (pl.y - 4.5) : Math.max(pl.y - 8.5, Math.min(pl.y + 3.0, p.y));
                const dist = Math.hypot(p.x - pl.x, p.y - centerY, p.z - pl.z);
                if (dist < (isArrow ? 4.2 : 4)) {
                    hit = true;
                    const dmg = isArrow ? (p.damage || 4) : (p.damage || 5);
                    if (!damagePlayerInBattle(pl, dmg)) {
                        pl.health -= dmg;
                        const client = getClientById(pl.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'damage', health: pl.health }));
                            if (isArrow) {
                                const hLen = Math.max(0.01, Math.hypot(p.vx, p.vz));
                                const punchLvl = p.punch || 0;
                                const kbH = 55 + punchLvl * 45;
                                const kbV = 35 + punchLvl * 10;
                                client.send(JSON.stringify({ type: 'knockback', vx: (p.vx / hLen) * kbH, vy: kbV, vz: (p.vz / hLen) * kbH }));
                                if (p.effect === 'weakness') {
                                    pl.weaknessTimer = 10;
                                    client.send(JSON.stringify({ type: 'status_sync', weaknessTimer: pl.weaknessTimer }));
                                }
                            }
                        }
                        if (pl.health <= 0) {
                            const diedInMercatorRoom = p.isMercatorAmbush || isPlayerInsideCh5MercatorRoom(pl, 2);
                            if (pl.in2FAFlow) {
                                fail2FAServer(pl);
                            } else if (diedInMercatorRoom) {
                                const rp = getCh5MercatorDeathRespawnPos(pl);
                                pl.health = 20; pl.x = rp.x; pl.y = rp.y; pl.z = rp.z;
                                ch5MercatorRoomState.trackedPlayers.delete(pl.id);
                                if (client) client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                                pendingMercatorRoomReset = true;
                            } else if (pl.dim === 'ch5_garden') {
                                const rp = getCh5RespawnPos(pl);
                                pl.health = 20; pl.x = rp.x; pl.y = rp.y; pl.z = rp.z;
                                if (client) client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                            } else {
                                pl.health = 20; pl.x = 0; pl.y = 60; pl.z = 0;
                                if (client) client.send(JSON.stringify({ type: 'respawn', x: 0, y: 60, z: 0 }));
                            }
                        }
                    }
                    if (isArrow) broadcast({ type: 'arrow_impact', x: p.x, y: p.y, z: p.z, dim: p.dim });
                    break;
                }
            }
            if (hit) break;

            // 3. Mob Collision (Dispenser, Player-fired, or Mob-fired Arrows)
            if (p.ownerId === 'dispenser' || isArrow) {
                const shooterPlayer = p.ownerType === 'player' ? players.get(p.ownerId) : null;
                for (const m of aliveMobs) {
                    if (m.isDead || m.dim !== p.dim) continue;
                    if (m.id === p.ownerId) continue;
                    const dist = Math.hypot(p.x - m.x, p.y - (m.y + 3.2), p.z - m.z);
                    if (dist < 4.6) {
                        hit = true;
                        const dmg = isArrow ? (p.damage || 4) : 5;
                        if (m.type === 'end_crystal') {
                            m.isDead = true;
                            broadcast({ type: 'entity_update', mob: m });
                            createExplosion(m.x, m.y, m.z, m.dim, 6);
                        } else if (m.type === 'flowery') {
                            if (m.isColosseumFlowery && m.battle && m.battle.active && m.battle.vulnerable) {
                                m.health -= dmg;
                                if (!m.battle.bravelyHeartAnnounced && m.health < 1) m.health = 1;
                                if (m.health <= 0) { m.isDead = true; endDeltaruneBattle(m); }
                                broadcast({ type: 'entity_update', mob: m });
                            } else if (!m.isColosseumFlowery && !ch5GardenCutsceneState.introStarted) {
                                triggerFloweryIntroServer(m);
                            }
                        } else if (m.type === 'spamton') {
                            if (m.battle && m.battle.active && m.battle.vulnerable) {
                                applySpamtonBattleDamage(m, dmg);
                                broadcast({ type: 'entity_update', mob: m });
                            }
                        } else if (m.type === 'mercator' && m.isCh5BossMercator) {
                            if (m.battle && m.battle.active && m.battle.vulnerable) {
                                m.health -= dmg;
                                if (m.health <= 0) { m.isDead = true; endDeltaruneBattle(m); }
                                broadcast({ type: 'entity_update', mob: m });
                            }
                        } else if (m.type === 'floradinn' && m.isPeaceful) {
                            // Peaceful Floradinns ignore damage
                        } else if ((m.type === 'lancer' || m.type === 'floradinn' || (m.battle && m.battle.active)) && (!m.battle || !m.battle.active || !m.battle.vulnerable)) {
                            if (shooterPlayer && (!m.battle || !m.battle.active)) startDeltaruneBattle(m, shooterPlayer);
                        } else if (m.type === 'sulfur_cube') {
                            const hLen = Math.max(0.01, Math.hypot(p.vx, p.vz));
                            m.vy = 45; m.vx = (p.vx / hLen) * 90; m.vz = (p.vz / hLen) * 90;
                            broadcast({ type: 'entity_update', mob: m });
                        } else {
                            m.health -= dmg;
                            if (isArrow) {
                                const hLen = Math.max(0.01, Math.hypot(p.vx, p.vz));
                                const punchLvl = p.punch || 0;
                                const kbH = 35 + punchLvl * 45;
                                m.vx += (p.vx / hLen) * kbH;
                                m.vz += (p.vz / hLen) * kbH;
                                m.vy = Math.max(m.vy, 18 + punchLvl * 12);
                            }
                            if (shooterPlayer && m.type === 'pigman') {
                                m.aiState.mode = 'aggressive';
                                m.aiState.targetId = shooterPlayer.id;
                            }
                            if (shooterPlayer && m.type === 'flower_chicken' && m.health > 0) {
                                if (!m.aiState) m.aiState = { mode: 'angry', target: null, timer: 0 };
                                if (!m.isAngry) {
                                    m.aiState.orbitAngle = Math.atan2(m.z - shooterPlayer.z, m.x - shooterPlayer.x);
                                    m.aiState.dashTimer = 1.6 + Math.random() * 1.2;
                                    m.aiState.dashing = false;
                                }
                                m.isAngry = true;
                                m.aiState.mode = 'angry';
                                m.aiState.targetId = shooterPlayer.id;
                            }
                            if (m.health <= 0) {
                                m.isDead = true;
                                if (!m._dropsGranted && shooterPlayer) {
                                    m._dropsGranted = true;
                                    grantMobKillDropsServer(m, shooterPlayer);
                                }
                                if (m.battle && m.battle.active) endDeltaruneBattle(m);
                            }
                            broadcast({ type: 'entity_update', mob: m });
                        }
                        if (isArrow) broadcast({ type: 'arrow_impact', x: p.x, y: p.y, z: p.z, dim: p.dim });
                        break;
                    }
                }
            }
        }

        if (hit || p.life <= 0 || p.y < -600) {
            const idx = projectiles.indexOf(p);
            if (idx !== -1) projectiles.splice(idx, 1);
        }
    }
    if (pendingMercatorRoomReset) {
        resetCh5MercatorRoomServer();
    }

    aliveMobs.forEach(mob => {
        if (mob.type === 'end_crystal') return;

        if (mob.type === 'scc') {
            mob.vx = 0; mob.vy = 0; mob.vz = 0;
            return;
        }

        if (mob.type === 'skeleton' || mob.type === 'parched') {
            const isParched = mob.type === 'parched';
            // Skeletons burn in Overworld daylight (outside Taiga); Parched are desert-adapted & immune to sunlight
            const isOverworldDay = mob.dim === 'overworld' && mob.x >= -600 && (timeRatio < 0.45 || timeRatio > 0.95);
            if (!isParched && isOverworldDay) {
                let skyBlocked = false;
                const bx = Math.round(mob.x / 5) * 5, bz = Math.round(mob.z / 5) * 5;
                for (let sy = Math.floor(mob.y / 5) * 5 + 10; sy <= Math.floor(mob.y / 5) * 5 + 100; sy += 5) {
                    const sb = worldBlocks.get(getKey(bx, sy, bz, mob.dim));
                    if (sb && sb.type !== 'air' && !isFluidBlockType(sb.type)) { skyBlocked = true; break; }
                }
                if (!skyBlocked) {
                    mob.sunBurnTimer = (mob.sunBurnTimer || 0) + delta;
                    if (mob.sunBurnTimer >= 0.75) {
                        mob.sunBurnTimer = 0;
                        mob.health -= 2;
                        if (mob.health <= 0) mob.isDead = true;
                        broadcast({ type: 'entity_update', mob });
                        if (mob.isDead) return;
                    }
                }
            }

            let targetP = null, minD = 95;
            for (const sp of survivalPlayers) {
                if (sp.dim !== mob.dim || sp.health <= 0) continue;
                const d = Math.hypot(sp.x - mob.x, sp.z - mob.z);
                if (d < minD) { minD = d; targetP = sp; }
            }

            mob.shootCooldown = (mob.shootCooldown ?? 1.8) - delta;
            if (targetP) {
                mob.lookAt = { x: targetP.x, y: mob.y, z: targetP.z };
                const dx = targetP.x - mob.x, dz = targetP.z - mob.z;
                const dist = Math.max(0.01, Math.hypot(dx, dz));
                const dirX = dx / dist, dirZ = dz / dist;

                if (Math.random() < 0.015) mob.strafeDir = -(mob.strafeDir || 1);
                const preferredMin = 30, preferredMax = 58;
                const walkSpeed = isParched ? 13 : 15;
                if (dist > preferredMax) {
                    mob.vx = dirX * walkSpeed;
                    mob.vz = dirZ * walkSpeed;
                } else if (dist < preferredMin) {
                    mob.vx = (-dirX * 0.75 + (-dirZ) * (mob.strafeDir || 1) * 0.65) * walkSpeed;
                    mob.vz = (-dirZ * 0.75 + dirX * (mob.strafeDir || 1) * 0.65) * walkSpeed;
                } else {
                    // Strafe while drawing bow
                    mob.vx = (-dirZ) * (mob.strafeDir || 1) * (walkSpeed * 0.65);
                    mob.vz = dirX * (mob.strafeDir || 1) * (walkSpeed * 0.65);
                }

                if (dist < 85 && mob.shootCooldown <= 0) {
                    mob.shootCooldown = isParched ? (2.6 + Math.random() * 0.7) : (1.85 + Math.random() * 0.6);
                    fireMobParabolicArrowServer(mob, targetP.x, targetP.y - 3.5, targetP.z, isParched ? 105 : 112, isParched ? 'weakness' : null);
                }
            } else {
                mob.aiState = mob.aiState || { timer: 0, target: null };
                mob.aiState.timer = (mob.aiState.timer || 0) - delta;
                if (mob.aiState.timer <= 0) {
                    mob.aiState.timer = 2.5 + Math.random() * 3.5;
                    if (Math.random() < 0.35) mob.aiState.target = null;
                    else {
                        const a = Math.random() * Math.PI * 2, r = 12 + Math.random() * 20;
                        mob.aiState.target = { x: mob.x + Math.cos(a) * r, z: mob.z + Math.sin(a) * r };
                    }
                }
                if (mob.aiState.target) {
                    const dx = mob.aiState.target.x - mob.x, dz = mob.aiState.target.z - mob.z;
                    const d = Math.hypot(dx, dz);
                    if (d > 2) {
                        mob.vx = (dx / d) * 10; mob.vz = (dz / d) * 10;
                        mob.lookAt = { x: mob.aiState.target.x, y: mob.y, z: mob.aiState.target.z };
                    } else { mob.aiState.target = null; mob.vx *= 0.8; mob.vz *= 0.8; }
                } else {
                    mob.vx *= 0.82; mob.vz *= 0.82;
                }
            }

            // Gravity & step-up collision
            mob.vy -= 9.8 * 50 * delta;
            const spd = Math.hypot(mob.vx, mob.vz);
            if (spd > 1 && mob.vy === 0) {
                const probeX = Math.round((mob.x + (mob.vx / spd) * 4) / 5) * 5;
                const probeZ = Math.round((mob.z + (mob.vz / spd) * 4) / 5) * 5;
                const probeY = Math.round(mob.y / 5) * 5;
                const wall = worldBlocks.get(getKey(probeX, probeY, probeZ, mob.dim));
                if (wall && wall.type !== 'air' && !isFluidBlockType(wall.type) && wall.type !== 'crop' && wall.type !== 'crop_seed') {
                    mob.vy = 28;
                }
            }
            mob.x += mob.vx * delta;
            mob.y += mob.vy * delta;
            mob.z += mob.vz * delta;

            let groundY = -1000;
            const gbx = Math.round(mob.x / 5) * 5, gbz = Math.round(mob.z / 5) * 5;
            for (let gy = Math.floor(mob.y / 5) * 5 + 5; gy > Math.floor(mob.y / 5) * 5 - 25; gy -= 5) {
                const gb = worldBlocks.get(getKey(gbx, gy, gbz, mob.dim));
                if (gb && gb.type !== 'air' && !isFluidBlockType(gb.type) && gb.type !== 'crop' && gb.type !== 'crop_seed' && !gb.type.startsWith('flower_')) {
                    groundY = gy + 5; break;
                }
                if (gy == 0 && mob.dim == "the_void") {
                    groundY = gy + 5; break;
                }
            }
            if (mob.y < groundY) { mob.y = groundY; mob.vy = 0; }
            if (mob.y < -600) mob.isDead = true;
            return;
        }

        if (mob.type === 'spamton') {
            if (!mob.battle || !mob.battle.active) {
                mob.vx = 0; mob.vy = 0; mob.vz = 0;
                let closestP = null, minD = 999;
                activePlayers.forEach(p => {
                    if (p.dim === mob.dim) {
                        const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                        if (d < minD) { minD = d; closestP = p; }
                    }
                });
                if (closestP) {
                    mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                }
                return;
            }
        }

        if (mob.type === 'mercator' && mob.isCh5BossMercator) {
            if (!mob.battle || !mob.battle.active) {
                mob.vx = 0; mob.vy = 0; mob.vz = 0;
                let closestP = null, minD = 999;
                activePlayers.forEach(p => {
                    if (p.dim === mob.dim) {
                        const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                        if (d < minD) { minD = d; closestP = p; }
                    }
                });
                if (closestP) {
                    mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                }
                return;
            }
        }

        if (mob.type === 'flowery') {
            if (!mob.battle || !mob.battle.active) {
                mob.vx = 0; mob.vy = 0; mob.vz = 0;
                let closestP = null, minD = 999;
                activePlayers.forEach(p => {
                    if (p.dim === mob.dim) {
                        const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                        if (d < minD) { minD = d; closestP = p; }
                        if (mob.isColosseumFlowery) {
                            if (mob.colosseumEncounter && !ch5GardenCutsceneState.colosseumIntroStarted && d < 52) {
                                triggerColosseumFloweryIntroServer(mob, p);
                            }
                        } else if (mob.floweryEncounter && d < 42) {
                            triggerFloweryIntroServer(mob);
                        }
                    }
                });
                if (closestP && (mob.isColosseumFlowery || !ch5GardenCutsceneState.cannonStarted)) {
                    mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                }
                return;
            }
        }

        // --- ULTRA-FAST PATH FOR TORK, TORK SPIRIT, TURK, & DEATH BY AI ROBOT ---
        if (mob.type === 'tork' || mob.type === 'tork_spirit' || mob.type === 'turk' || mob.type === 'death_by_ai_bot') {
            mob.vx = 0; mob.vy = 0; mob.vz = 0;
            if (mob.isInColosseumCutscene) return;
            if (mob.type === 'death_by_ai_bot' || mob.type === 'tork_spirit') {
                let closestP = null, minD = 60;
                activePlayers.forEach(pl => {
                    if (pl.dim === mob.dim) {
                        const d = Math.hypot(pl.x - mob.x, pl.z - mob.z);
                        if (d < minD) { minD = d; closestP = pl; }
                    }
                });
                if (closestP) mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                return;
            }
            if (!mob.tradingWith) {
                mob.yaw += (Math.random() - 0.5) * delta;
                mob.lookAt = { x: mob.x + Math.sin(mob.yaw), y: mob.y, z: mob.z + Math.cos(mob.yaw) };
            }
            return;
        }

        // --- CHICKEN & FLOWER CHICKEN AI (Normal wander + Angry hovering wall-squished orbit/dash) ---
        if (mob.type === 'flower_chicken' || mob.type === 'chicken') {
            if (!mob.aiState) mob.aiState = { mode: 'idle', target: null, timer: 0 };

            const isSolidChicken = (cx, cy, cz) => {
                const b = worldBlocks.get(getKey(cx, cy, cz, mob.dim));
                return !!(b && b.type !== 'air' && b.type !== 'crop' && !b.type.startsWith('flower_') && !isFluidBlockType(b.type));
            };

            if (mob.type === 'flower_chicken' && mob.isAngry) {
                let targetP = players.get(mob.aiState.targetId);
                if (!targetP || targetP.dim !== mob.dim || targetP.health <= 0) {
                    targetP = null;
                    let bestD = 120;
                    for (const pl of activePlayers) {
                        if (pl.dim !== mob.dim || pl.health <= 0) continue;
                        const d = Math.hypot(pl.x - mob.x, pl.z - mob.z);
                        if (d < bestD) { bestD = d; targetP = pl; }
                    }
                    if (targetP) mob.aiState.targetId = targetP.id;
                }

                if (!targetP) {
                    mob.isAngry = false;
                    mob.aiState.dashing = false;
                    broadcast({ type: 'entity_update', mob });
                } else {
                    const isAirBlocked = (wx, wy, wz) => {
                        const pad = 1.8;
                        const checkPt = (x, y, z) => isSolidChicken(
                            Math.round(x / BLOCK_SIZE) * BLOCK_SIZE,
                            Math.round(y / BLOCK_SIZE) * BLOCK_SIZE,
                            Math.round(z / BLOCK_SIZE) * BLOCK_SIZE
                        );
                        return checkPt(wx + pad, wy + 1.5, wz + pad) ||
                               checkPt(wx - pad, wy + 1.5, wz + pad) ||
                               checkPt(wx + pad, wy + 1.5, wz - pad) ||
                               checkPt(wx - pad, wy + 1.5, wz - pad) ||
                               checkPt(wx, wy + 3.8, wz);
                    };

                    const computeSquishedOrbit = (ox, oy, oz, angle, maxR) => {
                        const ca = Math.cos(angle), sa = Math.sin(angle);
                        let bestX = ox, bestZ = oz;
                        for (let dist = 2.0; dist <= maxR; dist += 1.0) {
                            const tx = ox + ca * dist;
                            const tz = oz + sa * dist;
                            if (isAirBlocked(tx, oy, tz)) break;
                            bestX = tx; bestZ = tz;
                        }
                        return { x: bestX, z: bestZ };
                    };

                    const ORBIT_RADIUS = 19.5; // Outside survival melee reach (15) unless squished by a wall
                    const ORBIT_SPEED = 7.6;   // Very fast spin around the player
                    let hoverY = targetP.y - 6.0;
                    if (isAirBlocked(targetP.x, hoverY, targetP.z)) hoverY = targetP.y - 8.0;

                    if (mob.aiState.orbitAngle === undefined) {
                        mob.aiState.orbitAngle = Math.atan2(mob.z - targetP.z, mob.x - targetP.x);
                    }
                    if (mob.aiState.dashTimer === undefined) {
                        mob.aiState.dashTimer = 1.8 + Math.random() * 1.4;
                    }

                    if (mob.aiState.dashing) {
                        mob.aiState.dashProgress += delta / mob.aiState.dashDuration;
                        const t = Math.min(1, mob.aiState.dashProgress);
                        const nx = mob.aiState.dashStart.x + (mob.aiState.dashEnd.x - mob.aiState.dashStart.x) * t;
                        const ny = mob.aiState.dashStart.y + (mob.aiState.dashEnd.y - mob.aiState.dashStart.y) * t;
                        const nz = mob.aiState.dashStart.z + (mob.aiState.dashEnd.z - mob.aiState.dashStart.z) * t;

                        if (t > 0.08 && isAirBlocked(nx, ny, nz)) {
                            mob.aiState.dashing = false;
                            mob.aiState.orbitAngle = Math.atan2(mob.z - targetP.z, mob.x - targetP.x);
                            mob.aiState.dashTimer = 1.9 + Math.random() * 1.5;
                        } else {
                            mob.x = nx; mob.y = ny; mob.z = nz;
                            if (!mob.aiState.dashHitPlayer && targetP.mode === 'survival') {
                                const hitDist = Math.hypot(mob.x - targetP.x, (mob.y + 2.0) - (targetP.y - 4.0), mob.z - targetP.z);
                                if (hitDist < 5.0) {
                                    mob.aiState.dashHitPlayer = true;
                                    targetP.health -= 2;
                                    const victimClient = getClientById(targetP.id);
                                    if (victimClient) {
                                        victimClient.send(JSON.stringify({ type: 'damage', health: targetP.health }));
                                        const ddx = mob.aiState.dashEnd.x - mob.aiState.dashStart.x;
                                        const ddz = mob.aiState.dashEnd.z - mob.aiState.dashStart.z;
                                        const dLen = Math.max(0.01, Math.hypot(ddx, ddz));
                                        victimClient.send(JSON.stringify({ type: 'knockback', vx: (ddx / dLen) * 140, vy: 85, vz: (ddz / dLen) * 140 }));
                                    }
                                    if (targetP.health <= 0) {
                                        targetP.health = 20;
                                        if (targetP.dim === 'ch5_garden') {
                                            const rp = getCh5RespawnPos(targetP);
                                            targetP.x = rp.x; targetP.y = rp.y; targetP.z = rp.z;
                                            if (victimClient) victimClient.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                                        } else {
                                            targetP.x = 0; targetP.y = 60; targetP.z = 0;
                                            if (victimClient) victimClient.send(JSON.stringify({ type: 'respawn', x: 0, y: 60, z: 0 }));
                                        }
                                        mob.isAngry = false;
                                        mob.aiState.dashing = false;
                                        broadcast({ type: 'entity_update', mob });
                                    }
                                }
                            }
                            if (t >= 1) {
                                mob.aiState.dashing = false;
                                mob.aiState.orbitAngle = mob.aiState.dashExitAngle;
                                mob.aiState.dashTimer = 1.9 + Math.random() * 1.5;
                            }
                        }
                    } else {
                        mob.aiState.orbitAngle += ORBIT_SPEED * delta;
                        const pt = computeSquishedOrbit(targetP.x, hoverY, targetP.z, mob.aiState.orbitAngle, ORBIT_RADIUS);
                        mob.x = pt.x;
                        mob.y = hoverY + Math.sin(mob.aiState.orbitAngle * 2) * 0.6;
                        mob.z = pt.z;

                        mob.aiState.dashTimer -= delta;
                        if (mob.aiState.dashTimer <= 0) {
                            const oppAngle = mob.aiState.orbitAngle + Math.PI;
                            const endPt = computeSquishedOrbit(targetP.x, hoverY, targetP.z, oppAngle, ORBIT_RADIUS);
                            const dashDist = Math.hypot(endPt.x - mob.x, endPt.z - mob.z);
                            mob.aiState.dashing = true;
                            mob.aiState.dashProgress = 0;
                            mob.aiState.dashHitPlayer = false;
                            mob.aiState.dashStart = { x: mob.x, y: hoverY, z: mob.z };
                            mob.aiState.dashEnd = { x: endPt.x, y: hoverY, z: endPt.z };
                            mob.aiState.dashExitAngle = oppAngle;
                            mob.aiState.dashDuration = Math.max(0.20, Math.min(0.36, dashDist / 120));
                        }
                    }

                    mob.vx = 0; mob.vy = 0; mob.vz = 0;
                    mob.yaw = (mob.yaw || 0) + 28 * delta;
                    mob.lookAt = { x: mob.x + Math.sin(mob.yaw), y: mob.y, z: mob.z + Math.cos(mob.yaw) };
                    return;
                }
            }

            mob.aiState.timer -= delta;
            if (mob.aiState.timer <= 0) {
                mob.aiState.timer = 1.8 + Math.random() * 3.0;
                if (Math.random() < 0.25) {
                    mob.aiState.target = null;
                } else {
                    const ang = Math.random() * Math.PI * 2;
                    const dist = 10 + Math.random() * 25;
                    mob.aiState.target = { x: mob.x + Math.cos(ang) * dist, z: mob.z + Math.sin(ang) * dist };
                }
            }

            if (mob.aiState.target) {
                const dx = mob.aiState.target.x - mob.x;
                const dz = mob.aiState.target.z - mob.z;
                const dist = Math.hypot(dx, dz);
                if (dist > 2) {
                    const speed = 9;
                    const dirX = dx / dist, dirZ = dz / dist;
                    mob.lookAt = { x: mob.aiState.target.x, y: mob.y, z: mob.aiState.target.z };
                    mob.yaw = Math.atan2(dx, dz);

                    const nextX = mob.x + dirX * speed * delta;
                    const nextZ = mob.z + dirZ * speed * delta;
                    const probeX = Math.round((nextX + dirX * 2.2) / BLOCK_SIZE) * BLOCK_SIZE;
                    const probeZ = Math.round((nextZ + dirZ * 2.2) / BLOCK_SIZE) * BLOCK_SIZE;
                    const baseY = Math.round(mob.y / BLOCK_SIZE) * BLOCK_SIZE;

                    const lowBlocked = isSolidChicken(probeX, baseY, probeZ);
                    const highBlocked = isSolidChicken(probeX, baseY + BLOCK_SIZE, probeZ);

                    if (lowBlocked && highBlocked) {
                        // 2+ block wall/ledge: chicken cannot jump over it; turn around
                        mob.vx = 0; mob.vz = 0;
                        mob.aiState.target = null;
                        mob.aiState.timer = 0.4;
                    } else if (lowBlocked && !highBlocked) {
                        // 1-block step: allowed to hop up at most 1 block (vy=72 -> ~5.3u max rise)
                        if (mob.vy === 0) mob.vy = 72;
                        if (mob.y >= baseY + BLOCK_SIZE - 0.8) {
                            mob.vx = dirX * speed;
                            mob.vz = dirZ * speed;
                        } else {
                            mob.vx = dirX * 2;
                            mob.vz = dirZ * 2;
                        }
                    } else {
                        mob.vx = dirX * speed;
                        mob.vz = dirZ * speed;
                    }
                } else {
                    mob.vx = 0; mob.vz = 0;
                    mob.aiState.target = null;
                }
            } else {
                mob.vx *= 0.8; mob.vz *= 0.8;
            }

            mob.vy -= 9.8 * 50.0 * delta;
            mob.x += mob.vx * delta;
            mob.z += mob.vz * delta;

            let groundY = -601;
            const cbx = Math.round(mob.x / BLOCK_SIZE) * BLOCK_SIZE;
            const cbz = Math.round(mob.z / BLOCK_SIZE) * BLOCK_SIZE;
            const startScanY = Math.floor(mob.y / BLOCK_SIZE) * BLOCK_SIZE;
            for (let gy = startScanY; gy > -600; gy -= BLOCK_SIZE) {
                if (isSolidChicken(cbx, gy, cbz) || (gy == 0 && mob.dim === 'the_void')) {
                    groundY = gy + BLOCK_SIZE;
                    break;
                }
            }
            if (mob.y + mob.vy * delta < groundY) {
                mob.y = groundY;
                mob.vy = 0;
            } else {
                mob.y += mob.vy * delta;
            }
            if (mob.y < -600) mob.isDead = true;
            return;
        }

        if (mob.type === 'queen' && mob.queenEncounter && (!mob.battle || !mob.battle.active)) {
            survivalPlayers.forEach(p => {
                if (p.dim === mob.dim) {
                    const dist = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (dist < 40) {
                        mob.queenEncounter = false;
                        const client = getClientById(p.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* Oh My God It Is The Lightners",
                                "* I Am Queen (Q5U4EX7YY2E9N)",
                                "* I Only Play Mobile Games",
                                "* Prepare To Be Captured And/Or Entertained"
                            ]}));
                            setTimeout(() => { if (!mob.isDead) startDeltaruneBattle(mob, p); }, 8000);
                        }
                    }
                }
            });
        }

        if (mob.type === 'tenna' && mob.tennaEncounter) {
            survivalPlayers.forEach(p => {
                if (p.dim === mob.dim) {
                    const dist = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (dist < 40) {
                        mob.tennaEncounter = false;
                        const client = getClientById(p.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* WELCOME TO THE SHOW, LIGHTNERS!",
                                "* DON'T TOUCH THAT DIAL!",
                                "* LET'S PLAY A GAME!",
                                "* IT'S TV TIME!"
                            ]}));
                            setTimeout(() => { client.send(JSON.stringify({type: 'start_ch3_minigame'})); }, 6000);
                        }
                    }
                }
            });
        }
        
        if (mob.type === 'titan' && mob.titanEncounter && (!mob.battle || !mob.battle.active)) {
            survivalPlayers.forEach(p => {
                if (p.dim === mob.dim) {
                    const dist = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (dist < 40) {
                        mob.titanEncounter = false;
                        const client = getClientById(p.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* The Roaring has begun.",
                                "* Face the Titan."
                            ]}));
                            setTimeout(() => { if (!mob.isDead) startDeltaruneBattle(mob, p); }, 4000);
                        }
                    }
                }
            });
        }

        if (mob.type === 'lancer' && mob.lancerEncounter && (!mob.battle || !mob.battle.active)) {
            survivalPlayers.forEach(p => {
                if (p.dim === mob.dim) {
                    const dist = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (dist < 40) {
                        mob.lancerEncounter = false;
                        const client = getClientById(p.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* Ho ho ho! The darkeners are ready!",
                                "* I am Lancer!",
                                "* Prepare to be thrashed!"
                            ]}));
                            // Start battle automatically after giving the player 6 seconds to read
                            setTimeout(() => { if (!mob.isDead) startDeltaruneBattle(mob, p); }, 6000);
                        }
                    }
                }
            });
        }

        // --- FLORADINN APPROACH & BATTLE TRIGGER ---
        if (mob.type === 'floradinn' && (!mob.battle || !mob.battle.active)) {
            if (mob.isPeaceful) {
                mob.vx = 0; mob.vy = 0; mob.vz = 0;
                let closestP = null, minD = 45;
                for (const p of activePlayers) {
                    if (p.dim !== mob.dim) continue;
                    const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (d < minD) { minD = d; closestP = p; }
                }
                if (closestP) mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                return;
            }
            let closestP = null, minD = 60;
            for (const p of activePlayers) {
                if (p.dim !== mob.dim || p.health <= 0 || p.battleId) continue;
                const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                if (d < minD) { minD = d; closestP = p; }
            }
            if (closestP) {
                mob.lookAt = { x: closestP.x, y: mob.y, z: closestP.z };
                if (minD < 14) {
                    mob.vx = 0; mob.vz = 0;
                    startDeltaruneBattle(mob, closestP);
                    return;
                } else {
                    const dx = closestP.x - mob.x, dz = closestP.z - mob.z;
                    const len = Math.max(0.01, Math.hypot(dx, dz));
                    mob.vx = (dx / len) * 16;
                    mob.vz = (dz / len) * 16;
                }
            } else {
                mob.vx *= 0.8; mob.vz *= 0.8;
            }

            mob.vy -= 9.8 * 50.0 * delta;
            let groundY = -601;
            const fbx = Math.round(mob.x / BLOCK_SIZE) * BLOCK_SIZE;
            const fbz = Math.round(mob.z / BLOCK_SIZE) * BLOCK_SIZE;
            for (let gy = Math.floor(mob.y / BLOCK_SIZE) * BLOCK_SIZE; gy > -600; gy -= BLOCK_SIZE) {
                const blk = worldBlocks.get(getKey(fbx, gy, fbz, mob.dim));
                if (blk && blk.type !== 'air' && !blk.type.startsWith('flower_') && !isFluidBlockType(blk.type)) {
                    groundY = gy + BLOCK_SIZE;
                    break;
                }
                if (gy == 0 && mob.dim === 'the_void') {
                    groundY = gy + BLOCK_SIZE;
                    break;
                }
            }
            if (mob.y + mob.vy * delta < groundY) { mob.y = groundY; mob.vy = 0; }
            else { mob.y += mob.vy * delta; }
            mob.x += mob.vx * delta; mob.z += mob.vz * delta;
            return;
        }

        // --- BATTLE STATE MACHINE ---
        if (mob.battle && mob.battle.active) {
            mob.battle.timer -= delta;
            
            const battlePlayer = players.get(mob.battle.playerId);
            const client = getClientById(mob.battle.playerId);

            if (mob.battle.state === 'turk_intro_dialogue') {
                mob.vx = 0; mob.vz = 0;
                if (mob.battle.timer <= 0) {
                    mob.battle.state = 'menu';
                    sendBattleState(battlePlayer, mob, 'menu');
                }
            } else if (mob.battle.state === 'dialogue_wait' || mob.battle.state === 'pre_attack_dialogue') {
                mob.vx = 0; mob.vz = 0;
                if (mob.battle.timer <= 0) {
                    beginEnemyTurnServer(mob);
                }
            } else if (mob.battle.state === 'player_action_realtime') {
                if (mob.battle.timer <= 0) {
                    beginEnemyTurnServer(mob);
                }
            } else if (mob.battle.state === 'enemy_turn_realtime') {
                if (mob.battle.timer <= 0) {
                    if (mob.isManicAttacking || mob.isSpamtonAttacking) {
                        mob.isManicAttacking = false;
                        mob.isSpamtonAttacking = false;
                        broadcast({ type: 'entity_update', mob });
                    }
                    restoreFleeingOwca(battlePlayer);
                    mob.battle.state = 'menu';
                    sendBattleState(battlePlayer, mob, 'menu');
                } else {
                    // DODGE PHASE ENEMY AI
                    if ((mob.type === 'lancer' || mob.type === 'queen' || mob.type === 'titan' || mob.type === 'floradinn' || mob.type === 'flowery' || mob.type === 'mercator' || mob.type === 'spamton') && battlePlayer) {
                        mob.lookAt = { x: battlePlayer.x, y: mob.y, z: battlePlayer.z };
                        mob.shotTimer = (mob.shotTimer || 0) + delta;
                        
                        mob.vx = Math.sin(worldTime * 3) * 10;
                        mob.vz = Math.cos(worldTime * 2) * 5;

                        let fireRate = mob.type === 'mercator' ? 0.16 : (mob.type === 'lancer' ? 0.8 : (mob.type === 'queen' ? 0.4 : (mob.type === 'flowery' ? 0.5 : (mob.type === 'floradinn' ? 0.65 : 0.6))));
                        
                        if (mob.shotTimer > fireRate) {
                            mob.shotTimer = 0;
                            if (mob.type === 'mercator') {
                                const dx = (battlePlayer.x + (Math.random() - 0.5) * 6) - mob.x;
                                const dy = (battlePlayer.y - 3.5) - (mob.y + 3.5);
                                const dz = (battlePlayer.z + (Math.random() - 0.5) * 6) - mob.z;
                                const len = Math.max(0.01, Math.hypot(dx, dy, dz));
                                const speed = 34;
                                projectiles.push({
                                    id: 'mb_' + Math.random().toString(36).substr(2, 9),
                                    type: 'fireball',
                                    damage: 3,
                                    x: mob.x + (dx / len) * 2.5,
                                    y: mob.y + 3.5,
                                    z: mob.z + (dz / len) * 2.5,
                                    vx: (dx / len) * speed,
                                    vy: (dy / len) * speed,
                                    vz: (dz / len) * speed,
                                    dim: mob.dim,
                                    ownerId: mob.id,
                                    ownerType: 'mob',
                                    life: 5.0
                                });
                            } else {
                                const dx = battlePlayer.x - mob.x;
                                const dy = (battlePlayer.y + 3) - (mob.y + 2);
                                const dz = battlePlayer.z - mob.z;
                                const len = Math.max(0.01, Math.hypot(dx, dy, dz));
                                const speed = mob.type === 'queen' ? 30 : (mob.type === 'flowery' ? 26 : (mob.type === 'floradinn' ? 22 : 18)); 
                                
                                projectiles.push({
                                    id: Math.random().toString(36).substr(2, 9),
                                    x: mob.x, y: mob.y + 2, z: mob.z,
                                    vx: (dx/len) * speed + (Math.random()-0.5)*5, vy: (dy/len) * speed, vz: (dz/len) * speed + (Math.random()-0.5)*5,
                                    dim: mob.dim, ownerId: mob.id, life: 5.0
                                });
                            }
                        }
                    }
                }
            }
            
            // Standard Physics while in battle (friction + gravity)
            mob.vx *= 0.8; mob.vz *= 0.8;
            mob.vy -= 9.8 * 50.0 * delta;
            
            let groundY = -601;
            const bx = Math.round(mob.x/5)*5; const bz = Math.round(mob.z/5)*5;
            for(let y=Math.floor(mob.y/5)*5; y>-600; y-=5) {
                const kKey = getKey(bx,y,bz,mob.dim);
                const blockData = worldBlocks.get(kKey);
                if (blockData && blockData.type !== 'air' && blockData.type !== 'water') { groundY = y + 5; break; }
            }
            if (mob.y + mob.vy * delta < groundY) { mob.y = groundY; mob.vy = 0; }
            else { mob.y += mob.vy * delta; }
            mob.x += mob.vx * delta; mob.z += mob.vz * delta;
            
            return; // Skip standard AI below
        }

        // --- OWCA & RALSEI AI (Staggered Line + Crosshair Avoidance) ---
        if (mob.type === 'owca' || (mob.type === 'ralsei' && mob.inParty)) {
            const owner = players.get(mob.ownerId);
            if (mob.type === 'owca' && mob.flirtFleeing && owner) {
                // Owca runs away during FlirtO until the turn segment ends!
                const fx = mob.x - owner.x, fz = mob.z - owner.z;
                const flen = Math.hypot(fx, fz);
                const dirX = flen > 0.1 ? fx / flen : -1;
                const dirZ = flen > 0.1 ? fz / flen : 0;
                mob.vx = dirX * 42;
                mob.vz = dirZ * 42;
                mob.lookAt = { x: mob.x + dirX * 10, y: mob.y, z: mob.z + dirZ * 10 };
            } else if (owner && owner.dim === mob.dim) {
                const ownerDist = Math.hypot(mob.x - owner.x, mob.y - owner.y, mob.z - owner.z);
                const ownerYaw = owner.yaw || 0;
                const fwdX = -Math.sin(ownerYaw), fwdZ = -Math.cos(ownerYaw);
                const rightX = Math.cos(ownerYaw), rightZ = -Math.sin(ownerYaw);

                // Staggered line: Ralsei follows player; Owca follows Ralsei when both are in party
                const partyRalsei = (mob.type === 'owca')
                    ? aliveMobs.find(m => m.type === 'ralsei' && m.inParty && m.ownerId === owner.id && m.dim === mob.dim)
                    : null;
                const leader = partyRalsei || owner;
                const followGap = partyRalsei ? 11 : 14;

                const relX = mob.x - owner.x;
                const relZ = mob.z - owner.z;
                const forwardProj = relX * fwdX + relZ * fwdZ;
                const sideProj = relX * rightX + relZ * rightZ;
                const ownerBusy = !!(owner.inCutscene || owner.battleId);
                const inCrosshair = !ownerBusy && forwardProj > 0.5 && forwardProj < 32 && Math.abs(sideProj) < 8.5;

                if (ownerBusy) {
                    mob.crosshairLookTimer = 0;
                    mob.crosshairDodgeSign = 0;
                } else if (inCrosshair) {
                    mob.crosshairLookTimer = Math.min(2.0, (mob.crosshairLookTimer || 0) + delta);
                    if (!mob.crosshairDodgeSign) {
                        mob.crosshairDodgeSign = Math.abs(sideProj) < 0.6 ? (mob.type === 'owca' ? 1 : -1) : (sideProj >= 0 ? 1 : -1);
                    }
                } else {
                    mob.crosshairLookTimer = Math.max(0, (mob.crosshairLookTimer || 0) - delta * 2.5);
                    if (mob.crosshairLookTimer <= 0.05) mob.crosshairDodgeSign = 0;
                }

                const DODGE_DELAY = 0.45; // Brief realization pause before stepping aside
                const DODGE_RAMP = 0.70;  // Smooth ease-in duration
                const shouldDodge = inCrosshair && mob.crosshairLookTimer > DODGE_DELAY;

                if (ownerDist > 200) {
                    const backOff = partyRalsei ? 32 : 20;
                    mob.x = owner.x - fwdX * backOff + rightX * (partyRalsei ? 5 : -5);
                    mob.z = owner.z - fwdZ * backOff + rightZ * (partyRalsei ? 5 : -5);
                    mob.y = owner.y + 15;
                    mob.crosshairLookTimer = 0;
                    mob.crosshairDodgeSign = 0;
                    broadcast({ type: 'spawner_particles', x: mob.x, y: mob.y, z: mob.z, dim: mob.dim });
                } else if (shouldDodge) {
                    const shyT = Math.min(1, (mob.crosshairLookTimer - DODGE_DELAY) / DODGE_RAMP);
                    const ease = shyT * shyT * (3 - 2 * shyT);
                    const sideSign = mob.crosshairDodgeSign || (mob.type === 'owca' ? 1 : -1);
                    const targetVx = rightX * sideSign * (7 + 21 * ease) - fwdX * (2 + 5 * ease);
                    const targetVz = rightZ * sideSign * (7 + 21 * ease) - fwdZ * (2 + 5 * ease);
                    const blend = Math.min(1, delta * 5.5);
                    mob.vx += (targetVx - mob.vx) * blend;
                    mob.vz += (targetVz - mob.vz) * blend;
                    mob.lookAt = { x: mob.x + mob.vx, y: mob.y, z: mob.z + mob.vz };
                    const dLen = Math.max(0.01, Math.hypot(mob.vx, mob.vz));
                    if (dLen > 3) {
                        const nextX = mob.x + (mob.vx / dLen) * 3, nextZ = mob.z + (mob.vz / dLen) * 3;
                        const k = getKey(Math.round(nextX / 5) * 5, Math.round(mob.y / 5) * 5, Math.round(nextZ / 5) * 5, mob.dim);
                        const block = worldBlocks.get(k);
                        if (block && block.type !== 'air' && !isFluidBlockType(block.type) && mob.vy === 0) mob.vy = 25;
                    }
                } else if (inCrosshair) {
                    // Noticed the crosshair — pause and look at the player before easing aside
                    mob.lookAt = { x: owner.x, y: mob.y, z: owner.z };
                    mob.vx *= 0.82; mob.vz *= 0.82;
                } else {
                    const leaderDist = Math.hypot(mob.x - leader.x, mob.z - leader.z);
                    if (!ownerBusy && leaderDist > followGap) {
                        mob.lookAt = { x: leader.x, y: mob.y, z: leader.z };
                        mob.vx = ((leader.x - mob.x) / leaderDist) * 20;
                        mob.vz = ((leader.z - mob.z) / leaderDist) * 20;
                        const nextX = mob.x + (mob.vx / 20) * 3, nextZ = mob.z + (mob.vz / 20) * 3;
                        const k = getKey(Math.round(nextX / 5) * 5, Math.round(mob.y / 5) * 5, Math.round(nextZ / 5) * 5, mob.dim);
                        const block = worldBlocks.get(k);
                        if (block && block.type !== 'air' && !isFluidBlockType(block.type) && mob.vy === 0) mob.vy = 25;
                    } else {
                        mob.lookAt = { x: owner.x, y: mob.y, z: owner.z };
                        mob.vx *= 0.8; mob.vz *= 0.8;
                    }
                }
            }
            
            mob.vy -= 9.8 * 50.0 * delta;
            let groundY = -601;
            const bx = Math.round(mob.x/5)*5; const bz = Math.round(mob.z/5)*5;
            for(let y=Math.floor(mob.y/5)*5; y>-600; y-=5) {
                const kKey = getKey(bx,y,bz,mob.dim);
                const blockData = worldBlocks.get(kKey);
                if (blockData && blockData.type !== 'air' && blockData.type !== 'water') { groundY = y + 5; break; }
                if (y == 0 && mob.dim === 'the_void') { groundY = y + 5; break; }
            }
            if (mob.y + mob.vy * delta < groundY) { mob.y = groundY; mob.vy = 0; }
            else { mob.y += mob.vy * delta; }
            mob.x += mob.vx * delta; mob.z += mob.vz * delta;

            if (checkHazardDamage(mob)) { /* normal damage processes */ }
            if (mob.isDead) {
                mob.health = 30; mob.isDead = false;
                mob.x += 10000;
            }
            return;
        }

        // --- ULTRA-FAST PATH FOR MERCHANTS ---
        if (mob.type === 'merchant') {
            mob.vx = 0; mob.vy = 0; mob.vz = 0;
            const isMarketNight = timeRatio >= 0.4 && timeRatio < 0.95;
            if (isMarketNight && !mob.isInvisible) {
                mob.isInvisible = true;
                broadcast({ type: 'spawner_particles', x: mob.x, y: mob.y + 3, z: mob.z, dim: mob.dim });
            } else if (!isMarketNight && mob.isInvisible) {
                mob.isInvisible = false;
                broadcast({ type: 'spawner_particles', x: mob.x, y: mob.y + 3, z: mob.z, dim: mob.dim });
            }

            if (!mob.tradingWith && !mob.isInvisible) {
                mob.yaw += (Math.random() - 0.5) * delta;
                mob.lookAt = { x: mob.x + Math.sin(mob.yaw), y: mob.y, z: mob.z + Math.cos(mob.yaw) };
            }
            return; // Skip heavy physics, raycasts, gravity, and AI
        }

        // --- VOIDLING AI & VARIANTS ---
        if (mob.type.startsWith('void')) {
            checkHazardDamage(mob); 
            if (mob.isDead) return;

            let targetP = null; let minD = 100;
            survivalPlayers.forEach(p => {
                if (p.dim === mob.dim) {
                    const d = Math.hypot(p.x - mob.x, p.z - mob.z);
                    if (d < minD) { minD = d; targetP = p; }
                }
            });

            if (!mob.phase) mob.phase = mob.type === 'void_behemoth' ? 'lumbering' : 'stalking';
            if (mob.phaseTimer === undefined) mob.phaseTimer = 0;
            mob.phaseTimer += delta;

            let groundY = -1000;
            const bx = Math.round(mob.x/5)*5; const bz = Math.round(mob.z/5)*5;
            for(let y=Math.floor(mob.y/5)*5 + 10; y>-600; y-=5) {
                const b = worldBlocks.get(getKey(bx,y,bz,mob.dim));
                if(b && b.type !== 'air' && b.type !== 'water' && b.type !== 'lava') { groundY = y + 5; break; }
                if (y == 0 && mob.dim === 'the_void') { groundY = y + 5; break; }
            }

            const isMarket = mob.x > 40000 && mob.z > 40000;
            const isSunrise = timeRatio >= 0.9 && timeRatio < 0.99;

            if (isMarket && isSunrise) {
                mob.phase = 'diving';
                mob.vy = -200; 
                if (mob.y < groundY - 15) {
                    mob.isDead = true;
                    createVoidExplosion(mob.x, mob.y, mob.z, mob.dim);
                    broadcast({ type: 'entity_update', mob });
                    return;
                }
            } else if (targetP) {
                mob.lookAt = { x: targetP.x, y: mob.y, z: targetP.z };
                const dx = targetP.x - mob.x;
                const dz = targetP.z - mob.z;
                const len = Math.hypot(dx, dz);
                const isAuth = targetP.authenticated;

                if (mob.type === 'voidling') {
                    mob.vx *= 0.8; mob.vz *= 0.8;
                    if (mob.phase === 'stalking') {
                        mob.vy = (groundY + 10 - mob.y) * 2;
                        if (len > 0) { mob.vx += (dx/len) * 20 * delta; mob.vz += (dz/len) * 20 * delta; }
                        if (minD < 20 && mob.phaseTimer > 4) { mob.phase = 'diving'; mob.phaseTimer = 0; }
                    } else if (mob.phase === 'diving') {
                        mob.vy = (groundY - 5 - mob.y) * 5; 
                        if (len > 0) { mob.vx += (dx/len) * 150 * delta; mob.vz += (dz/len) * 150 * delta; }
                        if (minD < 4) { mob.phase = 'striking'; mob.phaseTimer = 0; } 
                        else if (mob.phaseTimer > 3) { mob.phase = 'stalking'; mob.phaseTimer = 0; }
                    } else if (mob.phase === 'striking') {
                        mob.vy = 80;
                        if (mob.phaseTimer > 0.2) {
                            if (minD < 8) {
                                targetP.health -= isAuth ? 3 : 15;
                                const client = getClientById(targetP.id);
                                if (client) client.send(JSON.stringify({ type: 'damage', health: targetP.health }));
                                if (targetP.health <= 0) {
                                    if (targetP.in2FAFlow) fail2FAServer(targetP);
                                    else { targetP.health = 20; targetP.x = 0; targetP.y = 60; targetP.z = 0; if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 })); }
                                }
                            }
                            mob.phase = 'stalking'; mob.phaseTimer = -2;
                        }
                    }
                } else if (mob.type === 'void_weaver') {
                    mob.vx *= 0.8; mob.vz *= 0.8;
                    if (mob.phase === 'stalking') {
                        mob.vy = (groundY + 15 - mob.y) * 2;
                        if (len > 0) { mob.vx += (dx/len) * 15 * delta; mob.vz += (dz/len) * 15 * delta; }
                        if (minD < 25 && mob.phaseTimer > 3) { mob.phase = 'channeling'; mob.phaseTimer = 0; }
                    } else if (mob.phase === 'channeling') {
                        mob.vy = (groundY + 15 - mob.y) * 2;
                        mob.vx = 0; mob.vz = 0;
                        if (len > 0) {
                            const pullStrength = isAuth ? 20 : 80;
                            targetP.x -= (dx/len) * pullStrength * delta;
                            targetP.z -= (dz/len) * pullStrength * delta;
                            const client = getClientById(targetP.id);
                            if (client) client.send(JSON.stringify({ type: 'knockback', vx: -(dx/len)*pullStrength, vy: 0, vz: -(dz/len)*pullStrength }));
                        }
                        if (mob.phaseTimer > 2) { mob.phase = 'striking'; mob.phaseTimer = 0; }
                    } else if (mob.phase === 'striking') {
                        mob.vy = -100;
                        if (mob.y <= groundY + 5) {
                            if (minD < 6) {
                                targetP.health -= isAuth ? 2 : 10;
                                const client = getClientById(targetP.id);
                                if (client) client.send(JSON.stringify({ type: 'damage', health: targetP.health }));
                                if (targetP.health <= 0) {
                                    if (targetP.in2FAFlow) fail2FAServer(targetP);
                                    else { targetP.health = 20; targetP.x = 0; targetP.y = 60; targetP.z = 0; if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 })); }
                                }
                            }
                            mob.phase = 'stalking'; mob.phaseTimer = -2;
                        }
                    }
                } else if (mob.type === 'void_behemoth') {
                    if (mob.phase === 'lumbering') {
                        mob.vy -= 9.8 * 50 * delta;
                        if (mob.y + mob.vy * delta < groundY) { mob.y = groundY; mob.vy = 0; }
                        if (len > 0 && mob.y <= groundY + 1) { mob.vx = (dx/len) * 5; mob.vz = (dz/len) * 5; }
                        else { mob.vx *= 0.9; mob.vz *= 0.9; }
                        if (minD < 15 && mob.phaseTimer > 4 && mob.y <= groundY + 1) { mob.phase = 'leaping'; mob.phaseTimer = 0; }
                    } else if (mob.phase === 'leaping') {
                        mob.vy = 60;
                        if (len > 0) { mob.vx = (dx/len) * 20; mob.vz = (dz/len) * 20; }
                        mob.phase = 'airborne';
                    } else if (mob.phase === 'airborne') {
                        mob.vy -= 9.8 * 50 * delta;
                        if (mob.y + mob.vy * delta < groundY) {
                            mob.y = groundY; mob.vy = 0; mob.vx = 0; mob.vz = 0;
                            mob.phase = 'crashing'; mob.phaseTimer = 0;
                        }
                    } else if (mob.phase === 'crashing') {
                        createExplosion(mob.x, mob.y, mob.z, mob.dim, 3);
                        survivalPlayers.forEach(p => {
                            if (p.dim === mob.dim) {
                                const dist = Math.hypot(p.x - mob.x, p.z - mob.z);
                                if (dist < 15 && p.y < groundY + 10) {
                                    p.health -= p.authenticated ? 5 : 25;
                                    const client = getClientById(p.id);
                                    if (client) {
                                        client.send(JSON.stringify({ type: 'damage', health: p.health }));
                                        client.send(JSON.stringify({ type: 'knockback', vx: 0, vy: 600, vz: 0 }));
                                    }
                                    if (p.health <= 0) {
                                        if (p.in2FAFlow) fail2FAServer(p);
                                        else { p.health = 20; p.x = 0; p.y = 60; p.z = 0; if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 })); }
                                    }
                                }
                            }
                        });
                        mob.phase = 'lumbering'; mob.phaseTimer = -2;
                    }
                }
            } else {
                mob.phase = mob.type === 'void_behemoth' ? 'lumbering' : 'stalking';
                if (mob.type === 'voidling') mob.vy = (groundY + 10 - mob.y) * 2;
                else if (mob.type === 'void_weaver') mob.vy = (groundY + 15 - mob.y) * 2;
                else if (mob.type === 'void_behemoth') mob.vy -= 9.8 * 50 * delta;
                
                if (mob.type === 'void_behemoth' && mob.y + mob.vy * delta < groundY) { mob.y = groundY; mob.vy = 0; }
                
                mob.vx *= 0.8; mob.vz *= 0.8;
                mob.lookAt = { x: mob.x + 10, y: mob.y, z: mob.z };
            }

            mob.x += mob.vx * delta;
            mob.y += Math.max(-200, Math.min(200, mob.vy)) * delta;
            mob.z += mob.vz * delta;
            if (mob.y < -600) mob.isDead = true;
            return;
        }

        // --- SULFUR CUBE PHYSICS & AI ---
        if (mob.type === 'sulfur_cube') {
            let grav = 50.0;
            let fricX = 0.9; let fricZ = 0.9;
            let bounce = 0;
            let speed = 15;
            
            if (mob.archetype === 'bouncy') { bounce = 0.8; fricX = 0.95; fricZ = 0.95; speed = 30; }
            if (mob.archetype === 'sliding') { fricX = 0.99; fricZ = 0.99; speed = 5; }
            if (mob.archetype === 'floating') { grav = 5.0; speed = 10; }
            if (mob.archetype === 'sticky') { fricX = 0.5; fricZ = 0.5; speed = 5; }
            if (mob.archetype === 'heavy') { grav = 100.0; fricX = 0.7; fricZ = 0.7; speed = 8; }
            
            if (mob.archetype === 'explosive') {
                mob.explodeTimer += delta;
                if (mob.explodeTimer > 3.0) {
                    mob.isDead = true;
                    broadcast({ type: 'entity_update', mob: mob });
                    createExplosion(mob.x, mob.y, mob.z, mob.dim, 5);
                    return;
                }
            }

            // Random wander AI (only if empty)
            if (!mob.eatenBlock) {
                mob.aiState.timer -= delta;
                if (mob.aiState.timer <= 0) {
                    mob.aiState.timer = 2 + Math.random() * 5;
                    mob.aiState.target = { x: mob.x + (Math.random()-0.5)*40, z: mob.z + (Math.random()-0.5)*40 };
                }

                if (mob.aiState.target) {
                    const dx = mob.aiState.target.x - mob.x;
                    const dz = mob.aiState.target.z - mob.z;
                    const len = Math.hypot(dx, dz);
                    if (len > 1) {
                        mob.vx += (dx/len) * speed * delta * 10;
                        mob.vz += (dz/len) * speed * delta * 10;
                    }
                }
            } else {
                mob.aiState.target = null; // Lose AI when holding a block
            }

            mob.vy -= 9.8 * grav * delta;
            mob.vx *= fricX;
            mob.vz *= fricZ;

            // Ground check
            let groundY = -1000;
            const bpx = Math.round(mob.x/5)*5;
            const bpz = Math.round(mob.z/5)*5;
            for(let y=Math.floor(mob.y/5)*5; y>-600; y-=5) {
                const b = worldBlocks.get(getKey(bpx,y,bpz,mob.dim));
                if(b && b.type !== 'air' && b.type !== 'water' && b.type !== 'lava') { 
                    groundY = y + 5; break; 
                }
                if (y == 0 && mob.dim === 'the_void') {
                    groundY = y + 5; break;
                }
            }

            if (mob.y + mob.vy * delta < groundY) {
                if (bounce > 0 && Math.abs(mob.vy) > 10) {
                    mob.vy = Math.abs(mob.vy) * bounce;
                } else {
                    mob.vy = 0;
                    if (Math.random() < 0.05 && speed > 5) mob.vy = (mob.archetype === 'bouncy' ? 50 : 20);
                }
                mob.y = groundY;
            } else {
                mob.y += mob.vy * delta;
            }

            mob.x += mob.vx * delta;
            mob.z += mob.vz * delta;
            if (mob.aiState.target) { mob.lookAt = { x: mob.aiState.target.x, y: mob.y, z: mob.aiState.target.z }; }
            
            if (mob.y < -600) mob.isDead = true;
            return;
        }
        
        // Blaze Fly/Hover Logic
        if (mob.type === 'blaze') {
             // Friction
             mob.vx *= 0.95; mob.vz *= 0.95; mob.vy *= 0.95;
             
             // Bob up and down
             mob.vy += Math.sin(worldTime * 2) * 2.0; 
             
             // Keep height from ground
             let groundY = -100;
             const bx = Math.round(mob.x/5)*5; const bz = Math.round(mob.z/5)*5;
             for(let y=Math.floor(mob.y/5)*5; y > -50; y-=5) {
                  const k = getKey(bx,y,bz,mob.dim);
                  const b = worldBlocks.get(k);
                  if(b && b.type !== 'air') { groundY = y + 5; break; }
                  if (y == 0 && mob.dim === 'the_void') {
                    groundY = y + 5; break;
                  }
             }
             if (mob.y < groundY + 10) mob.vy += 20 * delta; // Fly up
             
             // Update LookAt for Blaze (Face nearest player)
             let closestP = null; let minD = 999;
             survivalPlayers.forEach(p => {
                 if (p.dim === mob.dim) {
                     const d = Math.hypot(p.x-mob.x, p.y-p.y, p.z-mob.z);
                     // Line of Sight simplified to distance for performance (48 blocks aggro)
                     if(d < 48 && d < minD) { minD = d; closestP = p; }
                 }
             });

             if (closestP) {
                 mob.lookAt = { x: closestP.x, y: closestP.y, z: closestP.z };
                 
                 // --- BLAZE COMBAT AI ---
                 // 1. Charge Up (3 Seconds)
                 if (!mob.isCharging && mob.chargeTick >= 0) {
                     mob.chargeTick += delta;
                     if (mob.chargeTick > 3.0) {
                         mob.isCharging = true;
                         mob.shotsFired = 0;
                         mob.shotTimer = 0;
                     }
                 }

                 // 2. Firing (Burst of 3)
                 if (mob.isCharging) {
                     mob.shotTimer += delta;
                     if (mob.shotTimer > 0.15) { // Time between individual shots
                         mob.shotTimer = 0;
                         mob.shotsFired++;
                         
                         // Calculate aim vector
                         const dx = closestP.x - mob.x;
                         const dy = (closestP.y + 3) - (mob.y + 4); // Aim at head/upper body
                         const dz = closestP.z - mob.z;
                         const len = Math.hypot(dx, dy, dz);
                         const speed = 40; // Fast fireball
                         
                         // Add projectile
                         projectiles.push({
                             id: Math.random().toString(36).substr(2, 9),
                             x: mob.x, y: mob.y + 4, z: mob.z, // Fire from rods height
                             vx: (dx/len) * speed + (Math.random()-0.5)*2, // Slight inaccuracy
                             vy: (dy/len) * speed + (Math.random()-0.5)*2,
                             vz: (dz/len) * speed + (Math.random()-0.5)*2,
                             dim: mob.dim,
                             ownerId: mob.id,
                             life: 5.0 // 5 seconds max life
                         });

                         if (mob.shotsFired >= 3) {
                             mob.isCharging = false;
                             mob.chargeTick = -2.0; // 2 Second Cooldown before charging again
                         }
                     }
                 }
                 
                 // Cooldown recovery
                 if (mob.chargeTick < 0) mob.chargeTick += delta;

             } else {
                 // Look forward if no player
                 mob.lookAt = { x: mob.x + 10, y: mob.y, z: mob.z };
                 mob.isCharging = false;
                 if (mob.chargeTick > 0) mob.chargeTick -= delta; // Decay charge if player lost
             }

             mob.x += mob.vx * delta;
             mob.y += mob.vy * delta;
             mob.z += mob.vz * delta;
             return; 
        }

        // --- NEW: ENTITY PORTAL LOGIC ---
        if (!mob.lastPortalTime) mob.lastPortalTime = 0;
        const now = performance.now();

        if (now - mob.lastPortalTime > 3000) {
            const bx = Math.round(mob.x / BLOCK_SIZE) * BLOCK_SIZE;
            const by = Math.round(mob.y / BLOCK_SIZE) * BLOCK_SIZE;
            const bz = Math.round(mob.z / BLOCK_SIZE) * BLOCK_SIZE;
            const key = getKey(bx, by, bz, mob.dim);
            const block = worldBlocks.get(key);

            if (block && (block.type === 'portal' || block.type === 'nether_portal' || block.type === 'chest_desert_portal')) {
                // Switch Dimension
                let newDim = 'overworld';
                let dest = {x:0, y:60, z:0};

                if (block.type === 'portal') {
                    newDim = (mob.dim === 'the_end') ? 'overworld' : 'the_end';
                    dest = {x:0, y:60, z:0};
                }
                if (block.type === 'nether_portal') {
                    newDim = (mob.dim === 'the_nether') ? 'overworld' : 'the_nether';
                    dest = findOrGeneratePortal(mob.x, mob.y, mob.z, newDim, mob.dim);
                }
                if (block.type === 'chest_desert_portal') {
                    newDim = 'ch5_garden';
                    dest = (block.state && typeof block.state.sourceX === 'number')
                        ? { x: block.state.sourceX, y: block.state.sourceY, z: block.state.sourceZ }
                        : { x: 445 * BLOCK_SIZE, y: 20, z: 0 };
                }
                
                mob.dim = newDim;
                mob.x = dest.x; mob.y = dest.y; mob.z = dest.z; 
                mob.vx = 0; mob.vz = 0;
                mob.lastPortalTime = now;
                broadcast({ type: 'entity_update', mob: mob });
            }
        }

        // --- NEW: Update Villager AI ---
        if (mob.type === 'villager' || mob.type === 'mercator') updateVillagerAI(mob, delta, timeRatio);

        if (checkHazardDamage(mob)) {
            if (mob.health <= 0) {
                mob.isDead = true;
                broadcast({ type: 'entity_update', mob: mob });
            } else {
                broadcast({ type: 'entity_update', mob: mob });
            }
        }

        // --- ZOMBIE SUNLIGHT BURNING ---
        // Day is roughly 0.0 to 0.4 and 0.9 to 1.0. Night is 0.45 to 0.9.
        const isDay = timeRatio < 0.45 || timeRatio > 0.95;
        const isTaiga = mob.x < -600;
        if (isDay && !isTaiga && (mob.type === 'zombie' || mob.type === 'diddy') && mob.naturalSpawn && mob.dim === 'overworld') {
            // Check if under open sky
            if (isExposedToSun(mob.x, mob.y, mob.z, mob.dim)) {
                const now = performance.now();
                // Burn damage every 0.5 seconds
                if (now - (mob.lastDamageTime || 0) > 500) {
                    mob.health--;
                    mob.lastDamageTime = now;
                    if (mob.health <= 0) mob.isDead = true;
                    broadcast({ type: 'entity_update', mob: mob });
                }
            }
        }

        mob.vy -= 9.8 * 50.0 * delta;
        
        let groundY = -601;
        const bx = Math.round(mob.x/5)*5;
        const bz = Math.round(mob.z/5)*5;

        const isTaigaCave = mob.x < -600 && mob.y < 30 && mob.dim === 'overworld';
        const isMarket = mob.x > 40000 && mob.z > 40000 && mob.dim === 'overworld';
        const isCh5Cavern = mob.dim === 'ch5_garden' && mob.x >= 920 && mob.x <= 1980 && Math.abs(mob.z) <= 65 && mob.y <= 105;
        const isPhysicsNormalized = isPointInPhysicsNormalizerServer(mob.x, mob.y, mob.z, mob.dim);
        
        if ((isTaigaCave || isMarket || isCh5Cavern || isPhysicsNormalized) && mob.vy > 0) {
             const ceilY = Math.floor(mob.y/5)*5 + 5;
             const cb = worldBlocks.get(getKey(bx, ceilY, bz, mob.dim));
             if (cb && cb.type !== 'air' && !cb.type.includes('door')) {
                 mob.vy = 0;
             }
        }

        for(let y=Math.floor(mob.y/5)*5; y>-600; y-=5) {
             const kKey = getKey(bx,y,bz,mob.dim);
             const blockData = worldBlocks.get(kKey);
             if ((blockData && blockData.type !== 'air' && blockData.type !== 'crop' && blockData.type !== 'crop_seed' && !isFluidBlockType(blockData.type)) || (y == 0 && mob.dim === 'the_void')) {
                 if ((isTaigaCave || isMarket || isCh5Cavern || isPhysicsNormalized) && y > mob.y - 5) {
                     // Prevent clipping to roof
                 } else {
                     groundY = y + 5; 
                     break;
                 }
             }
        }

        if (mob.y + mob.vy * delta < groundY) {
            mob.y = groundY;
            mob.vy = 0;
            const padBlock = worldBlocks.get(getKey(bx, groundY - BLOCK_SIZE, bz, mob.dim));
            if (padBlock && padBlock.type === 'jump_pad' && padBlock.state?.powered) {
                const nowMs = performance.now();
                if (nowMs - (mob.lastJumpPadTime || 0) >= 400) {
                    mob.lastJumpPadTime = nowMs;
                    mob.vy = 120;
                    broadcast({ type: 'play_jump_pad', x: mob.x, y: mob.y, z: mob.z, dim: mob.dim });
                }
            }
        } else {
            mob.y += mob.vy * delta;
        }

        mob.x += mob.vx * delta;
        mob.z += mob.vz * delta;

        // --- MOB AI ---
        let target = null;
        let minDist = 80; 
        let victim = null;
        let isPlayer = false;

        // PIGMAN AGGRO CHECK
        if (mob.type === 'pigman') {
            if (mob.aiState.mode === 'aggressive' && mob.aiState.targetId) {
                const p = players.get(mob.aiState.targetId);
                // Check if target is valid, alive, in same dim, and survival
                if (p && p.dim === mob.dim && p.mode === 'survival' && p.health > 0) {
                    const dist = Math.hypot(mob.x - p.x, mob.y - p.y, mob.z - p.z);
                    if (dist < 80) { // Aggro range
                        minDist = dist;
                        target = { x: p.x, y: p.y, z: p.z };
                        victim = p;
                        isPlayer = true;
                    }
                } else {
                    mob.aiState.mode = 'idle'; // Target lost
                }
            }
        }

        if (mob.type === 'lynx') {
            aliveMobs.forEach(other => {
                if ((other.type === 'zombie' || other.type === 'diddy') && other.dim === mob.dim) {
                    const dist = Math.hypot(mob.x-other.x, mob.y-other.y, mob.z-other.z);
                    if (dist < minDist && dist < 20 * BLOCK_SIZE) { 
                        minDist = dist; target = {x: other.x, y: other.y, z: other.z}; victim = other; isPlayer = false; 
                    }
                }
            });
            if (!target) {
                mob.aiState.timer -= delta;
                if (mob.aiState.timer <= 0) {
                    mob.aiState.timer = 2 + Math.random() * 4;
                    mob.aiState.target = { x: mob.x + (Math.random() - 0.5) * 40, z: mob.z + (Math.random() - 0.5) * 40 };
                }
                if (mob.aiState.target) target = mob.aiState.target;
            }
        } else if (mob.type === 'zombie' || mob.type === 'diddy' || mob.type === 'frostbound') {
            // 1. PANIC CHECK: Am I stuck inside a house?
            // If the zombie is under a roof, forced glitch-out (Reverse velocity violently)
            if (Math.random() < 0.1 && isLocationIndoors(mob.x, mob.y, mob.z, mob.dim)) {
                 mob.vx = (Math.random() - 0.5) * 30; // Random panic movement
                 mob.vz = (Math.random() - 0.5) * 30;
                 target = null; // Ignore targets while panicking
            } else {
                // Normal Targeting
                aliveMobs.forEach(other => {
                    if ((other.type === 'villager' || other.type === 'mercator' || other.type === 'lynx') && other.dim === mob.dim) {
                        const dist = Math.hypot(mob.x-other.x, mob.y-other.y, mob.z-other.z);
                        // NEW: Check if victim is safe indoors
                        if (dist < minDist && !isLocationIndoors(other.x, other.y, other.z, other.dim)) {
                            minDist = dist;
                            target = {x: other.x, y: other.y, z: other.z};
                            victim = other;
                            isPlayer = false;
                        }
                    }
                });

                survivalPlayers.forEach(p => {
                    if (p.dim === mob.dim) {
                        const dist = Math.hypot(mob.x-p.x, mob.y-p.y, mob.z-p.z);
                            // NEW: Check if player is safe indoors
                            if (dist < minDist && !isLocationIndoors(p.x, p.y, p.z, p.dim)) {
                            minDist = dist;
                            target = {x: p.x, y: p.y, z: p.z};
                            victim = p;
                            isPlayer = true;
                        }
                    }
                });

                }
        }

        // COMMON ATTACK LOGIC (Zombie, Pigman, Frostbound, Lynx)
        if (minDist < 8 && target && victim) {
            const now = performance.now();
            if (now - (mob.lastAttackTime || 0) > 1000) {
                let dmg = 1;
                if (mob.type === 'pigman') dmg = 3; 
                if (mob.type === 'diddy' || mob.type === 'frostbound') dmg = 2; 
                if (mob.type === 'lynx') dmg = 4; // Lynx hits hard against zombies

                mob.lastAttackTime = now;
                
                if (isPlayer) {
                    if (mob.type === 'frostbound') victim.immovableTimer = 2.0;
                    
                    const client = getClientById(victim.id);
                    if (mob.type === 'frostbound' && client) client.send(JSON.stringify({ type: 'status_sync', immovableTimer: victim.immovableTimer }));

                    if (!damagePlayerInBattle(victim, dmg)) {
                        victim.health -= dmg;
                        if (client) client.send(JSON.stringify({ type: 'damage', health: victim.health }));
                        
                        if (victim.health <= 0) {
                            if (victim.in2FAFlow) fail2FAServer(victim);
                            else {
                                victim.health = 20;
                                victim.x = 0; victim.y = 60; victim.z = 0; 
                                if (client) client.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                            }
                        }
                    }
                } else {
                    victim.health -= dmg;
                    if (victim.health <= 0) victim.isDead = true;
                    broadcast({ type: 'entity_update', mob: victim });
                }
            }
            // Stop moving when attacking
            mob.vx = 0; mob.vz = 0;
        }

        // Apply Movement & Avoidance (Zombie & Pigman)
        const isKnockedBack = Math.abs(mob.vx) > 50 || Math.abs(mob.vz) > 50;
        if (target && (mob.type === 'zombie' || mob.type === 'pigman' || mob.type === 'diddy' || mob.type === 'frostbound' || mob.type === 'lynx') && !isKnockedBack) {
            mob.lookAt = {x: target.x, y: mob.y, z: target.z};
            const dx = target.x - mob.x;
            const dz = target.z - mob.z;
            const len = Math.hypot(dx, dz);
            if (len > 0.1) { 
                const speed = mob.type === 'lynx' ? 25 : (mob.type === 'frostbound' ? 12 : (mob.isRedstone ? 30 : 15));
                mob.vx = (dx / len) * speed;
                mob.vz = (dz / len) * speed;

                // Simple Auto Jump
                const nextX = mob.x + (dx/len)*3; const nextZ = mob.z + (dz/len)*3;
                const k = getKey(Math.round(nextX/5)*5, Math.round(mob.y/5)*5, Math.round(nextZ/5)*5, mob.dim);
                const block = worldBlocks.get(k);
                
                const isClosedDoor = block && DOOR_TYPES.has(block.type) && (!block.state || !block.state.open);
                if (isClosedDoor) {
                     mob.vx = 0; mob.vz = 0;
                } else if(block && block.type !== 'air' && block.type !== 'crop' && block.type !== 'crop_seed' && !block.type.includes('door') && !isFluidBlockType(block.type)) {
                     if(mob.vy === 0) mob.vy = 25;
                }
            }
        } else if (mob.type === 'zombie' || mob.type === 'pigman' || mob.type === 'diddy' || mob.type === 'frostbound' || mob.type === 'lynx') {
            // Friction
            if (isKnockedBack) {
                mob.vx -= mob.vx * 2.0 * delta;
                mob.vz -= mob.vz * 2.0 * delta;
            } else {
            mob.vx *= 0.9;
            mob.vz *= 0.9;
            }
        }

        if (mob.y < -600) mob.isDead = true;
    });
}

function isInChestDesertCoords(x, z, dim) {
    return dim === 'ch5_garden' && x >= 438 * BLOCK_SIZE && x <= 525 * BLOCK_SIZE && Math.abs(z) <= 45 * BLOCK_SIZE;
}

function canActivatePortalsAtServer(x, z, dim) {
    if (dim === 'dark_world' || dim === 'the_void') return false;
    if (dim === 'ch5_garden') return isInChestDesertCoords(x, z, dim);
    return true;
}

function checkChestDesertPortalLinksServer() {
    const groups = new Map();
    for (const [k, blk] of worldBlocks.entries()) {
        if (!k.endsWith(',the_nether') || blk.type !== 'chest_desert_portal') continue;
        const st = blk.state || {};
        const srcKey = `${Math.round(st.sourceX || 0)},${Math.round(st.sourceY || 0)},${Math.round(st.sourceZ || 0)}`;
        if (!groups.has(srcKey)) groups.set(srcKey, { sx: st.sourceX || 0, sy: st.sourceY || 0, sz: st.sourceZ || 0, blocks: [] });
        const parts = k.split(',');
        groups.get(srcKey).blocks.push({ key: k, x: parseInt(parts[0]), y: parseInt(parts[1]), z: parseInt(parts[2]) });
    }
    if (groups.size === 0) return;

    const updates = [];
    groups.forEach(group => {
        let sourceStillLit = false;
        for (const [k, blk] of worldBlocks.entries()) {
            if (!k.endsWith(',ch5_garden') || blk.type !== 'nether_portal') continue;
            const parts = k.split(',');
            const bx = parseInt(parts[0]), by = parseInt(parts[1]), bz = parseInt(parts[2]);
            if (Math.abs(bx - group.sx) <= 4 * BLOCK_SIZE && Math.abs(by - group.sy) <= 5 * BLOCK_SIZE && Math.abs(bz - group.sz) <= 4 * BLOCK_SIZE) {
                sourceStillLit = true;
                break;
            }
        }
        if (!sourceStillLit) {
            for (const b of group.blocks) {
                worldBlocks.set(b.key, { type: 'nether_portal', state: {} });
                updates.push({ x: b.x, y: b.y, z: b.z, type: 'nether_portal', dim: 'the_nether', state: {} });
            }
        }
    });
    if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
}

function checkNetherPortalServer(x, y, z, dim) {
    if (!canActivatePortalsAtServer(x, z, dim)) return false;
    // Check neighbors to find potential frame start (bottom-left of air gap)
    for(let ox = x - 2*BLOCK_SIZE; ox <= x + 2*BLOCK_SIZE; ox += BLOCK_SIZE) {
        for(let oz = z - 2*BLOCK_SIZE; oz <= z + 2*BLOCK_SIZE; oz += BLOCK_SIZE) {
            for(let oy = y - 1*BLOCK_SIZE; oy <= y + 1*BLOCK_SIZE; oy += BLOCK_SIZE) {
                 if (checkFrame(ox, oy, oz, 1, 0, dim)) { fillNetherPortal(ox, oy, oz, 1, 0, dim); return true; }
                 if (checkFrame(ox, oy, oz, 0, 1, dim)) { fillNetherPortal(ox, oy, oz, 0, 1, dim); return true; }
            }
        }
    }
    return false;
}

function checkFrame(x, y, z, dx, dz, dim) {
    const getKey = (bx, by, bz, d) => `${Math.round(bx)},${Math.round(by)},${Math.round(bz)},${d}`;
    // 2x3 Air
    for(let i=0; i<2; i++) {
        for(let j=0; j<3; j++) {
            const b = worldBlocks.get(getKey(x+(i*dx)*5, y+j*5, z+(i*dz)*5, dim));
            if (b && b.type !== 'air') return false;
        }
    }
    // Obsidian Frame
    for(let i=-1; i<3; i++) { // Top/Bottom
        const bb = worldBlocks.get(getKey(x+(i*dx)*5, y-5, z+(i*dz)*5, dim));
        const bt = worldBlocks.get(getKey(x+(i*dx)*5, y+15, z+(i*dz)*5, dim));
        if (!bb || bb.type !== 'obsidian') return false;
        if (!bt || bt.type !== 'obsidian') return false;
    }
    for(let j=0; j<3; j++) { // Sides
        const b1 = worldBlocks.get(getKey(x-dx*5, y+j*5, z-dz*5, dim));
        const b2 = worldBlocks.get(getKey(x+2*dx*5, y+j*5, z+2*dz*5, dim));
        if (!b1 || b1.type !== 'obsidian') return false;
        if (!b2 || b2.type !== 'obsidian') return false;
    }
    return true;
}

function fillNetherPortal(x, y, z, dx, dz, dim, portalBlockType = 'nether_portal', portalState = {}) {
    for(let i=0; i<2; i++) {
        for(let j=0; j<3; j++) {
            const px = x + (i*dx)*BLOCK_SIZE; const py = y + j*BLOCK_SIZE; const pz = z + (i*dz)*BLOCK_SIZE;
            addBlock(px, py, pz, portalBlockType, dim, { ...portalState });
            broadcast({ type: 'block_update', x: px, y: py, z: pz, blockType: portalBlockType, dim, state: { ...portalState } });
        }
    }
}

// --- PORTAL LINKING SERVER SIDE ---
function findOrGeneratePortal(x, y, z, destDim, fromDim = 'overworld') {
    const isFromChestDesert = (fromDim === 'ch5_garden' && destDim === 'the_nether');
    const ratio = destDim === 'the_nether' ? 0.125 : 8;
    
    // 1. Calc Coords
    let tx = Math.round((x * ratio) / BLOCK_SIZE) * BLOCK_SIZE;
    let tz = Math.round((z * ratio) / BLOCK_SIZE) * BLOCK_SIZE;
    if (isFromChestDesert) {
        // Place linked Chest Desert portal comfortably inside the Nether terrain bounds
        tx = Math.max(-165, Math.min(165, Math.round(((x - 440 * BLOCK_SIZE) * 0.35 + 80) / BLOCK_SIZE) * BLOCK_SIZE));
        tz = Math.max(-165, Math.min(165, tz));
    }
    let ty = Math.max(25, Math.min(y, 120)); // Keep within reasonable bounds
    ty = Math.round(ty / BLOCK_SIZE) * BLOCK_SIZE;

    // 2. Search Existing
    const desiredType = isFromChestDesert ? 'chest_desert_portal' : 'nether_portal';
    if (isFromChestDesert) {
        for (const [k, b] of worldBlocks.entries()) {
            if (!k.endsWith(',the_nether') || b.type !== 'chest_desert_portal') continue;
            const st = b.state || {};
            if (Math.abs((st.sourceX || 0) - x) <= 6 * BLOCK_SIZE && Math.abs((st.sourceZ || 0) - z) <= 6 * BLOCK_SIZE) {
                const parts = k.split(',');
                return { x: parseInt(parts[0]), y: parseInt(parts[1]), z: parseInt(parts[2]) };
            }
        }
    } else {
        const searchRadius = 32 * BLOCK_SIZE;
        for(let sx = tx - searchRadius; sx <= tx + searchRadius; sx += BLOCK_SIZE*2) {
            for(let sz = tz - searchRadius; sz <= tz + searchRadius; sz += BLOCK_SIZE*2) {
                 for (let sy = ty - 20; sy <= ty + 20; sy+=BLOCK_SIZE) {
                     const k = getKey(sx, sy, sz, destDim);
                     const b = worldBlocks.get(k);
                     if (b && b.type === desiredType) {
                         return { x: sx, y: sy, z: sz };
                     }
                 }
            }
        }
    }

    // 3. Generate New
    console.log(`Generating ${desiredType} in ${destDim} at ${tx},${ty},${tz}`);
    
    // Clear Area (Safety)
    for(let ix=-1; ix<=4; ix++) {
        for(let iz=-2; iz<=2; iz++) {
            for(let iy=0; iy<=5; iy++) {
                const px = tx + ix*BLOCK_SIZE; const py = ty + iy*BLOCK_SIZE; const pz = tz + iz*BLOCK_SIZE;
                const k = getKey(px, py, pz, destDim);
                const b = worldBlocks.get(k);
                if (b && b.type !== 'bedrock') {
                     worldBlocks.delete(k);
                     broadcast({ type: 'block_update', x: px, y: py, z: pz, blockType: 'air', dim: destDim });
                }
            }
        }
    }
    // Floor Platform
    for(let ix=-1; ix<=4; ix++) {
        for(let iz=-2; iz<=2; iz++) {
             const px = tx + ix*BLOCK_SIZE; const pz = tz + iz*BLOCK_SIZE;
             addBlock(px, ty - BLOCK_SIZE, pz, 'obsidian', destDim);
             broadcast({ type: 'block_update', x: px, y: ty - BLOCK_SIZE, z: pz, blockType: 'obsidian', dim: destDim });
        }
    }

    // Frame (X-Aligned)
    const frame = [
        [0,0], [1,0], [2,0], [3,0], // Bottom
        [0,4], [1,4], [2,4], [3,4], // Top
        [0,1], [0,2], [0,3],        // Left
        [3,1], [3,2], [3,3]         // Right
    ];
    frame.forEach(p => {
        const px = tx + p[0]*BLOCK_SIZE; const py = ty + p[1]*BLOCK_SIZE;
        addBlock(px, py, tz, 'obsidian', destDim);
        broadcast({ type: 'block_update', x: px, y: py, z: tz, blockType: 'obsidian', dim: destDim });
    });

    // Portal Blocks
    const portalState = isFromChestDesert
        ? { sourceDim: 'ch5_garden', sourceX: Math.round(x), sourceY: Math.round(y), sourceZ: Math.round(z) }
        : {};
    fillNetherPortal(tx + BLOCK_SIZE, ty + BLOCK_SIZE, tz, 1, 0, destDim, desiredType, portalState);

    return { x: tx + BLOCK_SIZE, y: ty + BLOCK_SIZE, z: tz };
}

function checkPortalServer(ox, oy, oz, dim) {
    if (!canActivatePortalsAtServer(ox, oz, dim)) return;
    for(let cx=ox-15; cx<=ox+15; cx+=5) for(let cz=oz-15; cz<=oz+15; cz+=5) {
        let complete=true;
        const frames = [
            {x:-1,z:-2},{x:0,z:-2},{x:1,z:-2},
            {x:-1,z:2},{x:0,z:2},{x:1,z:2},
            {x:-2,z:-1},{x:-2,z:0},{x:-2,z:1},
            {x:2,z:-1},{x:2,z:0},{x:2,z:1}
        ];
        
        for(let f of frames) {
            const k = getKey(cx + f.x*5, oy, cz + f.z*5, dim);
            const blockData = worldBlocks.get(k);
            if(!blockData || blockData.type !== 'end_frame_filled') {
                complete = false;
                break;
            }
        }
        
        if(complete) {
            for(let x=-1; x<=1; x++) for(let z=-1; z<=1; z++) {
                const px = cx+x*5, py = oy, pz = cz+z*5;
                addBlock(px, py, pz, 'portal', dim);
                broadcast({ type: 'block_update', x: px, y: py, z: pz, blockType: 'portal', dim: dim, state: {} });
            }
        }
    }
}

function broadcast(msg) {
    const s = JSON.stringify(msg);
    wss.clients.forEach(c => { if(c.readyState === WebSocket.OPEN) c.send(s); });
}

function getClientById(id) {
    for (const client of wss.clients) {
        if (client.playerId === id) return client;
    }
    return null;
}

function assignHost() {
    if (players.size === 0) {
        hostId = null;
        return;
    }
    if (!hostId || !players.has(hostId)) {
        const nextPlayer = players.keys().next().value;
        hostId = nextPlayer;
        const pData = players.get(hostId);
        pData.mode = 'creative'; 
        pData.health = 20; 
        console.log(`New Host Assigned: ${pData.username} (${hostId})`);
        
        const client = getClientById(hostId);
        if (client) client.send(JSON.stringify({ type: 'gamemode', mode: 'creative', isHost: true }));
    }
}

function getArchetypeForBlock(blockType) {
    if (['wood', 'door'].includes(blockType)) return 'bouncy';
    if (['packed_ice', 'snow_block'].includes(blockType)) return 'sliding';
    if (['leaves', 'crop'].includes(blockType)) return 'floating';
    if (['magma', 'red_mushroom', 'cactus'].includes(blockType)) return 'sticky';
    if (['obsidian', 'stone', 'end_stone', 'netherrack'].includes(blockType)) return 'heavy';
    if (blockType === 'flint_and_steel') return 'explosive';
    return 'default';
}

function getStarterInventory() {
    return {
        'grass': 0, 'dirt': 10, 'stone': 10, 'wood': 10, 
        'leaves': 0, 'sand': 0, 'cactus': 0, 'crop': 0, 'crop_seed': 0, 
        'end_frame': 0, 'eye_of_ender': 0, 'end_stone': 0, 
        'emerald': 0,
        'packed_ice': 0, 'snow_block': 0,
        'netherrack': 0, 'glowstone': 0, 'flint_and_steel': 1,
        'blaze_rod': 0, 'nether_brick': 0, 'spawner': 0,
        'quartz_ore': 0, 'magma': 0, 'red_mushroom': 0, 'quartz': 0, 'gold_nugget': 0,
        'sulfur_block': 0, 'cinnabar': 0, 'potent_sulfur': 0, '2fa_block': 0, 'corrupted_2fa_block': 0,
        'sandstone': 0, 'cobblestone': 0, 'market_awning': 0, 'market_carpet_1': 0, 'market_carpet_2': 0, 'market_sign': 0, 'stick_roof': 0,
        'healing_salve': 0, 'void_charm': 0,
        'lead_flask': 0, 'helium_flask': 0, 'midas_flask': 0, 'martyr_flask': 0,
        'frozen_chest': 0,
        'cherry_leaves': 0, 'lily_pad': 0, 'flower_white': 0, 'flower_pink': 0, 'vine': 0, 
        'chain': 0, 'lantern': 0, 'wooden_slab': 0, 'fence': 0, 'red_carpet': 0, 'void_sign': 0,
        'ice_shard': 0, 'ice_knife': 0, 'determination_flask': 0, 'dark_candy': 0, 'dark_dollar': 0,
        'dark_grass': 0, 'dark_tree_log': 0, 'dark_tree_leaves': 0, 'dark_brick': 0, 'deltarune_chest': 0,
        'cyber_floor': 0, 'cyber_wire': 0, 'cyber_building': 0,
        'radio_chest': 0, 'radio_equalizer': 0,
        'redstone_wire': 0, 'redstone_block': 0, 'button': 0, 'lever': 0, 'redstone_torch': 0,
        'observer': 0, 'pressure_plate': 0, 'auth_plate': 0, 'daylight_detector': 0, 'target_block': 0,
        'chat_detector': 0, 'kromer_toll': 0, 'fluid_sensor': 0, 'void_sensor': 0,
        'midas_plate': 0, 'corruption_sensor': 0,
        'redstone_lamp_amber': 0, 'redstone_lamp_cyan': 0, 'redstone_lamp_magenta': 0,
        'piston': 0, 'fluid_drainer': 0, 'jump_pad': 0, 'note_synth': 0, 'physics_normalizer': 0,
        'spotify_block': 0, 'dispenser': 0, 'crafting_table': 0,
        'garden_pink_grass': 0, 'garden_cliff_stone': 0, 'garden_marble': 0,
        'flower_golden': 0, 'flower_pale': 0, 'garden_wardrobe': 0,
        'feather': 0, 'petal_feather': 0, 'iron_ingot': 0, 'iron_sword': 0, 'iron_pickaxe': 0,
        'iron_door': 0, 'ivory_door': 0,
        'unbreakable_stone': 0, 'mysterious_statue': 0,
        'jungle_dark_grass': 0, 'jungle_dark_brick': 0, 'jungle_stair_slate': 0,
        'jungle_tree_log': 0, 'jungle_tree_leaves': 0, 'jungle_charm': 0,
        'great_hammer': 0, 'marble_hanging_sign': 0, 'emerald_token': 0,
        'bow': 0, 'arrow': 0, 'bone': 0,
        'weakness_flask': 0, 'jumpless_flask': 0, 'pain_flask': 0, 'empty_flask': 0,
        'glitch_block': 0, 'target_block': 0, 'lapis': 0,
        'condensed_lapis': 0, 'enchanting_table': 0,
        'void_turf': 0, 'void_soil': 0, 'void_sand': 0, 'void_water': 0,
        'void_lily_pad': 0, 'void_blossom': 0, 'void_log': 0, 'void_leaves': 0,
        'void_carpet': 0, 'void_chest': 0, 'void_shard': 0, 'void_flask': 0, 'void_compass': 0,
        ...Object.fromEntries(Object.keys(REGISTERED_ENCHANT_ITEMS_SERVER).map(k => [k, 0]))
    };
}

function protectImmortalPartyMob(mob) {
    if (!mob || (mob.type !== 'ralsei' && mob.type !== 'owca')) return mob;
    let _health = typeof mob.health === 'number' ? Math.max(0, mob.health) : (mob.type === 'ralsei' ? 50 : 30);
    Object.defineProperty(mob, 'health', {
        enumerable: true,
        configurable: true,
        get() { return _health; },
        set(v) { _health = Math.max(0, Number(v) || 0); }
    });
    Object.defineProperty(mob, 'isDead', {
        enumerable: true,
        configurable: true,
        get() { return false; },
        set(v) {
            if (v) _health = 0;
        }
    });
    return mob;
}

function grantMobKillDropsServer(m, killerPlayer) {
    if (!m || !killerPlayer || killerPlayer.mode !== 'survival') return;
    let changed = false;
    if (m.type === 'blaze' && Math.random() > 0.5) {
        killerPlayer.inventory['blaze_rod'] = (killerPlayer.inventory['blaze_rod'] || 0) + 1;
        changed = true;
    } else if (m.type === 'pigman' && Math.random() > 0.5) {
        killerPlayer.inventory['gold_nugget'] = (killerPlayer.inventory['gold_nugget'] || 0) + 1;
        changed = true;
    } else if (m.type === 'chicken' && Math.random() < 0.5) {
        killerPlayer.inventory['feather'] = (killerPlayer.inventory['feather'] || 0) + 1;
        changed = true;
    } else if (m.type === 'flower_chicken') {
        killerPlayer.inventory['petal_feather'] = (killerPlayer.inventory['petal_feather'] || 0) + 1;
        changed = true;
    } else if (m.type === 'diddy') {
        if (m.isRedstone) killerPlayer.inventory['redstone_block'] = (killerPlayer.inventory['redstone_block'] || 0) + 4;
        else killerPlayer.inventory['eye_of_ender'] = (killerPlayer.inventory['eye_of_ender'] || 0) + 1;
        changed = true;
    } else if (m.type === 'skeleton' || m.type === 'parched') {
        killerPlayer.inventory['bone'] = (killerPlayer.inventory['bone'] || 0) + 1 + (Math.random() < 0.5 ? 1 : 0);
        killerPlayer.inventory['arrow'] = (killerPlayer.inventory['arrow'] || 0) + 1 + (Math.random() < 0.5 ? 1 : 0);
        changed = true;
    }
    if (changed) {
        const sClient = getClientById(killerPlayer.id);
        if (sClient) sClient.send(JSON.stringify({ type: 'inventory_update', inventory: killerPlayer.inventory }));
    }
}

// --- DECLARATIVE CRAFTING RECIPE ENGINE ---
const CRAFTING_RECIPES = [
    // Redstone Dust
    { type: 'shapeless', ingredients: ['redstone_block'], result: { item: 'redstone_wire', count: 9 } },

    // Redstone Inputs
    { type: 'shaped', pattern: ['S', 'R'], key: { S: 'stone', R: 'redstone_wire' }, result: { item: 'button', count: 2 } },
    { type: 'shaped', pattern: ['W', 'R', 'S'], key: { W: 'wood', R: 'redstone_wire', S: 'stone' }, result: { item: 'lever', count: 1 } },
    { type: 'shaped', pattern: ['R', 'W'], key: { R: 'redstone_wire', W: 'wood' }, result: { item: 'redstone_torch', count: 2 } },
    { type: 'shaped', pattern: ['SRS'], key: { S: 'stone', R: 'redstone_wire' }, result: { item: 'pressure_plate', count: 1 } },
    { type: 'shaped', pattern: ['SSS', 'RRQ', 'SSS'], key: { S: 'stone', R: 'redstone_wire', Q: 'quartz' }, result: { item: 'observer', count: 1 } },
    { type: 'shaped', pattern: ['QQQ', 'RRR', 'WWW'], key: { Q: 'quartz', R: 'redstone_wire', W: 'wood' }, result: { item: 'daylight_detector', count: 1 } },
    { type: 'shaped', pattern: [' R ', 'RSR', ' R '], key: { R: 'redstone_wire', S: 'sand' }, result: { item: 'target_block', count: 1 } },
    { type: 'shaped', pattern: ['2', 'P'], key: { '2': '2fa_block', P: 'pressure_plate' }, result: { item: 'auth_plate', count: 1 } },
    { type: 'shaped', pattern: ['G', 'P'], key: { G: 'gold_nugget', P: 'pressure_plate' }, result: { item: 'midas_plate', count: 1 } },
    { type: 'shaped', pattern: ['SSS', 'RVR', 'SSS'], key: { S: 'stone', R: 'redstone_wire', V: 'void_sign' }, result: { item: 'chat_detector', count: 1 } },
    { type: 'shaped', pattern: ['SRS', 'RDR', 'SRS'], key: { S: 'stone', R: 'redstone_wire', D: 'dark_dollar' }, result: { item: 'kromer_toll', count: 1 } },
    { type: 'shaped', pattern: ['SCS', 'R R', 'SCS'], key: { S: 'stone', C: 'packed_ice', R: 'redstone_wire' }, result: { item: 'fluid_sensor', count: 1 } },
    { type: 'shaped', pattern: ['ORO', 'RCR', 'ORO'], key: { O: 'obsidian', R: 'redstone_wire', C: 'end_stone' }, result: { item: 'void_sensor', count: 1 } },
    { type: 'shaped', pattern: ['C', 'R'], key: { C: 'corrupted_2fa_block', R: 'redstone_wire' }, result: { item: 'corruption_sensor', count: 1 } },

    // Redstone Outputs, Doors & Signs
    { type: 'shaped', pattern: ['C C', 'MMM'], key: { C: 'chain', M: 'garden_marble' }, result: { item: 'marble_hanging_sign', count: 2 } },
    { type: 'shaped', pattern: [' I ', 'IDI', ' I '], key: { I: 'iron_ingot', D: 'door' }, result: { item: 'iron_door', count: 1 } },
    { type: 'shaped', pattern: [' R ', 'RGR', ' R '], key: { R: 'redstone_wire', G: 'glowstone' }, result: { item: 'redstone_lamp_amber', count: 1 } },
    { type: 'shaped', pattern: [' R ', 'RIR', ' R '], key: { R: 'redstone_wire', I: 'ice_shard' }, result: { item: 'redstone_lamp_cyan', count: 1 } },
    { type: 'shaped', pattern: [' R ', 'RMR', ' R '], key: { R: 'redstone_wire', M: 'red_mushroom' }, result: { item: 'redstone_lamp_magenta', count: 1 } },
    { type: 'shaped', pattern: ['WWW', 'SRS', 'SSS'], key: { W: 'wood', S: 'stone', R: 'redstone_wire' }, result: { item: 'piston', count: 1 } },
    { type: 'shaped', pattern: ['SSS', 'S R', 'SSS'], key: { S: 'stone', R: 'redstone_wire' }, result: { item: 'dispenser', count: 1 } },
    { type: 'shaped', pattern: ['SPS', 'RGR', 'SPS'], key: { S: 'stone', P: 'packed_ice', R: 'redstone_wire', G: 'gold_nugget' }, result: { item: 'fluid_drainer', count: 1 } },
    { type: 'shaped', pattern: ['WWW', 'WER', 'WWW'], key: { W: 'wood', E: 'emerald', R: 'redstone_wire' }, result: { item: 'spotify_block', count: 1 } },
    { type: 'shaped', pattern: ['EEE', 'SRS', 'SSS'], key: { E: 'emerald', S: 'stone', R: 'redstone_wire' }, result: { item: 'jump_pad', count: 1 } },
    { type: 'shaped', pattern: ['WWW', 'WRW', 'WWW'], key: { W: 'wood', R: 'redstone_wire' }, result: { item: 'note_synth', count: 1 } },
    { type: 'shaped', pattern: ['OPO', 'RIR', 'OPO'], key: { O: 'obsidian', P: 'packed_ice', R: 'redstone_wire', I: 'ice_shard' }, result: { item: 'physics_normalizer', count: 1 } }
];

function matchCraftingRecipe(grid3x3) {
    if (!Array.isArray(grid3x3) || grid3x3.length !== 9) return null;
    const items = grid3x3.map(c => (typeof c === 'string' ? c : (c && c.item ? c.item : null)));

    let minR = 3, maxR = -1, minC = 3, maxC = -1;
    const nonNull = [];
    for (let i = 0; i < 9; i++) {
        if (items[i]) {
            const r = Math.floor(i / 3), c = i % 3;
            if (r < minR) minR = r; if (r > maxR) maxR = r;
            if (c < minC) minC = c; if (c > maxC) maxC = c;
            nonNull.push(items[i]);
        }
    }
    if (nonNull.length === 0) return null;

    const sortedGrid = [...nonNull].sort();
    const gridH = maxR - minR + 1;
    const gridW = maxC - minC + 1;

    for (const recipe of CRAFTING_RECIPES) {
        if (recipe.type === 'shapeless') {
            if (nonNull.length !== recipe.ingredients.length) continue;
            const sortedIng = [...recipe.ingredients].sort();
            let ok = true;
            for (let i = 0; i < sortedIng.length; i++) {
                if (sortedGrid[i] !== sortedIng[i]) { ok = false; break; }
            }
            if (ok) return { item: recipe.result.item, count: recipe.result.count };
        } else if (recipe.type === 'shaped') {
            const pat = recipe.pattern;
            let pMinR = pat.length, pMaxR = -1, pMinC = 99, pMaxC = -1;
            for (let r = 0; r < pat.length; r++) {
                for (let c = 0; c < pat[r].length; c++) {
                    if (pat[r][c] !== ' ') {
                        if (r < pMinR) pMinR = r; if (r > pMaxR) pMaxR = r;
                        if (c < pMinC) pMinC = c; if (c > pMaxC) pMaxC = c;
                    }
                }
            }
            if (pMaxR < 0) continue;
            const patH = pMaxR - pMinR + 1;
            const patW = pMaxC - pMinC + 1;
            if (gridH !== patH || gridW !== patW) continue;

            let ok = true;
            for (let r = 0; r < patH && ok; r++) {
                for (let c = 0; c < patW; c++) {
                    const ch = pat[pMinR + r][pMinC + c] || ' ';
                    const expected = ch === ' ' ? null : (recipe.key[ch] || null);
                    const actual = items[(minR + r) * 3 + (minC + c)];
                    if (actual !== expected) { ok = false; break; }
                }
            }
            if (ok) return { item: recipe.result.item, count: recipe.result.count };
        }
    }
    return null;
}

wss.on('connection', ws => {
    const id = Math.random().toString(36).substr(2, 9);
    ws.playerId = id;

    let mode = 'survival';
    if (players.size === 0) {
        mode = 'creative';
        hostId = id;
    }

    // Placeholder initial state. Will be overwritten on join if restoring a session.
    let initialPlayer = { 
        id: id, sessionId: Math.random().toString(36).substr(2, 9),
        x: 0, y: 60, z: 0, dim: 'overworld', username: 'Guest', mode: mode,
        health: 20, maxHealth: 20, inventory: getStarterInventory(), lastDamageTime: 0,
        authenticated: false
    };
    players.set(id, initialPlayer);

    ws.on('message', msg => {
        try {
            const d = JSON.parse(msg);
            let p = players.get(id);
            
            if(d.type === 'join') {
                if (!disableVersionCheck && d.version !== SERVER_VERSION) {
                    ws.send(JSON.stringify({ type: 'kick', message: `Client version mismatch! Server requires v${SERVER_VERSION}. Please update your game.` }));
                    setTimeout(() => ws.close(), 100);
                    return;
                }

                // Check if this is a reconnecting client post-anomaly or normal restart
                let recoveredSessionId = null;
                if (d.sessionId && pendingSessions.has(d.sessionId)) {
                    recoveredSessionId = d.sessionId;
                } else {
                    // Fallback: match by username for normal server restarts
                    for (const [sId, sData] of pendingSessions.entries()) {
                        if (sData.username === d.username) {
                            recoveredSessionId = sId;
                            break;
                        }
                    }
                }

                if (recoveredSessionId) {
                    const savedPlayer = pendingSessions.get(recoveredSessionId);
                    const oldId = savedPlayer.id;
                    savedPlayer.id = id;
                    savedPlayer.username = d.username;
                    savedPlayer.inventory = mergeStarterInventory(savedPlayer.inventory);
                    players.set(id, savedPlayer);
                    pendingSessions.delete(recoveredSessionId);
                    p = savedPlayer; // Update reference

                    // Rebind persisted Deltarune party members (Owca & Ralsei) to the player's new socket ID
                    mobs.forEach(m => {
                        if ((m.type === 'owca' || m.type === 'ralsei') && !m.isDead) {
                            if (m.ownerSessionId === savedPlayer.sessionId || (oldId && m.ownerId === oldId)) {
                                m.ownerId = id;
                                m.ownerSessionId = savedPlayer.sessionId;
                            }
                        }
                    });
                    
                    if (hostSessionId === recoveredSessionId) hostId = id;
                    console.log(`${d.username} reconnected and restored their state.`);
                } else {
                    p.username = d.username;
                    p.inventory = mergeStarterInventory(p.inventory);
                    console.log(`${d.username} joined as ${p.mode}`);
                }
                
                ws.send(JSON.stringify({
                    type: 'gamemode',
                    mode: p.mode,
                    isHost: (id === hostId)
                }));
                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                ws.send(JSON.stringify({ type: 'status_sync', authenticated: p.authenticated, regenTimer: p.regenTimer || 0, voidWalkerTimer: p.voidWalkerTimer || 0, immovableTimer: p.immovableTimer || 0, heliumTimer: p.heliumTimer || 0, midasTimer: p.midasTimer || 0 }));
                ws.send(JSON.stringify({
                    type: 'hotbar_sync',
                    hotbarConfig: (recoveredSessionId && Array.isArray(p.hotbarConfig)) ? p.hotbarConfig : null,
                    selectedSlot: (recoveredSessionId && typeof p.selectedHotbarSlot === 'number') ? p.selectedHotbarSlot : 0,
                    isNewPlayer: !recoveredSessionId
                }));
                ws.send(JSON.stringify({
                    type: 'ch5_save_point_sync',
                    savePoint: p.ch5SavePoint || null
                }));
                ws.send(JSON.stringify({
                    type: 'ch5_vault_sync',
                    hammerSwinging: !!ch5GardenCutsceneState.hammerSwinging,
                    stashCutsceneStarted: !!ch5GardenCutsceneState.stashCutsceneStarted,
                    hammerOverloadStarted: !!ch5GardenCutsceneState.hammerOverloadStarted,
                    hammerBrokenOff: !!ch5GardenCutsceneState.hammerBrokenOff,
                    turkAiFixed: !!turkAiFixed,
                    colosseumIntroStarted: !!ch5GardenCutsceneState.colosseumIntroStarted,
                    colosseumTotemStarted: !!ch5GardenCutsceneState.colosseumTotemStarted,
                    colosseumWeaverSpawned: !!ch5GardenCutsceneState.colosseumWeaverSpawned,
                    colosseumBeamGone: !!ch5GardenCutsceneState.colosseumBeamGone,
                    spamtonDefeated: !!spamtonDefeated,
                    turkAiLapisGiven: !!turkAiLapisGiven,
                    voidCathedralPos: voidCathedralPos || null,
                    mercatorRoomPhase: ch5MercatorRoomState.phase,
                    leftCh5ViaDesertPortal: !!(p.leftCh5ViaDesertPortal || p.enteredEndFromCh5)
                }));
                ws.send(JSON.stringify({
                    type: 'chest_desert_sync',
                    tier: p.chestDesertTier || 1,
                    deposits: { wood: 0, stone: 0, iron_ingot: 0, sandstone: 0, iron_pickaxe: 0, ...(p.chestDesertDeposits || {}) },
                    introSeen: !!p.chestDesertIntroSeen,
                    enteredEndFromCh5: !!p.enteredEndFromCh5
                }));
                const playerHasOwca = mobs.some(m => m.type === 'owca' && !m.isDead && (m.ownerId === p.id || m.ownerSessionId === p.sessionId));
                const playerHasRalsei = mobs.some(m => m.type === 'ralsei' && m.inParty && !m.isDead && (m.ownerId === p.id || m.ownerSessionId === p.sessionId));
                ws.send(JSON.stringify({
                    type: 'player_prefs_sync',
                    useSpotifyOST: !!p.useSpotifyOST,
                    partyState: { hasOwca: playerHasOwca, hasRalsei: playerHasRalsei },
                    deltaruneCompletedWithOwca: !!p.deltaruneCompletedWithOwca
                }));

                let packets = [];
                for (const [key, blockData] of worldBlocks) {
                    const keySplit = key.split(',');
                    packets.push({ 
                        type: "block_update", 
                        x: parseInt(keySplit[0]), 
                        y: parseInt(keySplit[1]), 
                        z: parseInt(keySplit[2]), 
                        blockType: blockData.type,
                        state: blockData.state,
                        dim: keySplit[3] 
                    });
                }
                ws.send(JSON.stringify({ type: "bulk_packet", packets }))
                ws.send(JSON.stringify({
                    type: "world_ready",
                    spawn: {
                        x: typeof p.x === 'number' ? p.x : 0,
                        y: typeof p.y === 'number' ? p.y : 60,
                        z: typeof p.z === 'number' ? p.z : 0,
                        dim: p.dim || 'overworld',
                        yaw: typeof p.yaw === 'number' ? p.yaw : 0,
                        restored: !!recoveredSessionId
                    }
                }));
            }

            if (d.type === 'set_spotify_ost') {
                if (p) p.useSpotifyOST = !!d.enabled;
            }

            if (d.type === 'hotbar_update') {
                if (p) {
                    if (Array.isArray(d.hotbarConfig) && d.hotbarConfig.length >= 9) {
                        p.hotbarConfig = d.hotbarConfig.slice(0, 10).map(item => typeof item === 'string' ? item : 'grass');
                    }
                    if (typeof d.selectedSlot === 'number' && d.selectedSlot >= 0 && d.selectedSlot <= 9) {
                        p.selectedHotbarSlot = Math.floor(d.selectedSlot);
                    }
                }
            }

            if (d.type === 'deposit_desert_chest') {
                if (p && p.dim === 'ch5_garden') {
                    const k = getKey(d.x, d.y, d.z, 'ch5_garden');
                    const blk = worldBlocks.get(k);
                    if (!blk || blk.type !== 'giant_chest') return;
                    if (Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) > 12 * BLOCK_SIZE) return;

                    p.chestDesertTier = p.chestDesertTier || 1;
                    p.chestDesertDeposits = {
                        wood: 0, stone: 0, iron_ingot: 0, sandstone: 0, iron_pickaxe: 0,
                        t4_iron_ingot: 0, pressure_plate: 0, lapis: 0,
                        ...(p.chestDesertDeposits || {})
                    };
                    const dep = p.chestDesertDeposits;

                    if (p.chestDesertTier >= 4) {
                        ws.send(JSON.stringify({
                            type: 'desert_chest_progress',
                            tier: p.chestDesertTier,
                            deposits: dep,
                            message: 'Already at Tier 4! Receiving Lapis, Emeralds, Emerald Tokens & more.'
                        }));
                        return;
                    }

                    const tier = p.chestDesertTier;
                    const req = tier === 1 ? CHEST_DESERT_TIER2_REQ : (tier === 2 ? CHEST_DESERT_TIER3_REQ : CHEST_DESERT_TIER4_REQ);
                    const order = tier === 1 ? ['wood', 'stone'] : (tier === 2 ? ['iron_ingot', 'sandstone', 'iron_pickaxe'] : ['iron_ingot', 'pressure_plate', 'lapis']);
                    const depKey = (it) => (tier === 3 && it === 'iron_ingot') ? 't4_iron_ingot' : it;
                    const labels = { wood: 'Wood', stone: 'Stone', iron_ingot: 'Iron Ingot', sandstone: 'Sandstone', iron_pickaxe: 'Iron Pickaxe', pressure_plate: 'Pressure Plate', lapis: 'Lapis' };

                    const getNeed = (it) => Math.max(0, req[it] - (dep[depKey(it)] || 0));
                    const getItemForReq = (it) => findBestDepositItemServer(it, d.heldItem, p.inventory, p.mode === 'creative');
                    const getAvail = (it) => {
                        const actual = getItemForReq(it);
                        if (!actual) return 0;
                        return p.mode === 'creative' ? getNeed(it) : (p.inventory[actual] || 0);
                    };

                    let chosen = null;
                    const heldBase = getBaseItemTypeServer(d.heldItem);
                    if (order.includes(heldBase) && getNeed(heldBase) > 0 && getAvail(heldBase) > 0) {
                        chosen = heldBase;
                    } else {
                        for (const it of order) {
                            if (getNeed(it) > 0 && getAvail(it) > 0) { chosen = it; break; }
                        }
                    }

                    const progressStr = order.map(it => `${labels[it]}: ${dep[depKey(it)] || 0}/${req[it]}`).join(' | ');
                    if (!chosen) {
                        ws.send(JSON.stringify({
                            type: 'desert_chest_progress',
                            tier: p.chestDesertTier,
                            deposits: dep,
                            rejected: true,
                            message: `Tier ${p.chestDesertTier + 1} needs: ${progressStr}`
                        }));
                        return;
                    }

                    const actualItem = getItemForReq(chosen);
                    const amt = d.depositAll ? Math.min(getNeed(chosen), getAvail(chosen)) : 1;
                    if (p.mode === 'survival') {
                        p.inventory[actualItem] -= amt;
                        ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    }
                    dep[depKey(chosen)] = (dep[depKey(chosen)] || 0) + amt;

                    const reachedNext = order.every(it => (dep[depKey(it)] || 0) >= req[it]);
                    if (reachedNext) {
                        p.chestDesertTier++;
                        ws.send(JSON.stringify({
                            type: 'desert_tier_up',
                            tier: p.chestDesertTier,
                            deposits: dep
                        }));
                    } else {
                        const updatedStr = order.map(it => `${labels[it]}: ${dep[depKey(it)] || 0}/${req[it]}`).join(' | ');
                        ws.send(JSON.stringify({
                            type: 'desert_chest_progress',
                            tier: p.chestDesertTier,
                            deposits: dep,
                            depositedItem: chosen,
                            depositedCount: amt,
                            message: `Deposited ${amt}x ${labels[chosen]} — ${updatedStr}`
                        }));
                    }
                }
            }

            if (d.type === 'interact_mysterious_statue') {
                if (p && p.dim === 'ch5_garden') {
                    const k = getKey(d.x, d.y, d.z, 'ch5_garden');
                    const blk = worldBlocks.get(k);
                    if (!blk || blk.type !== 'mysterious_statue') return;
                    if (Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) > 10 * BLOCK_SIZE) return;

                    const hasFeather = p.mode === 'creative' || (p.inventory['petal_feather'] || 0) > 0;
                    const firstPt = CH5_JUNGLE_PARKOUR_PADS[0];
                    const isParkourCurrentlyShown = worldBlocks.has(getKey(firstPt.gx * BLOCK_SIZE, firstPt.gy * BLOCK_SIZE, firstPt.gz * BLOCK_SIZE, 'ch5_garden'));

                    if (!hasFeather && !isParkourCurrentlyShown) {
                        ws.send(JSON.stringify({
                            type: 'deltarune_text',
                            text: [
                                "* (An ancient stone statue gazes across the dark void...)",
                                "* (A delicate plume-shaped recess is carved into its pedestal. It doesn't respond.)"
                            ]
                        }));
                        return;
                    }

                    const firstTime = !ch5GardenCutsceneState.parkourEverActivated && !isParkourCurrentlyShown;
                    ch5GardenCutsceneState.parkourEverActivated = true;
                    const nowActive = toggleCh5JungleParkourServer();

                    broadcastToDimension('ch5_garden', {
                        type: 'ch5_parkour_status',
                        active: nowActive,
                        firstTime: firstTime && nowActive
                    });
                }
            }

            if (d.type === 'interact_great_hammer') {
                if (p && p.dim === 'ch5_garden') {
                    const k = getKey(d.x, d.y, d.z, 'ch5_garden');
                    const blk = worldBlocks.get(k);
                    if (blk && blk.type === 'great_hammer' && Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) <= 12 * BLOCK_SIZE) {
                        startCh5StashCutsceneServer(p);
                    }
                }
            }

            if (d.type === 'ch5_stash_phase') {
                if (p && p.dim === 'ch5_garden' && ch5GardenCutsceneState.stashCutsceneStarted) {
                    if (d.phase === 'breach') commitCh5StashWallBreachServer();
                    else if (d.phase === 'finish') commitCh5StashDebrisServer();
                }
            }

            if (d.type === 'ch5_hammer_overload_phase') {
                if (p && p.dim === 'ch5_garden' && ch5GardenCutsceneState.hammerOverloadStarted) {
                    if (d.phase === 'shatter') commitCh5EmeraldShatterServer();
                }
            }

            if (d.type === 'hammer_hit_player') {
                if (p && p.dim === 'ch5_garden' && p.mode === 'survival' && ch5GardenCutsceneState.hammerSwinging) {
                    const now = performance.now();
                    if (now - (p.lastDamageTime || 0) > 750) {
                        p.lastDamageTime = now;
                        p.health -= 4;
                        ws.send(JSON.stringify({ type: 'damage', health: p.health }));
                        if (p.health <= 0) {
                            const rp = getCh5RespawnPos(p);
                            p.health = 20;
                            p.x = rp.x; p.y = rp.y; p.z = rp.z;
                            ws.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                        }
                    }
                }
            }

            if (d.type === 'interact_save_point') {
                if (p && p.dim === 'ch5_garden') {
                    const k = getKey(d.x, d.y, d.z, 'ch5_garden');
                    const blk = worldBlocks.get(k);
                    if (blk && blk.type === 'save_point' && Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) <= 10 * BLOCK_SIZE) {
                        p.ch5SavePoint = { x: d.x, y: d.y + 10, z: d.z };
                        mobs.forEach(m => {
                            if ((m.type === 'ralsei' || m.type === 'owca') && (m.ownerId === p.id || (!m.ownerId && m.dim === p.dim))) {
                                m.health = m.type === 'ralsei' ? 50 : 30;
                                broadcast({ type: 'entity_update', mob: m });
                            }
                        });
                        ws.send(JSON.stringify({ type: 'ch5_save_point_sync', savePoint: p.ch5SavePoint }));
                        ws.send(JSON.stringify({
                            type: 'deltarune_text',
                            text: [
                                "* (The golden light of the Garden shines within you.)",
                                "* (Your party's HP was fully restored, and your respawn point in Chapter 5 has been updated.)"
                            ]
                        }));
                    }
                }
            }

            if(d.type === 'move') { 
                if(p) {
                    p.x=d.x; p.y=d.y; p.z=d.z; p.yaw=d.yaw; p.dim=d.dim;
                    if (typeof d.inCutscene === 'boolean') p.inCutscene = d.inCutscene;
                } 
            }

            if (d.type === 'player_cutscene_state') {
                if (p) p.inCutscene = !!d.active;
            }

            if (d.type === 'set_gamemode') {
                if (d.mode !== 'survival') return;
                p.mode = 'survival';
                p.health = Math.max(1, p.health || 20);
                ws.send(JSON.stringify({ type: 'gamemode', mode: 'survival', isHost: (id === hostId) }));
                ws.send(JSON.stringify({ type: 'damage', health: p.health }));
            }

            if (d.type === 'chat') {
                if (!p || !p.username) return;
                const message = (d.message || '').toString().trim().slice(0, 140);
                if (!message) return;
                
                broadcast({ type: 'chat', username: p.username, message });
                
                // Trigger nearby Chat Detectors
                let changed = false;
                for (let k of redstoneRegistry) {
                    const b = worldBlocks.get(k);
                    if (b && b.type === 'chat_detector' && k.endsWith(p.dim)) {
                        const parts = k.split(',');
                        const bx = parseInt(parts[0]), by = parseInt(parts[1]), bz = parseInt(parts[2]);
                        if (Math.hypot(p.x - bx, p.y - by, p.z - bz) < 20 * BLOCK_SIZE) {
                            b.state = b.state || {};
                            b.state.active = true;
                            b.state.timer = 2.0;
                            broadcast({ type: 'block_update', x: bx, y: by, z: bz, blockType: 'chat_detector', state: b.state, dim: p.dim });
                            changed = true;
                        }
                    }
                }
                if (changed) scheduleRedstoneUpdate(p.dim);
            }

            if(d.type === 'block_place') {
                if (d.dim === 'the_void' && Math.round(d.y) <= 0) return; // Cannot place inside or below y=0 bedrock in the_void
                if (UNPLACEABLE_SERVER_ITEMS.has(d.blockType)) return;
                if (p.mode === 'survival') {
                    if (p.inventory[d.blockType] && p.inventory[d.blockType] > 0) {
                        p.inventory[d.blockType]--;
                        ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    } else {
                        return; 
                    }
                }

                const placeState = d.state ? { ...d.state } : {};
                if (d.blockType === 'dispenser') {
                    if (!placeState.facing) placeState.facing = 'north';
                    if (!Array.isArray(placeState.slots) || placeState.slots.length !== 9) placeState.slots = Array(9).fill(null);
                }
                addBlock(d.x, d.y, d.z, d.blockType, d.dim, placeState);
                broadcast({ type:'block_update', x:d.x, y:d.y, z:d.z, blockType:d.blockType, dim:d.dim, state: placeState });

                if (d.blockType === 'obsidian') {
                    trySummonDiddyGolemServer(d.x, d.y, d.z, d.dim);
                }
                if (d.blockType === 'redstone_block') {
                    trySummonRedstoneGolemServer(d.x, d.y, d.z, d.dim);
                }
                
                // Register Spawner if placed by player
                if (d.blockType === 'spawner') {
                    const inChestDesert = bx >= 438 * BLOCK_SIZE && bx <= 525 * BLOCK_SIZE && Math.abs(bz) <= 45 * BLOCK_SIZE;
                    const mType = (d.state && d.state.type)
                        ? d.state.type
                        : (p.dim === 'the_nether'
                            ? 'blaze'
                            : (p.dim === 'ch5_garden'
                                ? (inChestDesert ? 'parched' : 'blaze')
                                : (bx < -600 ? 'frostbound' : 'zombie')));
                    spawners.push({ x: bx, y: by, z: bz, dim: p.dim, timer: 0, mobType: mType });
                }

                if(d.blockType === 'end_frame_filled') checkPortalServer(d.x, d.y, d.z, d.dim);

                scheduleRedstoneUpdate(d.dim);

                triggerObservers(d.x, d.y, d.z, d.dim);

                // SCHEDULE FLUID UPDATE
                if (isFluidBlockType(d.blockType)) scheduleFluidUpdate(d.x, d.y, d.z, d.dim); 
                wakeNeighbors(d.x, d.y, d.z, d.dim); 
                checkMarketQuestServer(d.dim);
                if (d.dim === 'ch5_garden') checkCh5HammerPedestalsServer(p);
            }

            if (d.type === 'interact_redstone') {
                const k = getKey(d.x, d.y, d.z, d.dim);
                const block = worldBlocks.get(k);
                if (block) {
                    if (block.type === 'lever') {
                        block.state = block.state || {};
                        block.state.active = !block.state.active;
                        broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                        scheduleRedstoneUpdate(d.dim);
                    } else if (block.type === 'button') {
                        block.state = block.state || {};
                        if (!block.state.active) {
                            block.state.active = true;
                            broadcast({ type: 'block_update', x: d.x, y: d.y, z: d.z, blockType: 'button', dim: d.dim, state: block.state });
                            scheduleRedstoneUpdate(d.dim);
                            setTimeout(() => {
                                const b = worldBlocks.get(k);
                                if (b && b.type === 'button') {
                                    b.state.active = false;
                                    broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: b.state });
                                    scheduleRedstoneUpdate(d.dim);
                                }
                            }, 1500);
                        }
                    } else if (block.type === 'target_block') {
                        block.state = block.state || {};
                        block.state.active = true;
                        block.state.timer = 1.5;
                        broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                        scheduleRedstoneUpdate(d.dim);
                    } else if (block.type === 'kromer_toll') {
                        if (!block.state?.active && (p.mode === 'creative' || p.inventory['dark_dollar'] > 0)) {
                            if (p.mode === 'survival') {
                                p.inventory['dark_dollar']--;
                                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                            }
                            block.state = block.state || {};
                            block.state.active = true;
                            block.state.timer = 5.0;
                            broadcast({ type: 'block_update', x: d.x, y: d.y, z: d.z, blockType: 'kromer_toll', dim: d.dim, state: block.state });
                            scheduleRedstoneUpdate(d.dim);
                        }
                    } else if (block.type === 'note_synth') {
                        block.state = block.state || {};
                        block.state.note = ((block.state.note || 0) + 1) % 12;
                        const inst = getNoteSynthInstrumentServer(d.x, d.y, d.z, d.dim);
                        broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                        broadcast({ type: 'play_note_synth', x: d.x, y: d.y, z: d.z, dim: d.dim, note: block.state.note, instrument: inst });
                        ws.send(JSON.stringify({ type: 'chat', username: 'NOTE SYNTH', message: `Tuned to ${NOTE_NAMES[block.state.note]} (${inst})` }));
                    } else if (block.type === 'garden_wardrobe') {
                        const idx = Math.max(0, Math.min(3, block.state?.wardrobeIndex || 0));
                        ws.send(JSON.stringify({ type: 'deltarune_text', text: WARDROBE_LANE_LINES[idx] }));
                    }
                }
            }

            if (d.type === 'ch5_trigger_cannon_cutscene') {
                if (p && p.dim === 'ch5_garden') startCh5CannonCutsceneServer();
            }

            if (d.type === 'ch5_finish_cutscene_open_gate') {
                if (p && p.dim === 'ch5_garden') openCh5GardenGateServer();
            }

            if (d.type === 'ch5_mercator_trigger_ambush') {
                if (p && p.dim === 'ch5_garden') {
                    startCh5MercatorAmbushServer(p);
                }
            }

            if (d.type === 'ch5_start_spamton_battle') {
                if (p && p.dim === 'ch5_garden') {
                    const spMob = mobs.find(m => m.type === 'spamton' && m.dim === 'ch5_garden' && !m.isDead);
                    if (spMob && (!spMob.battle || !spMob.battle.active)) {
                        ch5GardenCutsceneState.spamtonIntroActive = false;
                        spMob.spamtonRawDmg = 0;
                        spMob.health = SPAMTON_MAX_HP;
                        const designated = ch5GardenCutsceneState.spamtonTargetPlayerId ? players.get(ch5GardenCutsceneState.spamtonTargetPlayerId) : null;
                        const battlePlayer = (designated && designated.dim === 'ch5_garden' && designated.health > 0) ? designated : p;
                        startDeltaruneBattle(spMob, battlePlayer);
                    }
                }
            }

            if (d.type === 'ch5_start_mercator_battle') {
                if (p && p.dim === 'ch5_garden' && (ch5MercatorRoomState.phase === 'ready_for_battle' || ch5MercatorRoomState.phase === 'mercator_leap')) {
                    const bossM = mobs.find(m => m.type === 'mercator' && m.dim === 'ch5_garden' && m.isCh5BossMercator && !m.isDead);
                    if (bossM && (!bossM.battle || !bossM.battle.active)) {
                        bossM.x = 517 * BLOCK_SIZE;
                        bossM.y = 5 * BLOCK_SIZE;
                        bossM.z = -372 * BLOCK_SIZE;
                        ch5MercatorRoomState.phase = 'battle';
                        const designated = ch5MercatorRoomState.targetPlayerId ? players.get(ch5MercatorRoomState.targetPlayerId) : null;
                        const battlePlayer = (designated && designated.dim === 'ch5_garden' && designated.health > 0) ? designated : p;
                        startDeltaruneBattle(bossM, battlePlayer);
                    }
                }
            }

            if (d.type === 'ch5_colosseum_totem_phase') {
                if (p && p.dim === 'ch5_garden' && ch5GardenCutsceneState.colosseumTotemStarted) {
                    if (d.phase === 'totem_landed') commitCh5ColosseumTotemBlocksServer();
                    else if (d.phase === 'flowery_pulled') commitCh5ColosseumFloweryVanishServer();
                    else if (d.phase === 'spawn_weaver') commitCh5ColosseumVoidWeaverServer();
                }
            }

            if (d.type === 'ch5_start_colosseum_flowery_battle') {
                if (p && p.dim === 'ch5_garden' && !ch5GardenCutsceneState.colosseumBattleStarted) {
                    const colFlowery = mobs.find(m => m.type === 'flowery' && m.dim === 'ch5_garden' && m.isColosseumFlowery && !m.isDead);
                    if (colFlowery && (!colFlowery.battle || !colFlowery.battle.active)) {
                        ch5GardenCutsceneState.colosseumBattleStarted = true;
                        const designated = ch5GardenCutsceneState.colosseumTriggerPlayerId
                            ? players.get(ch5GardenCutsceneState.colosseumTriggerPlayerId)
                            : null;
                        const battlePlayer = (designated && designated.dim === 'ch5_garden' && designated.health > 0) ? designated : p;
                        startDeltaruneBattle(colFlowery, battlePlayer);
                    }
                }
            }

            if (d.type === 'spotify_token_request') {
                const reqId = d.requestId;
                (async () => {
                    try {
                        const tok = await getServerSpotifyToken();
                        if (ws.readyState === WebSocket.OPEN) {
                            ws.send(JSON.stringify({
                                type: 'spotify_token_response',
                                requestId: reqId,
                                accessToken: tok.accessToken,
                                expiresAt: tok.expiresAt
                            }));
                        }
                    } catch (e) {
                        if (ws.readyState === WebSocket.OPEN) {
                            ws.send(JSON.stringify({
                                type: 'spotify_token_response',
                                requestId: reqId,
                                error: e.message || 'token_unavailable'
                            }));
                        }
                    }
                })();
            }

            if (d.type === 'set_marble_hanging_sign') {
                const k = getKey(d.x, d.y, d.z, d.dim);
                const block = worldBlocks.get(k);
                if (block && block.type === 'marble_hanging_sign' && Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) <= 10 * BLOCK_SIZE) {
                    const cleanItem = (typeof d.displayItem === 'string' && d.displayItem.trim()) ? d.displayItem.trim().slice(0, 64) : '';
                    block.state = { ...(block.state || {}), displayItem: cleanItem };
                    broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                }
            }

            if (d.type === 'set_spotify_block') {
                const k = getKey(d.x, d.y, d.z, d.dim);
                const block = worldBlocks.get(k);
                if (block && block.type === 'spotify_block') {
                    block.state = block.state || {};
                    block.state.songQuery = (d.query || '').toString().trim().slice(0, 200);
                    broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                }
            }

            if (d.type === 'craft_item') {
                if (!Array.isArray(d.grid) || d.grid.length !== 9) return;
                const match = matchCraftingRecipe(d.grid);
                if (!match) return;

                const req = {};
                for (let i = 0; i < 9; i++) {
                    const it = typeof d.grid[i] === 'string' ? d.grid[i] : null;
                    if (it) req[it] = (req[it] || 0) + 1;
                }

                if (p.mode === 'survival') {
                    for (const [item, need] of Object.entries(req)) {
                        if ((p.inventory[item] || 0) < need) return;
                    }
                    for (const [item, need] of Object.entries(req)) {
                        p.inventory[item] -= need;
                    }
                }

                p.inventory[match.item] = (p.inventory[match.item] || 0) + match.count;
                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                ws.send(JSON.stringify({ type: 'trade_success' }));
            }

            if (d.type === 'container_transfer') {
                const k = getKey(d.x, d.y, d.z, d.dim);
                const block = worldBlocks.get(k);
                if (!block || !CONTAINER_BLOCKS.includes(block.type)) return;
                if (Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z) > 12 * BLOCK_SIZE) return;
                block.state = block.state || {};
                if (!Array.isArray(block.state.slots) || block.state.slots.length !== 9) block.state.slots = Array(9).fill(null);

                const reqAmt = Math.max(1, Math.min(64, parseInt(d.amount) || 1));
                if (d.action === 'insert') {
                    const item = d.item;
                    if (!item || typeof item !== 'string') return;
                    let available = p.mode === 'creative' ? reqAmt : (p.inventory[item] || 0);
                    const toInsert = Math.min(reqAmt, available);
                    if (toInsert <= 0) return;

                    let targetIdx = block.state.slots.findIndex(s => s && s.item === item && s.count < 64);
                    if (targetIdx === -1) targetIdx = block.state.slots.findIndex(s => !s);
                    if (targetIdx === -1) return;

                    const slot = block.state.slots[targetIdx];
                    const space = slot ? (64 - slot.count) : 64;
                    const actual = Math.min(toInsert, space);
                    if (actual <= 0) return;

                    if (slot) slot.count += actual;
                    else block.state.slots[targetIdx] = { item, count: actual };

                    if (p.mode === 'survival') {
                        p.inventory[item] -= actual;
                        ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    }
                    broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                } else if (d.action === 'extract') {
                    const idx = parseInt(d.slotIndex);
                    if (isNaN(idx) || idx < 0 || idx >= 9) return;
                    const slot = block.state.slots[idx];
                    if (!slot || !slot.item || slot.count <= 0) return;
                    const actual = Math.min(reqAmt, slot.count);
                    const item = slot.item;
                    slot.count -= actual;
                    if (slot.count <= 0) block.state.slots[idx] = null;

                    if (p.mode === 'survival') {
                        p.inventory[item] = (p.inventory[item] || 0) + actual;
                        ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    }
                    broadcast({ type: 'block_state_update', x: d.x, y: d.y, z: d.z, dim: d.dim, state: block.state });
                }
            }
            
            // New handler for updating state only (toggling doors etc)
            if (d.type === 'block_state_update') {
                const k = getKey(d.x, d.y, d.z, d.dim);
                const existing = worldBlocks.get(k);
                if (existing) {
                    if (existing.type === 'iron_door') return; // Iron Doors can only be opened via redstone
                    const newState = { ...existing.state, ...d.state };
                    console.log(newState);
                    worldBlocks.set(k, { type: existing.type, state: newState });
                    broadcast({ 
                        type: 'block_update', 
                        x: d.x, y: d.y, z: d.z, 
                        blockType: existing.type, 
                        state: newState, 
                        dim: d.dim 
                    });
                }
            }

            if(d.type === 'block_break') {
                if (d.dim === 'the_void' && Math.round(d.y) <= 0) return; // Infinite bedrock at y=0 in the_void
                const k = getKey(d.x, d.y, d.z, d.dim);
                const existing = worldBlocks.get(k);
                const existingType = existing ? existing.type : null;

                if (existingType === 'target_block' && p.mode === 'creative' && ['hammer', 'iron_sword', 'ice_knife', 'void_shard'].includes(getBaseItemTypeServer(d.heldItem))) {
                    return; // Unbreakable in Creative when holding a weapon
                }

                if (existingType === 'glitch_block' && !spamtonDefeated && (existing.state?.isSpamtonTrigger || (d.dim === 'ch5_garden' && d.x >= 510 * BLOCK_SIZE && d.x <= 524 * BLOCK_SIZE && d.z <= -290 * BLOCK_SIZE && d.z >= -306 * BLOCK_SIZE))) {
                    triggerCh5SpamtonEncounterServer(p);
                    return; // Colosseum glitch blocks summon Spamton until he is defeated!
                }

                if (existingType && existingType !== 'air') {
                    const baseExistingType = getBaseItemTypeServer(existingType);
                    if (p.mode === 'survival' && UNBREAKABLE_BLOCKS.includes(baseExistingType)) {
                        const allow2FA = (baseExistingType === '2fa_block' && p.authenticated);
                        const allowGlitch = (baseExistingType === 'glitch_block' && spamtonDefeated);
                        if (!allow2FA && !allowGlitch) {
                            return;
                        }
                    }

                    if (p.mode === 'survival') {
                        let drop = existingType;
                        if (drop === 'end_frame_filled') drop = 'end_frame'; 
                        if (drop === 'quartz_ore') drop = 'quartz'; // Drop item
                        
                        if (existingType === 'frozen_chest') {
                            const drops = ['emerald', 'emerald', 'healing_salve', 'gold_nugget', 'lead_flask'];
                            drop = drops[Math.floor(Math.random() * drops.length)];
                            if (p.inventory[drop] !== undefined) {
                                p.inventory[drop] += (drop === 'emerald' ? 3 : 1);
                                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                            }
                        } else if (existingType === 'deltarune_chest') {
                            const isCandy = Math.random() > 0.5;
                            drop = isCandy ? 'dark_candy' : 'dark_dollar';
                            p.inventory[drop] = (p.inventory[drop] || 0) + (isCandy ? 1 : 5);
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        } else if (existingType === 'radio_chest') {
                            drop = 'radio_equalizer';
                            p.inventory[drop] = (p.inventory[drop] || 0) + 1;
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        } else if (existingType === 'void_chest') {
                            if (existing.state && existing.state.isCathedralChest) {
                                p.inventory['void_flask'] = (p.inventory['void_flask'] || 0) + 1;
                                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                                ws.send(JSON.stringify({ type: 'actionbar_toast', message: 'Obtained the Void Flask!' }));
                                ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You claimed the Void Flask from the Void Cathedral!' }));
                            } else {
                                const bPool = ['wood', 'stone', 'cobblestone', 'obsidian', 'sandstone', 'void_turf', 'void_log'];
                                const bPick = bPool[Math.floor(Math.random() * bPool.length)];
                                const bQty = 4 + Math.floor(Math.random() * 9);
                                p.inventory[bPick] = (p.inventory[bPick] || 0) + bQty;
                                const extras = [];
                                if (Math.random() < 0.25) {
                                    p.inventory['void_shard'] = (p.inventory['void_shard'] || 0) + 1;
                                    extras.push('1 Void Shard');
                                }
                                const compassChance = (p.inventory['void_compass'] || 0) <= 0 ? 0.55 : 0.20;
                                if (Math.random() < compassChance) {
                                    p.inventory['void_compass'] = (p.inventory['void_compass'] || 0) + 1;
                                    extras.push('1 Void Compass');
                                }
                                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                                const prettyB = bPick.replace(/_/g, ' ').replace(/\b\w/g, c => c.toUpperCase());
                                const toastMsg = extras.length > 0
                                    ? `Void Chest: +${bQty} ${prettyB}, ${extras.join(', ')}`
                                    : `Void Chest: +${bQty} ${prettyB}`;
                                ws.send(JSON.stringify({ type: 'actionbar_toast', message: toastMsg }));
                            }
                        } else if (existingType === 'condensed_lapis') {
                            p.inventory['lapis'] = (p.inventory['lapis'] || 0) + 15;
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        } else if (existingType === 'crop') {
                            p.inventory['crop'] = (p.inventory['crop'] || 0) + 1;
                            p.inventory['crop_seed'] = (p.inventory['crop_seed'] || 0) + 1;
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        } else {
                            p.inventory[drop] = (p.inventory[drop] || 0) + 1;
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        }
                    }

                    // Remove Spawner from logic list if broken
                    if (existingType === 'spawner') {
                        const idx = spawners.findIndex(s => s.x === d.x && s.y === d.y && s.z === d.z && s.dim === d.dim);
                        if (idx > -1) spawners.splice(idx, 1);
                    }
                    // Clean up extended piston head if base piston breaks
                    if (existingType === 'piston') {
                        retractPistonServer(d.x, d.y, d.z, d.dim, existing);
                    }
                    // Drop dispenser contents on break
                    if (existingType === 'dispenser' && Array.isArray(existing.state?.slots)) {
                        for (const slot of existing.state.slots) {
                            if (slot && slot.item && slot.count > 0) {
                                spawnDroppedItemServer(
                                    slot.item, slot.count,
                                    d.x, d.y + 1, d.z, d.dim,
                                    (Math.random() - 0.5) * 14, 14 + Math.random() * 8, (Math.random() - 0.5) * 14,
                                    0.4
                                );
                            }
                        }
                    }

                    worldBlocks.delete(k);
                    redstoneRegistry.delete(k);
                    broadcast({ type:'block_update', x:d.x, y:d.y, z:d.z, blockType:'air', dim:d.dim });
                    
                    triggerObservers(d.x, d.y, d.z, d.dim);
                    scheduleRedstoneUpdate(d.dim);

                    // WAKE FLUIDS
                    wakeNeighbors(d.x, d.y, d.z, d.dim);

                    // If a Chest Desert Nether Portal pane is destroyed, check if its linked Nether portal should revert
                    if (existingType === 'nether_portal' && d.dim === 'ch5_garden') {
                        checkChestDesertPortalLinksServer();
                    }
                }
            }

            if (d.type === 'entity_hit') {
                // Prevent using weapons if inventory is empty
                if (p.mode === 'survival' && (!p.inventory[d.weapon] || p.inventory[d.weapon] <= 0)) {
                    d.weapon = 'fist';
                }
                const mob = mobs.find(m => m.id === d.mob);
                if (mob) {
                    if (mob.type === 'death_by_ai_bot' || mob.type === 'tork_spirit') {
                        return;
                    }
                    if (mob.type === 'spamton') {
                        if (mob.battle && mob.battle.active) {
                            if (!mob.battle.vulnerable) return;
                        } else {
                            triggerCh5SpamtonEncounterServer(p);
                            return;
                        }
                    }
                    if (mob.type === 'mercator' && mob.isCh5BossMercator) {
                        if (mob.battle && mob.battle.active) {
                            if (!mob.battle.vulnerable) return;
                        } else if (ch5MercatorRoomState.phase === 'ready_for_battle') {
                            ch5MercatorRoomState.phase = 'battle';
                            startDeltaruneBattle(mob, p);
                            return;
                        } else {
                            return;
                        }
                    }
                    if (mob.type === 'flowery') {
                        if (mob.isColosseumFlowery) {
                            if (!ch5GardenCutsceneState.colosseumIntroStarted) {
                                triggerColosseumFloweryIntroServer(mob, p);
                                return;
                            }
                            if (!mob.battle || !mob.battle.active) {
                                ch5GardenCutsceneState.colosseumBattleStarted = true;
                                startDeltaruneBattle(mob, p);
                                return;
                            }
                            if (!mob.battle.vulnerable) return;
                        } else {
                            if (!ch5GardenCutsceneState.introStarted) triggerFloweryIntroServer(mob);
                            return;
                        }
                    }
                    if (mob.type === 'floradinn' && mob.isPeaceful) {
                        return;
                    }
                    // --- BATTLE SYSTEM INTERCEPTION ---
                    if (mob.type === 'lancer' || mob.type === 'floradinn' || (mob.battle && mob.battle.active)) {
                        if (!mob.battle || !mob.battle.active) {
                            startDeltaruneBattle(mob, p);
                            return; // Stop initial damage, start battle instead
                        }
                        if (!mob.battle.vulnerable) {
                            return; // Ignore damage if not in player real-time phase
                        }
                    }
                    if ((mob.type.startsWith('void') || mob.type === 'owca') && d.weapon === '2fa_block') {
                        if (p.mode === 'survival' && p.inventory['2fa_block'] > 0) {
                            p.inventory['2fa_block']--;
                            p.inventory['corrupted_2fa_block'] = (p.inventory['corrupted_2fa_block'] || 0) + 1;
                            ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                        }
                        createVoidExplosion(mob.x, mob.y, mob.z, mob.dim);
                        
                        if (mob.type === 'owca') {
                            mob.health = 30;
                            mob.x += 10000;
                        } else {
                            mob.isDead = true;
                        }
                        broadcast({ type:'entity_update', mob });
                        return;
                    } else if (mob.type === 'end_crystal') {
                        mob.isDead = true;
                        broadcast({ type:'entity_update', mob });
                        createExplosion(mob.x, mob.y, mob.z, mob.dim, 6);
                    } else if (mob.type === 'sulfur_cube') {
                        const dmg = getMeleeWeaponDamageServer(d.weapon, mob.type);
                        maybeBreakVoidShardServer(p, d.weapon, ws);
                        mob.vy = 50 * dmg;
                        mob.vx = (d.dirX || 0) * 100 * dmg;
                        mob.vz = (d.dirZ || 0) * 100 * dmg;
                        broadcast({ type:'entity_update', mob });
                    } else {
                        const baseDmg = getMeleeWeaponDamageServer(d.weapon, mob.type);
                        maybeBreakVoidShardServer(p, d.weapon, ws);
                        const dmg = (p && (p.weaknessTimer || 0) > 0) ? Math.max(1, Math.floor(baseDmg * 0.5)) : baseDmg;
                        if (mob.type === 'spamton') {
                            applySpamtonBattleDamage(mob, dmg);
                        } else {
                            mob.health -= dmg;
                        }
                        if (mob.health <= 0 && !mob._dropsGranted && (mob.type === 'skeleton' || mob.type === 'parched') && p && p.mode === 'survival') {
                            mob._dropsGranted = true;
                            grantMobKillDropsServer(mob, p);
                        }
                        if (mob.type === 'flowery' && mob.isColosseumFlowery && mob.battle && !mob.battle.bravelyHeartAnnounced && mob.health < 1) {
                            mob.health = 1;
                        }
                        
                        if (getBaseItemTypeServer(d.weapon) === 'hammer' && mob.type !== 'spamton') {
                            mob.vy = 500;
                            mob.vx = (d.dirX || 0) * 1000;
                            mob.vz = (d.dirZ || 0) * 1000;
                        }
                        
                        // Pigman Aggro (Immediate on Hit)
                        if (mob.type === 'pigman') {
                            mob.aiState.mode = 'aggressive';
                            mob.aiState.targetId = p.id; // Target the attacker
                        }

                        // Flower Chicken Aggro (Starts frantic hovering spin & diameter dash)
                        if (mob.type === 'flower_chicken' && mob.health > 0) {
                            if (!mob.aiState) mob.aiState = { mode: 'angry', target: null, timer: 0 };
                            if (!mob.isAngry) {
                                mob.aiState.orbitAngle = Math.atan2(mob.z - p.z, mob.x - p.x);
                                mob.aiState.dashTimer = 1.6 + Math.random() * 1.2;
                                mob.aiState.dashing = false;
                            }
                            mob.isAngry = true;
                            mob.aiState.mode = 'angry';
                            mob.aiState.targetId = p.id;
                            mob.vx = 0; mob.vy = 0; mob.vz = 0;
                        }

                        if (mob.health <= 0) {
                            mob.isDead = true;
                            // Drops
                            if (p.mode === 'survival') {
                                if (mob.type === 'blaze') p.inventory['blaze_rod'] = (p.inventory['blaze_rod'] || 0) + 1;
                                if (mob.type === 'pigman') p.inventory['gold_nugget'] = (p.inventory['gold_nugget'] || 0) + 1;
                                if (mob.type === 'chicken' && Math.random() < 0.5) p.inventory['feather'] = (p.inventory['feather'] || 0) + 1;
                                if (mob.type === 'flower_chicken') p.inventory['petal_feather'] = (p.inventory['petal_feather'] || 0) + 1;
                                if (mob.type === 'diddy') {
                                    if (mob.isRedstone) p.inventory['redstone_block'] = (p.inventory['redstone_block'] || 0) + 4;
                                    else p.inventory['eye_of_ender'] = (p.inventory['eye_of_ender'] || 0) + 1;
                                }
                                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                            }
                            if (mob.battle && mob.battle.active) endDeltaruneBattle(mob);
                        }
                        broadcast({ type:'entity_update', mob });
                    }
                } else {
                    const targetPlayer = players.get(d.mob);
                    if (targetPlayer && targetPlayer.mode === 'survival') {
                        const dmg = getMeleeWeaponDamageServer(d.weapon, 'player');
                        maybeBreakVoidShardServer(p, d.weapon, ws);
                        targetPlayer.health -= dmg;
                        
                        const victimClient = getClientById(targetPlayer.id);
                        if (victimClient) {
                            victimClient.send(JSON.stringify({ type: 'damage', health: targetPlayer.health }));
                            if (getBaseItemTypeServer(d.weapon) === 'hammer') {
                                victimClient.send(JSON.stringify({
                                    type: 'knockback',
                                    vx: (d.dirX || 0) * 1000,
                                    vy: 500,
                                    vz: (d.dirZ || 0) * 1000
                                }));
                            }
                        }
                        
                        if (targetPlayer.health <= 0) {
                            if (targetPlayer.in2FAFlow) fail2FAServer(targetPlayer);
                            else {
                                targetPlayer.health = 20;
                                targetPlayer.x = 0; targetPlayer.y = 60; targetPlayer.z = 0; 
                                if (victimClient) victimClient.send(JSON.stringify({ type: 'respawn', x:0, y:60, z:0 }));
                            }
                        }
                    }
                }
            }

            // --- PLAYER INTERACTS WITH ENTITY ---
            if (d.type === 'void_save') {
                p.voidWalkerTimer = 0;
                ws.send(JSON.stringify({ type: 'status_sync', regenTimer: p.regenTimer, voidWalkerTimer: 0, immovableTimer: p.immovableTimer, heliumTimer: p.heliumTimer, midasTimer: p.midasTimer, determinationTimer: p.determinationTimer, woolChestProgress: p.woolChestProgress }));
            }

            if (d.type === 'enchant_item') {
                if (!p || !d.item || !d.enchantId) return;
                const baseItem = getBaseItemTypeServer(d.item);
                const regBase = ENCHANTABLE_BASE_ITEMS_SERVER[baseItem];
                if (!regBase) return;
                const enchObj = regBase.accepted.find(e => e.id === d.enchantId);
                if (!enchObj) return;

                const curEnchs = { ...getItemEnchantsServer(d.item) };
                const curLvl = curEnchs[enchObj.id] || 0;
                if (curLvl >= enchObj.maxLevel) return;
                if ((enchObj.conflicts || []).some(cid => (curEnchs[cid] || 0) > 0)) return;

                const nextLvl = curLvl + 1;
                const cost = enchObj.lapisCost * nextLvl;
                curEnchs[enchObj.id] = nextLvl;
                const newItem = makeEnchantItemIdServer(baseItem, curEnchs);
                if (!REGISTERED_ENCHANT_ITEMS_SERVER[newItem]) return;

                if (p.mode === 'survival') {
                    if ((p.inventory[d.item] || 0) < 1 || (p.inventory['lapis'] || 0) < cost) return;
                    p.inventory[d.item]--;
                    p.inventory['lapis'] -= cost;
                }
                p.inventory[newItem] = (p.inventory[newItem] || 0) + 1;
                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                ws.send(JSON.stringify({ type: 'enchant_success', newItem }));
            }

            if (d.type === 'fire_arrow') {
                if (!p || p.health <= 0) return;
                const bowItem = (typeof d.bowItem === 'string' && getBaseItemTypeServer(d.bowItem) === 'bow') ? d.bowItem : 'bow';
                if (p.mode === 'survival') {
                    if (!p.inventory[bowItem] || p.inventory[bowItem] <= 0 || !p.inventory['arrow'] || p.inventory['arrow'] <= 0) return;
                    p.inventory['arrow']--;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }
                const charge = Math.max(0.1, Math.min(1.0, Number(d.charge) || 0.1));
                const fatigue = Math.max(0, Math.min(1.0, Number(d.fatigue) || 0));
                let dx = Number(d.dx) || 0, dy = Number(d.dy) || 0, dz = Number(d.dz) || -1;
                const dLen = Math.hypot(dx, dy, dz);
                if (dLen < 0.001) { dx = 0; dy = 0; dz = -1; }
                else { dx /= dLen; dy /= dLen; dz /= dLen; }

                // Apply Minecraft Combat Test bow fatigue inaccuracy spread
                const baseSpread = 0.012;
                const fatigueSpread = fatigue * 0.24;
                const totalSpread = baseSpread + fatigueSpread;
                dx += (Math.random() - 0.5) * 2 * totalSpread;
                dy += (Math.random() - 0.5) * 2 * totalSpread;
                dz += (Math.random() - 0.5) * 2 * totalSpread;
                const fLen = Math.max(0.001, Math.hypot(dx, dy, dz));
                dx /= fLen; dy /= fLen; dz /= fLen;

                const speed = 42 + charge * 132;
                const isCrit = charge >= 0.96 && fatigue < 0.08;
                const bowEnch = getItemEnchantsServer(bowItem);
                const baseDamage = isCrit ? 7 : Math.max(1, Math.round(1 + charge * 5));
                const damage = bowEnch.power ? Math.round(baseDamage * (1 + 0.25 * (bowEnch.power + 1))) : baseDamage;
                const punch = bowEnch.punch || 0;

                spawnArrowProjectileServer({
                    x: p.x + dx * 3.5,
                    y: (p.y - 0.8) + dy * 3.5,
                    z: p.z + dz * 3.5,
                    vx: dx * speed,
                    vy: dy * speed,
                    vz: dz * speed,
                    dim: p.dim,
                    ownerId: p.id,
                    ownerType: 'player',
                    damage,
                    isCrit,
                    punch,
                    life: 8.0
                });
            }

            if (d.type === 'consume_item') {
                // Void Flask warps between Overworld and The Void WITHOUT being consumed
                if (d.item === 'void_flask') {
                    if (p.mode === 'survival' && (!p.inventory['void_flask'] || p.inventory['void_flask'] <= 0)) return;
                    if (p.dim === 'overworld') {
                        p.lastOverworldPos = { x: p.x, y: p.y, z: p.z };
                        ensureVoidSeaGeneratedServer();
                        ensureVoidCathedralGeneratedServer();
                        const dest = p.lastVoidPos || { x: 0, y: 35, z: 32 };
                        p.dim = 'the_void';
                        p.x = dest.x; p.y = dest.y; p.z = dest.z;
                        p.vx = 0; p.vy = 0; p.vz = 0;
                        ws.send(JSON.stringify({ type: 'teleport', x: dest.x, y: dest.y, z: dest.z, dim: 'the_void', voidCathedralPos: voidCathedralPos || null }));
                        ws.send(JSON.stringify({ type: 'actionbar_toast', message: 'Warped into The Void!' }));
                    } else if (p.dim === 'the_void') {
                        p.lastVoidPos = { x: p.x, y: p.y, z: p.z };
                        const dest = p.lastOverworldPos || { x: 0, y: 60, z: 0 };
                        p.dim = 'overworld';
                        p.x = dest.x; p.y = dest.y; p.z = dest.z;
                        p.vx = 0; p.vy = 0; p.vz = 0;
                        ws.send(JSON.stringify({ type: 'teleport', x: dest.x, y: dest.y, z: dest.z, dim: 'overworld' }));
                        ws.send(JSON.stringify({ type: 'actionbar_toast', message: 'Warped back to the Overworld!' }));
                    } else {
                        ws.send(JSON.stringify({ type: 'actionbar_toast', message: 'Void Flask only warps between the Overworld and the Void.', isError: true }));
                    }
                    return;
                }

                if (p.mode === 'survival') {
                    if (!p.inventory[d.item] || p.inventory[d.item] <= 0) return;
                    p.inventory[d.item]--;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }
                if (d.item === 'healing_salve') {
                    p.regenTimer = 30.0; p.regenTick = 0;
                } else if (d.item === 'void_charm') {
                    p.voidWalkerTimer = 120.0;
                } else if (d.item === 'lead_flask') {
                    p.immovableTimer = 30.0;
                } else if (d.item === 'helium_flask') {
                    p.heliumTimer = 30.0;
                } else if (d.item === 'midas_flask') {
                    p.midasTimer = 30.0;
                } else if (d.item === 'martyr_flask') {
                    createVoidExplosion(p.x, p.y, p.z, p.dim);
                } else if (d.item === 'determination_flask') {
                    p.determinationTimer = 30.0;
                } else if (d.item === 'weakness_flask') {
                    p.weaknessTimer = 30.0;
                } else if (d.item === 'jumpless_flask') {
                    p.jumplessTimer = 30.0;
                } else if (d.item === 'pain_flask') {
                    p.health = Math.max(0, p.health - 6);
                    const client = getClientById(p.id);
                    if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                    if (p.health <= 0) {
                        if (p.in2FAFlow) fail2FAServer(p);
                        else if (p.dim === 'ch5_garden') {
                            const rp = getCh5RespawnPos(p);
                            p.health = 20; p.x = rp.x; p.y = rp.y; p.z = rp.z;
                            if (client) client.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                        } else {
                            p.health = 20; p.x = 0; p.y = 60; p.z = 0;
                            if (client) client.send(JSON.stringify({ type: 'respawn', x: 0, y: 60, z: 0 }));
                        }
                    }
                } else if (d.item === 'empty_flask') {
                    // Literally empty glass — does nothing!
                } else if (d.item === 'dark_candy') {
                    p.health = Math.min(20, p.health + 5);
                    const client = getClientById(p.id);
                    if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                }
                ws.send(JSON.stringify({ type: 'status_sync', regenTimer: p.regenTimer, voidWalkerTimer: p.voidWalkerTimer, immovableTimer: p.immovableTimer, heliumTimer: p.heliumTimer, midasTimer: p.midasTimer, determinationTimer: p.determinationTimer, weaknessTimer: p.weaknessTimer, jumplessTimer: p.jumplessTimer }));
            }

            if (d.type === 'interact_wool_chest') {
                if (p.hasOwca) {
                    ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You have already unlocked an owca.' }));
                    return;
                }
                if (!p.woolChestProgress) p.woolChestProgress = { charm: false, shards: 0 };
                
                if (d.heldItem === 'void_charm' && (p.mode === 'creative' || p.inventory['void_charm'] > 0) && !p.woolChestProgress.charm) {
                    if (p.mode === 'survival') p.inventory['void_charm']--; 
                    p.woolChestProgress.charm = true;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                } else if (d.heldItem === 'ice_shard' && (p.mode === 'creative' || p.inventory['ice_shard'] > 0) && p.woolChestProgress.shards < 10) {
                    if (p.mode === 'survival') p.inventory['ice_shard']--; 
                    p.woolChestProgress.shards++;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }
                ws.send(JSON.stringify({ type: 'status_sync', woolChestProgress: p.woolChestProgress }));
                
                if (p.woolChestProgress.charm && p.woolChestProgress.shards >= 10) {
                    p.hasOwca = true;
                    const mob = spawnMob('owca', d.x, d.y + 10, d.z, d.dim);
                    mob.ownerId = p.id;
                    mob.ownerSessionId = p.sessionId;
                    mob.inParty = true;
                    ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'The Wool Chest opens... an owca appears.' }));
                    broadcast({ type: 'spawner_particles', x: d.x, y: d.y, z: d.z, dim: d.dim });
                }
                return;
            }

            if (d.type === 'entity_interact') {
                const targetMob = mobs.find(m => m.id === d.targetId);
                
                if (targetMob && !targetMob.isDead && targetMob.dim === p.dim) {
                    const dist = Math.hypot(p.x - targetMob.x, p.y - targetMob.y, p.z - targetMob.z);
                    if (dist < 5 * BLOCK_SIZE) {
                        if (targetMob.type === 'scc') {
                            const client = getClientById(p.id);
                            if (client) client.send(JSON.stringify({ type: 'open_scc_shop' }));
                            return;
                        } else if (targetMob.type === 'flowery') {
                            if (targetMob.isColosseumFlowery) {
                                if (!ch5GardenCutsceneState.colosseumIntroStarted) {
                                    triggerColosseumFloweryIntroServer(targetMob, p);
                                } else if (!targetMob.battle || !targetMob.battle.active) {
                                    ch5GardenCutsceneState.colosseumBattleStarted = true;
                                    startDeltaruneBattle(targetMob, p);
                                }
                            } else if (!ch5GardenCutsceneState.introStarted) {
                                triggerFloweryIntroServer(targetMob);
                            }
                            return;
                        } else if (targetMob.type === 'floradinn' && targetMob.isPeaceful) {
                            ws.send(JSON.stringify({
                                type: 'deltarune_text',
                                text: [
                                    "* (You ask the Floradinn where you can find an Emerald Token.)",
                                    "* An Emerald Token? Hmm... we've tended these blossoms for ages, and we've never even heard of such a thing!",
                                    "* Maybe someone further ahead in the Kingdom knows... sorry we couldn't help!"
                                ]
                            }));
                            return;
                        } else if (targetMob.type === 'turk') {
                            if (turkAiFixed) {
                                if (!targetMob.trades || targetMob.trades.length === 0) {
                                    targetMob.trades = getTurkTrades();
                                }
                                if (p.mode === 'survival') {
                                    targetMob.tradingWith = id;
                                    ws.send(JSON.stringify({
                                        type: 'open_trade',
                                        trades: targetMob.trades,
                                        traderId: targetMob.id
                                    }));
                                } else {
                                    ws.send(JSON.stringify({
                                        type: 'deltarune_text',
                                        text: [
                                            "* Yo! Thanks again for the Emerald Token—the AI robot's running smooth as butter!",
                                            "* (Switch to Survival mode to browse Turk's Chapter 5 trades.)"
                                        ]
                                    }));
                                }
                                return;
                            }

                            if (d.heldItem === 'emerald_token' && (p.mode === 'creative' || (p.inventory['emerald_token'] || 0) > 0)) {
                                if (p.mode === 'survival') {
                                    p.inventory['emerald_token']--;
                                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                                }
                                turkAiFixed = true;
                                targetMob.trades = getTurkTrades();
                                saveWorld();
                                broadcastToDimension('ch5_garden', {
                                    type: 'ch5_turk_cutscene_start',
                                    turkId: targetMob.id,
                                    playerName: (p.username || 'Player').trim() || 'Player'
                                });
                                broadcast({
                                    type: 'ch5_vault_sync',
                                    hammerSwinging: !!ch5GardenCutsceneState.hammerSwinging,
                                    stashCutsceneStarted: !!ch5GardenCutsceneState.stashCutsceneStarted,
                                    hammerOverloadStarted: !!ch5GardenCutsceneState.hammerOverloadStarted,
                                    hammerBrokenOff: !!ch5GardenCutsceneState.hammerBrokenOff,
                                    turkAiFixed: true
                                });
                                return;
                            }

                            if (d.heldItem === 'emerald') {
                                ws.send(JSON.stringify({
                                    type: 'deltarune_text',
                                    text: [
                                        "* Whoa, hold on there! Is that an emerald block?",
                                        "* Nah, nah, nah—emerald blocks are NOT emerald tokens! My AI robot wouldn't even scan that!",
                                        "* Bring me a real Emerald Token. Until then, no deal!"
                                    ]
                                }));
                            } else {
                                ws.send(JSON.stringify({
                                    type: 'deltarune_text',
                                    text: [
                                        "* Yo! Name's Turk. Cousin of Tork—yeah, the guy up on the Sky Islands. Small multiverse, huh?",
                                        "* I run the Flower Market here, mostly to keep up maintenance on my pride and joy: an AI robot that supposedly judges everyone in the universe.",
                                        "* Judges 'em on what? Honestly, half the time I'm not even sure—morals, vibes, questionable life choices... it takes its job real seriously.",
                                        "* Problem is, the bot's stuck in standby mode and I need an Emerald Token to get it running again.",
                                        "* So until you bring me an Emerald Token, I'm not doing business with you. Come back when you've got one!"
                                    ]
                                }));
                            }
                            return;
                        } else if (targetMob.type === 'ralsei' && !targetMob.inParty) {
                            targetMob.inParty = true;
                            targetMob.ownerId = p.id;
                            targetMob.ownerSessionId = p.sessionId;
                            broadcast({ type: 'entity_update', mob: targetMob });
                            ws.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* Welcome, Heroes of Light...",
                                "* I am Ralsei, the Prince of this Kingdom...",
                                "* The balance of Light and Dark is crumbling...",
                                "* Please, let me join your party to save the world!",
                                "* (Ralsei joined the party!)",
                                "* (The Great Door slowly grinds open...)"
                            ]}));
                            
                            // Open the Great Door
                            const updates = [];
                            for (const [k, blockData] of worldBlocks) {
                                if (blockData.state && blockData.state.isGreatDoor) {
                                    const parts = k.split(',');
                                    worldBlocks.delete(k);
                                    updates.push({ x: parseInt(parts[0]), y: parseInt(parts[1]), z: parseInt(parts[2]), type: 'air', dim: parts[3] });
                                }
                            }
                            if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
                        } else if (targetMob.type === 'death_by_ai_bot') {
                            if (turkAiLapisGiven) {
                                ws.send(JSON.stringify({
                                    type: 'deltarune_text',
                                    text: [
                                        "* AI Robot: \"BEEP! Thanks again for those 15 Lapis! My neural matrix is humming smoothly!\""
                                    ]
                                }));
                                return;
                            }
                            const haveLapis = p.mode === 'creative' ? 15 : (p.inventory['lapis'] || 0);
                            if (haveLapis >= 15) {
                                if (p.mode === 'survival') {
                                    p.inventory['lapis'] -= 15;
                                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                                }
                                turkAiLapisGiven = true;
                                broadcastToDimension('ch5_garden', { type: 'ch5_turk_lapis_given' });
                                ws.send(JSON.stringify({
                                    type: 'deltarune_text',
                                    text: [
                                        "* (You handed all 15 pieces of Lapis to Turk's AI Robot!)",
                                        "* AI Robot: \"PROCESSING... 15 LAPIS RECEIVED!\"",
                                        "* AI Robot: \"THANK YOU, SURVIVAL CONTESTANT! THIS WILL BE MOST USEFUL SOON!\""
                                    ]
                                }));
                            } else {
                                ws.send(JSON.stringify({
                                    type: 'deltarune_text',
                                    text: [
                                        `* AI Robot: "BEEP! I still need 15 Lapis! (You currently have ${haveLapis}/15.)"`,
                                        `* AI Robot: "Turk recommends upgrading the Giant Chests in the Chest Desert with the Lapis he gave you!"`
                                    ]
                                }));
                            }
                            return;
                        } else if (targetMob.type === 'tork_spirit') {
                            ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'A translucent reflection of Tork shimmers quietly beside the Void Sea...' }));
                            ws.send(JSON.stringify({ type: 'chat', username: "Tork's Spirit", message: '...So someone finally made it down here. Below everything.' }));
                            ws.send(JSON.stringify({ type: 'chat', username: "Tork's Spirit", message: 'Keep your light close out in the endless dark. The Voidlings despise it.' }));
                            return;
                        } else if (targetMob.type === 'spamton') {
                            triggerCh5SpamtonEncounterServer(p);
                            return;
                        } else if (targetMob.type === 'mercator' && targetMob.isCh5BossMercator) {
                            handleCh5BossMercatorInteractServer(targetMob, p, ws);
                            return;
                        } else if (p.mode === 'survival' && (targetMob.type === 'villager' || targetMob.type === 'merchant' || targetMob.type === 'mercator' || targetMob.type === 'tork')) {
                            targetMob.tradingWith = id; 
                            if (p.authenticated && targetMob.type === 'villager') {
                                if (!targetMob.trades.some(t => t.rewardItem === '2fa_block')) {
                                    targetMob.trades.push({ costItem: 'emerald', costCount: 10, rewardItem: '2fa_block', rewardCount: 1 });
                                }
                            }
                            ws.send(JSON.stringify({ 
                                type: 'open_trade', 
                                trades: targetMob.trades, 
                                traderId: targetMob.id 
                            }));
                        } else if (targetMob.type === 'sulfur_cube') {
                            const heldItem = d.heldItem;
                            if (p.mode === 'creative' || (p.inventory[heldItem] && p.inventory[heldItem] > 0)) {
                                if (p.mode === 'survival') {
                                    p.inventory[heldItem]--;
                                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                                }
                                
                                targetMob.archetype = getArchetypeForBlock(heldItem);
                                targetMob.eatenBlock = heldItem;
                                targetMob.explodeTimer = 0;
                                targetMob.vy = 50; // Pop up into the air when fed!
                                broadcast({ type: 'entity_update', mob: targetMob });
                            }
                        }
                    }
                }
            }

            // --- NEW: TRADE CLOSED ---
            if (d.type === 'trade_closed') {
                // Find any mob trading with this player and free them
                const mob = mobs.find(m => m.tradingWith === id);
                if (mob) {
                    mob.tradingWith = null;
                }
            }

            if (d.type === 'scc_transaction') {
                if (p.mode !== 'survival') return;
                const costItem = d.action === 'buy' ? 'dark_dollar' : d.item;
                const rewardItem = d.action === 'buy' ? d.item : 'dark_dollar';
                
                if ((p.inventory[costItem] || 0) >= d.cost) {
                    p.inventory[costItem] -= d.cost;
                    p.inventory[rewardItem] = (p.inventory[rewardItem] || 0) + d.reward;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    ws.send(JSON.stringify({ type: 'trade_success' }));
                } else {
                    ws.send(JSON.stringify({ type: 'trade_fail' }));
                }
            }

            // --- PLAYER EXECUTES TRADE ---
            if (d.type === 'trade_execute') {
                if (p.mode !== 'survival') return;

                // Find the specific villager we are trading with
                const targetMob = mobs.find(m => m.id === d.traderId);
                
                // Security: Ensure mob exists, is close, and has the trade index
                if (!targetMob || targetMob.isDead || !targetMob.trades[d.tradeIndex]) {
                    ws.send(JSON.stringify({ type: 'trade_fail' }));
                    return;
                }
                
                // Distance check (prevent trading across map if menu stays open)
                const dist = Math.hypot(p.x - targetMob.x, p.y - targetMob.y, p.z - targetMob.z);
                if (dist > 6 * BLOCK_SIZE) { // Match interaction reach + buffer
                    ws.send(JSON.stringify({ type: 'trade_fail' }));
                    return;
                }

                const trade = targetMob.trades[d.tradeIndex];
                
                // Validate inventory
                let canAfford = (p.inventory[trade.costItem] || 0) >= trade.costCount;
                if (trade.costItem2 && (p.inventory[trade.costItem2] || 0) < trade.costCount2) canAfford = false;
                if (canAfford) {
                    // Execute Trade
                    p.inventory[trade.costItem] -= trade.costCount;
                    if (trade.costItem2) p.inventory[trade.costItem2] -= trade.costCount2;
                    p.inventory[trade.rewardItem] = (p.inventory[trade.rewardItem] || 0) + trade.rewardCount;
                    
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    ws.send(JSON.stringify({ type: 'trade_success' }));
                } else {
                    ws.send(JSON.stringify({ type: 'trade_fail' }));
                }
            }

            // --- HOST TOGGLES GAMEMODE ---
            if (d.type === 'spawn_egg') {
                if (p.mode === 'creative') {
                    spawnMob(d.mobType, d.x, d.y, d.z, d.dim || p.dim);
                }
            }

            if (d.type === 'submit_totp') {
                if (p.in2FAFlow && p.totpSecret) {
                    if (verifyTOTP(p.totpSecret, d.code)) {
                        p.in2FAFlow = false;
                        p.totpSecret = null;
                        p.authenticated = true;
                        p.dim = p.pre2FAPos.dim;
                        p.x = p.pre2FAPos.x; p.y = p.pre2FAPos.y; p.z = p.pre2FAPos.z;
                        const client = getClientById(p.id);
                        if (client) {
                            client.send(JSON.stringify({ type: 'teleport', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                            client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '2FA COMPLETE: Access granted.' }));
                            client.send(JSON.stringify({ type: 'close_totp' }));
                            client.send(JSON.stringify({ type: '2fa_success' }));
                        }
                    } else {
                        const client = getClientById(p.id);
                        if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'Invalid TOTP code.' }));
                    }
                }
            }

            if (d.type === 'ch5_death_by_ai_judge') {
                if (p && p.dim === 'ch5_garden' && ch5DeathByAiState.active) {
                    runDeathByAiOpenAiJudgmentServer(d.strategy, d.apiKey);
                }
            }

            if (d.type === 'ch5_death_by_ai_finish') {
                if (p && p.dim === 'ch5_garden') {
                    finalizeDeathByAiOutcomeServer(d.outcome, p);
                }
            }

            if (d.type === 'ch5_pavilion_ambush_end') {
                if (!p) return;
                if (ch5PavilionAmbushState.triggerPlayerId && p.id !== ch5PavilionAmbushState.triggerPlayerId) return;
                ch5PavilionAmbushState.active = false;
                ch5PavilionAmbushState.triggerPlayerId = null;

                if (d.outcome === 'void_walker') {
                    p.voidWalkerTimer = 0;
                    p.x = 64 * BLOCK_SIZE; p.y = 22.5; p.z = 10;
                    p.pavilionAmbushNeedsExit = true;
                    ws.send(JSON.stringify({ type: 'status_sync', voidWalkerTimer: 0 }));
                } else if (d.outcome === 'respawn') {
                    const rp = getCh5RespawnPos(p);
                    p.x = rp.x; p.y = rp.y; p.z = rp.z;
                    p.vx = 0; p.vy = 0; p.vz = 0;
                    p.pavilionAmbushNeedsExit = true;
                    ws.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                } else if (d.outcome === 'enter_void' && turkAiLapisGiven) {
                    ensureVoidSeaGeneratedServer();
                    ensureVoidCathedralGeneratedServer();
                    p.dim = 'the_void';
                    p.x = 0; p.y = 35; p.z = 32;
                    p.vx = 0; p.vy = 0; p.vz = 0;
                    p.pavilionAmbushNeedsExit = true;
                    ws.send(JSON.stringify({ type: 'teleport', x: 0, y: 35, z: 32, dim: 'the_void', voidCathedralPos: voidCathedralPos || null }));
                }
            }

            // --- BATTLE ACTIONS ---
            if (d.type === 'battle_dialogue_done') {
                const mob = mobs.find(m => m.id === d.mobId);
                if (mob && mob.battle && mob.battle.active && mob.battle.playerId === p.id) {
                    if (mob.battle.state === 'turk_intro_dialogue') {
                        mob.battle.state = 'menu';
                        sendBattleState(p, mob, 'menu');
                    } else if (mob.battle.state === 'dialogue_wait' || mob.battle.state === 'pre_attack_dialogue') {
                        beginEnemyTurnServer(mob);
                    }
                }
            }

            if (d.type === 'battle_action') {
                const mob = mobs.find(m => m.id === d.mobId);
                if (!mob || !mob.battle || !mob.battle.active) return;
                
                const client = getClientById(p.id);
                const cfg = CH5_BATTLE_CONFIGS[mob.type] || null;
                const pRalsei = mobs.find(m => m.type === 'ralsei' && m.inParty && m.ownerId === p.id && !m.isDead);
                const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id && !m.isDead);
                const partyOk = (req) => {
                    if (!req) return true;
                    if (req === 'owca') return !!(pOwca && pOwca.health > 0);
                    if (req === 'ralsei') return !!(pRalsei && pRalsei.health > 0);
                    if (req === 'both') return !!(pOwca && pOwca.health > 0 && pRalsei && pRalsei.health > 0);
                    return true;
                };

                const finishCustomAction = (res) => {
                    if (!res || res.handled) return;
                    if (res.endBattle) {
                        endDeltaruneBattle(mob, res.winText || null);
                    } else if (res.dialogue && res.dialogue.length > 0) {
                        mob.battle.state = 'dialogue_wait';
                        mob.battle.vulnerable = false;
                        mob.battle.timer = 20.0; // Safety timeout if client doesn't ack
                        sendBattleState(p, mob, 'dialogue_wait', { dialogue: res.dialogue });
                    } else {
                        beginEnemyTurnServer(mob);
                    }
                };

                if (d.action === 'fight') {
                    // Real-time Minecraft attack phase
                    mob.battle.state = 'player_action_realtime';
                    mob.battle.vulnerable = true;
                    mob.battle.timer = 5.0; // 5 Seconds to attack
                    if (client) client.send(JSON.stringify({ type: 'battle_state', state: 'player_action_realtime' }));
                } else if (d.action === 'party_fight') {
                    // Turn-based party attack
                    if (mob.type === 'spamton') {
                        applySpamtonBattleDamage(mob, d.damage);
                    } else {
                        mob.health -= d.damage;
                    }
                    if (mob.type === 'flowery' && mob.isColosseumFlowery && !mob.battle.bravelyHeartAnnounced && mob.health < 1) {
                        mob.health = 1;
                    }
                    broadcast({ type: 'entity_update', mob: mob });
                    
                    if (mob.health <= 0) {
                        endDeltaruneBattle(mob);
                    } else {
                        beginEnemyTurnServer(mob);
                    }
                } else if (cfg && d.action === 'act') {
                    const opt = (cfg.actOptions || []).find(o => o.id === d.optionId);
                    if (!opt || !partyOk(opt.requiresParty) || (typeof opt.availableWhen === 'function' && !opt.availableWhen(mob))) {
                        sendBattleState(p, mob, 'menu');
                        return;
                    }
                    finishCustomAction(opt.execute(mob, p, { pRalsei, pOwca, timingOffset: d.damage }));
                } else if (cfg && d.action === 'magic') {
                    const opt = (cfg.magicOptions || []).find(o => o.id === d.optionId);
                    if (!opt || !partyOk(opt.requiresParty)) {
                        sendBattleState(p, mob, 'menu');
                        return;
                    }
                    finishCustomAction(opt.execute(mob, p, { pRalsei, pOwca }));
                } else if (cfg && d.action === 'spare' && typeof cfg.onSpare === 'function') {
                    finishCustomAction(cfg.onSpare(mob, p, { pRalsei, pOwca }));
                } else if (d.action === 'act') {
                    // Specific to Lancer for tutorial
                    mob.battle.tired = true;
                    if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '* You told Lancer his bike looks cool. He seems tired.' }));
                    mob.battle.state = 'enemy_turn_realtime';
                    mob.battle.timer = 7.0;
                    if (client) client.send(JSON.stringify({ type: 'battle_state', state: 'enemy_turn_realtime' }));
                } else if (d.action === 'magic') {
                    if (mob.battle.tired) {
                        if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '* Ralsei used Pacify!' }));
                        endDeltaruneBattle(mob);
                    } else {
                        if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '* Ralsei tried to Pacify, but the enemy is not tired.' }));
                        mob.battle.state = 'enemy_turn_realtime';
                        mob.battle.timer = 7.0;
                        if (client) client.send(JSON.stringify({ type: 'battle_state', state: 'enemy_turn_realtime' }));
                    }
                } else if (d.action === 'spare') {
                    if (mob.battle.tired) {
                        if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '* You spared the enemy!' }));
                        endDeltaruneBattle(mob);
                    } else {
                        if (client) client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: '* The enemy is not ready to be spared.' }));
                        mob.battle.state = 'enemy_turn_realtime';
                        mob.battle.timer = 7.0;
                        if (client) client.send(JSON.stringify({ type: 'battle_state', state: 'enemy_turn_realtime' }));
                    }
                }
            }

            if (d.type === 'respawn' && p.dim === 'ch5_garden') {
                const rp = getCh5RespawnPos(p);
                p.health = 20;
                p.x = rp.x; p.y = rp.y; p.z = rp.z;
                broadcast({ type: 'entity_update', mob: p });
                ws.send(JSON.stringify({ type: 'teleport', x: rp.x, y: rp.y, z: rp.z, dim: 'ch5_garden' }));
                ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory })); 
                return;
            }

            if (d.type === 'spamton_kromer_payment') {
                if (p.inventory['dark_dollar'] >= d.amount) {
                    p.inventory['dark_dollar'] -= d.amount;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }
            }

            if (d.type === 'ch3_win') {
                const hasOwca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id);
                if (hasOwca) {
                    p.deltaruneCompletedWithOwca = true;
                    ws.send(JSON.stringify({ type: 'deltarune_text', text: [
                        "* You survived the TV Show.",
                        "* Owca's presence warped the timeline.",
                        "* You skipped Chapter 4 and saved the world.",
                        "* (You got 100 Emeralds!)"
                    ]}));
                    ws.send(JSON.stringify({ type: 'deltarune_owca_win' }));
                    p.inventory['emerald'] = (p.inventory['emerald'] || 0) + 100;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                    setTimeout(() => {
                        p.x = 0; p.y = 60; p.z = 0; p.dim = 'overworld';
                        ws.send(JSON.stringify({ type: 'teleport', x: 0, y: 60, z: 0, dim: 'overworld' }));
                        const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === p.id);
                        if (pRalsei) { pRalsei.dim = 'overworld'; pRalsei.x = 5; pRalsei.y = 60; pRalsei.z = 0; broadcast({ type: 'entity_update', mob: pRalsei }); }
                        const pOwca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id);
                        if (pOwca) { pOwca.dim = 'overworld'; pOwca.x = -5; pOwca.y = 60; pOwca.z = 0; broadcast({ type: 'entity_update', mob: pOwca }); }
                        
                        for (const k of worldBlocks.keys()) { if (k.endsWith(',dark_world')) worldBlocks.delete(k); }
                        for (let i = mobs.length - 1; i >= 0; i--) { if (mobs[i].dim === 'dark_world' && !mobs[i].inParty) mobs[i].isDead = true; }
                        broadcast({ type: 'reset_dimension', dim: 'dark_world' });
                        generateDarkWorldServer(); 
                    }, 8000);
                } else {
                    ws.send(JSON.stringify({ type: 'deltarune_text', text: [
                        "* You survived the TV Show.",
                        "* But the earth shakes...",
                        "* Falling into the abyss of Chapter 4..."
                    ]}));
                    setTimeout(() => {
                        for (const k of worldBlocks.keys()) { if (k.endsWith(',dark_world')) worldBlocks.delete(k); }
                        for (let i = mobs.length - 1; i >= 0; i--) { if (mobs[i].dim === 'dark_world' && !mobs[i].inParty) mobs[i].isDead = true; }
                        broadcast({ type: 'reset_dimension', dim: 'dark_world' });
                        
                        const updates = [];
                        for(let x=-20; x<=20; x++) { 
                            for(let z=-20; z<=20; z++) { 
                                addBlock(x*5, 0, z*5, 'bedrock', 'dark_world'); 
                                updates.push({ x: x*5, y: 0, z: z*5, type: 'bedrock', dim: 'dark_world' });
                            } 
                        }
                        if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });

                        const t = spawnMob('titan', 0, 10, 40, 'dark_world'); t.titanEncounter = true;
                        spawnMob('knight', 0, 5, 20, 'dark_world');
                        
                        p.x = 0; p.y = 20; p.z = 0; p.dim = 'dark_world';
                        ws.send(JSON.stringify({ type: 'teleport', x: 0, y: 20, z: 0, dim: 'dark_world' }));
                        
                        const pRalsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === p.id);
                        if (pRalsei) { pRalsei.x = 5; pRalsei.y = 20; pRalsei.z = 0; broadcast({ type: 'entity_update', mob: pRalsei }); }
                    }, 8000);
                }
            }

            if (d.type === 'admin_gamemode_toggle') {
                if (d.targetId === 'self') d.targetId = id;
                // Security Check: Only the Host can do this
                if (id !== hostId) return;

                const targetPlayer = players.get(d.targetId);
                if (targetPlayer) {
                    // Toggle Mode
                    targetPlayer.mode = (targetPlayer.mode === 'creative') ? 'survival' : 'creative';
                    
                    // Reset health if switching to survival
                    if (targetPlayer.mode === 'survival') targetPlayer.health = 20;

                    // Notify Target
                    const targetClient = getClientById(d.targetId);
                    if (targetClient) {
                        targetClient.send(JSON.stringify({ type: 'gamemode', mode: targetPlayer.mode, isHost: (d.targetId === hostId) }));
                        // If switching to survival, ensure they have health UI update
                        targetClient.send(JSON.stringify({ type: 'damage', health: targetPlayer.health }));
                    }

                    // Notify Everyone (to update nametags/behavior if needed)
                    console.log(`Host toggled ${targetPlayer.username} to ${targetPlayer.mode}`);
                }
            }
            // --- ACTIVATE END FRAME ---
            if (d.type === 'activate_end_frame') {
                if (!canActivatePortalsAtServer(d.x, d.z, d.dim)) return;
                // 1. Check Dist
                const dist = Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z);
                if (dist > 10 * BLOCK_SIZE) return;

                // 2. Check Block is Frame
                const key = getKey(d.x, d.y, d.z, d.dim);
                const block = worldBlocks.get(key);
                if (!block || block.type !== 'end_frame') return;

                // 3. Check/Consume Item
                if (p.mode === 'survival') {
                    if (!p.inventory['eye_of_ender'] || p.inventory['eye_of_ender'] <= 0) return;
                    p.inventory['eye_of_ender']--;
                    ws.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }

                // 4. Update Block
                worldBlocks.set(key, { type: 'end_frame_filled', state: {} });
                broadcast({ type: 'block_update', x: d.x, y: d.y, z: d.z, blockType: 'end_frame_filled', dim: d.dim, state: {} });
                
                // 5. Check Portal
                checkPortalServer(d.x, d.y, d.z, d.dim);
            }

            // --- IGNITE NETHER PORTAL ---
            if (d.type === 'ignite_portal') {
                if (!canActivatePortalsAtServer(d.x, d.z, d.dim)) return;
                const dist = Math.hypot(p.x - d.x, p.y - d.y, p.z - d.z);
                if (dist > 10 * BLOCK_SIZE) return;
                checkNetherPortalServer(d.x, d.y, d.z, d.dim);
            }

            // --- PLAYER PORTAL TRAVEL ---
            if (d.type === 'create_dark_fountain') {
                if (d.sOff) p.spamtonSpotifyOff = true;
                p.determinationTimer = 0;
                ws.send(JSON.stringify({ type: 'status_sync', determinationTimer: 0 }));
                
                setTimeout(() => {
                    const targetDim = d.targetDim || 'dark_world';
                    p.dim = targetDim;
                    p.x = 0; p.y = 20; p.z = 0;
                    p.vx = 0; p.vy = 0; p.vz = 0;
                    
                    if (targetDim === 'ch5_garden') {
                        p.x = 0; p.y = 15; p.z = 0;
                        p.chestDesertIntroSeen = false;
                        chestDesertSkyBlocks.length = 0;
                        for (const k of worldBlocks.keys()) { if (k.endsWith(',ch5_garden')) worldBlocks.delete(k); }
                        for (let i = mobs.length - 1; i >= 0; i--) {
                            if (mobs[i].dim === 'ch5_garden' && !mobs[i].inParty) mobs.splice(i, 1);
                        }
                        broadcast({ type: 'reset_dimension', dim: 'ch5_garden' });

                        generateCh5GardenServer();

                        let owca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id && !m.isDead);
                        if (!owca) {
                            owca = spawnMob('owca', -5, 15, 5, 'ch5_garden');
                            owca.ownerId = p.id;
                        } else {
                            owca.dim = 'ch5_garden';
                            owca.x = -5; owca.y = 15; owca.z = 5;
                        }
                        owca.ownerSessionId = p.sessionId;
                        owca.inParty = true;
                        broadcast({ type: 'entity_update', mob: owca });

                        let ralsei = mobs.find(m => m.type === 'ralsei' && m.ownerId === p.id && !m.isDead);
                        if (!ralsei) {
                            ralsei = spawnMob('ralsei', -5, 15, -5, 'ch5_garden');
                            ralsei.ownerId = p.id;
                        } else {
                            ralsei.dim = 'ch5_garden';
                            ralsei.x = -5; ralsei.y = 15; ralsei.z = -5;
                        }
                        ralsei.ownerSessionId = p.sessionId;
                        ralsei.inParty = true;
                        broadcast({ type: 'entity_update', mob: ralsei });

                        const updates = [];
                        for (const [k, blockData] of worldBlocks.entries()) {
                            if (k.endsWith(',ch5_garden')) {
                                const parts = k.split(',');
                                updates.push({
                                    x: parseInt(parts[0]),
                                    y: parseInt(parts[1]),
                                    z: parseInt(parts[2]),
                                    type: blockData.type,
                                    dim: 'ch5_garden',
                                    state: blockData.state || {}
                                });
                            }
                        }
                        if (updates.length > 0) broadcast({ type: 'world_sync', modifications: updates });
                        ws.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You have entered Chapter 5: The Garden of Hopes and Dreams.' }));
                    } else {
                        const owca = mobs.find(m => m.type === 'owca' && m.ownerId === p.id && !m.isDead);
                        if (owca) {
                            owca.dim = targetDim;
                            owca.x = 5; owca.y = 20; owca.z = 0;
                            owca.inParty = true;
                            broadcast({ type: 'entity_update', mob: owca });
                            ws.send(JSON.stringify({ type: 'deltarune_text', text: [
                                "* Owca fell into the dark world with you.",
                                "* It joined the party!"
                            ]}));
                        }
                    }

                    ws.send(JSON.stringify({ 
                        type: 'teleport', 
                        x: p.x, y: p.y, z: p.z, 
                        dim: targetDim 
                    }));
                }, 5500); // Wait for the 5.5s Cutscene to end
            }

            if (d.type === 'portal_travel') {
                const originDim = p.dim;
                let finalDim = d.destDim;
                let dest = { x: 0, y: 60, z: 0 };
                if (originDim === 'ch5_garden' && (d.portalType === 'portal' || d.portalType === 'nether_portal')) {
                    p.leftCh5ViaDesertPortal = true;
                }
                
                if (d.portalType === 'portal') {
                    if (originDim === 'the_end') {
                        if (p.enteredEndFromCh5) {
                            p.enteredEndFromCh5 = false;
                            finalDim = 'ch5_garden';
                            dest = getCh5RespawnPos(p);
                        } else {
                            finalDim = 'overworld';
                            dest = { x: 0, y: 60, z: 0 };
                        }
                    } else {
                        p.enteredEndFromCh5 = (originDim === 'ch5_garden');
                        finalDim = 'the_end';
                        dest = { x: 0, y: 60, z: 0 };
                    }
                } else if (d.portalType === 'chest_desert_portal') {
                    finalDim = 'ch5_garden';
                    const pBlk = worldBlocks.get(getKey(d.portalX, d.portalY, d.portalZ, originDim));
                    if (pBlk && pBlk.state && typeof pBlk.state.sourceX === 'number') {
                        dest = { x: pBlk.state.sourceX, y: pBlk.state.sourceY + 5, z: pBlk.state.sourceZ };
                    } else {
                        dest = { x: 445 * BLOCK_SIZE, y: 20, z: 0 };
                    }
                } else {
                    // Nether Portal (Overworld <-> Nether or Chest Desert -> linked Chest Desert Nether Portal)
                    finalDim = (originDim === 'the_nether') ? 'overworld' : 'the_nether';
                    dest = findOrGeneratePortal(p.x, p.y, p.z, finalDim, originDim);
                }

                // Update Player
                p.dim = finalDim;
                p.x = dest.x; p.y = dest.y; p.z = dest.z;
                p.vx = 0; p.vy = 0; p.vz = 0;
                
                // Tell Client to Switch
                ws.send(JSON.stringify({ 
                    type: 'teleport', 
                    x: dest.x, y: dest.y, z: dest.z, 
                    dim: finalDim,
                    enteredEndFromCh5: !!p.enteredEndFromCh5
                }));
            }

            if (d.type === 'end_void_return') {
                if (p && p.dim === 'the_end' && p.enteredEndFromCh5) {
                    p.enteredEndFromCh5 = false;
                    const rp = getCh5RespawnPos(p);
                    p.dim = 'ch5_garden';
                    p.x = rp.x; p.y = rp.y; p.z = rp.z;
                    p.vx = 0; p.vy = 0; p.vz = 0;
                    ws.send(JSON.stringify({
                        type: 'teleport',
                        x: rp.x, y: rp.y, z: rp.z,
                        dim: 'ch5_garden',
                        enteredEndFromCh5: false
                    }));
                }
            }

            // --- MULTIPLAYER ANOMALIES ---
            if (d.type === 'host_snapshot') {
                hostHTMLSnapshot = d.html;
                if (d.coreCode) hostCoreClientCode = d.coreCode;
                console.log(`Received pristine reality snapshot from Host (full: ${d.html?.length || 0} chars, core: ${d.coreCode?.length || 0} chars).`);
            }

            if (d.type === 'trigger_anomaly') {
                if (!hostHTMLSnapshot) {
                    console.error("Cannot trigger anomaly: No host snapshot available.");
                    return;
                }
                console.log("Anomaly triggered in MP! Contacting higher dimensions...");
                
                // Process the OpenAI request asynchronously so the server event loop doesn't block entirely
                (async () => {
                    try {
                        const serverSource = fs.readFileSync(__filename, 'utf8');
                        const clientContext = hostCoreClientCode || extractFallbackCoreClientHTML(hostHTMLSnapshot);
                        const serverContext = buildAnomalyServerContext(serverSource);
                        
                        const promptStr = `You are an anomalous AI entity altering a Javascript voxel game.
The game has a Client (HTML/Three.js) and a Server (Node.js). Below are the CORE functions from both sides (only the relevant core functions are shown; your diffs will be patched into the full files).
Your task: Add 2 or 3 simple, obvious, and eerie SCP-like anomalies simultaneously.
You MUST include an equal balance of changes that affect GAMEPLAY (Server/Client physics & mechanics) and AMBIENCE (Client visuals/audio).
DO NOT add new mobs or complex AI loops.

Output ONLY diff blocks. Optionally tag each block's target (CLIENT or SERVER) right after SEARCH. Format:
<<<<<<< SEARCH CLIENT
[exact original code snippet from the provided code]
=======
[new anomalous code snippet]
>>>>>>> REPLACE

Make sure each SEARCH block includes 2-5 lines of surrounding context from the provided snippets so it matches unambiguously. Keep your code syntactically valid and robust.`;
                        
                        const userContent = `=== CORE CLIENT FUNCTIONS ===\n${clientContext}\n\n=== SERVER JS ===\n${serverContext}`;
                        // const userContent = `=== CORE CLIENT FUNCTIONS ===\n${clientContext}\n\n=== CORE SERVER FUNCTIONS ===\n${serverContext}`;
                        
                        // Native fetch (requires Node v18+)
                        const response = await fetch('https://api.openai.com/v1/chat/completions', {
                            method: 'POST',
                            headers: { 'Content-Type': 'application/json', 'Authorization': `Bearer ${d.apiKey}` },
                            body: JSON.stringify({
                                model: 'gpt-5-mini',
                                messages: [
                                    { role: 'system', content: promptStr },
                                    { role: 'user', content: userContent }
                                ],
                                max_completion_tokens: 32000
                            })
                        });
                        
                        const data = await response.json();
                        if (data.error) throw new Error(data.error.message);
                        
                        const patch = data.choices[0].message.content;
                        
                        const { clientRes, serverRes, routingLog } = applySmartPatchesDual(hostHTMLSnapshot, serverSource, patch);
                        console.log(`Anomaly shifts applied: Client(${clientRes.count}), Server(${serverRes.count})`);
                        routingLog.forEach(line => console.log('  [Patch]', line));

                        writeAnomalyLogServer({
                            snapshot: hostHTMLSnapshot,
                            rawPatch: patch,
                            patchedClientHTML: clientRes.patched,
                            summary: `Client: ${clientRes.count} hunks, Server: ${serverRes.count} hunks\n` + routingLog.join('\n')
                        });
                        
                        // Save State for Migration
                        saveWorld(clientRes.patched, 'anomaly_server_state.json');
                        
                        // Broadcast to all clients to reboot (with delay so server can reboot & bind port first)
                        const REBOOT_DELAY_MS = 4500;
                        wss.clients.forEach(c => {
                            if (c.readyState === WebSocket.OPEN) {
                                const pData = players.get(c.playerId);
                                if (pData) {
                                    c.send(JSON.stringify({
                                        type: 'reality_rewritten',
                                        newHTML: clientRes.patched,
                                        sessionId: pData.sessionId,
                                        delayMs: REBOOT_DELAY_MS
                                    }));
                                }
                            }
                        });
                        
                        // Write temporary server script, flush WS frames, release port, then spawn detached process
                        fs.writeFileSync('temp_server.js', serverRes.patched);
                        console.log("Rebooting server into anomalous reality... (Check server.log for output)");

                        setTimeout(() => {
                            wss.clients.forEach(c => { try { c.close(); } catch(e) {} });
                            const spawnNextServer = () => {
                                const out = fs.openSync('./server.log', 'a');
                                const err = fs.openSync('./server.log', 'a');
                                const child = spawn(process.argv[0], ['temp_server.js', ...process.argv.slice(2)], {
                                    detached: true,
                                    stdio: ['ignore', out, err]
                                });
                                child.unref();
                                process.exit(0);
                            };
                            try {
                                wss.close(() => spawnNextServer());
                            } catch (e) {
                                spawnNextServer();
                            }
                        }, 450);
                        
                    } catch(e) {
                        console.error("MP Anomaly failed:", e);
                    }
                })();
            }

        } catch(e) { console.error("Error handling message:", e); }
    });
    
    ws.on('close', () => {
        // Free any villagers trading with this player
        const mob = mobs.find(m => m.tradingWith === id);
        if (mob) mob.tradingWith = null;

        const leavingPlayer = players.get(id);
        if (leavingPlayer && leavingPlayer.username && leavingPlayer.username !== 'Guest') {
            pendingSessions.set(leavingPlayer.sessionId, leavingPlayer);
        }

        players.delete(id);
        if (id === hostId) {
            console.log("Host left. Migrating...");
            assignHost();
        }
    });
});

// --- MYSTERIOUS DOOR: CORE CONTEXT EXTRACTION, SMART PATCHER & LOGGING ---
function buildAnomalyServerContext(serverSource) {
    const parts = [
        '// Available server globals: players, mobs, worldBlocks, projectiles, spawners, worldTime, DAY_DURATION, BLOCK_SIZE, broadcast, getClientById, getKey, addBlock'
    ];
    const fns = [
        ['checkHazardDamage', checkHazardDamage],
        ['createExplosion', createExplosion],
        ['createVoidExplosion', createVoidExplosion],
        ['updateFluids', updateFluids],
        ['getLightPowerAt', getLightPowerAt]
    ];
    for (const [name, fn] of fns) {
        if (typeof fn === 'function') parts.push(`\n// --- SERVER: ${name} ---\n${fn.toString()}`);
    }
    const sliceBetween = (src, startMarker, endMarker, label) => {
        const s = src.indexOf(startMarker);
        if (s < 0) return;
        const e = endMarker ? src.indexOf(endMarker, s + startMarker.length) : src.length;
        if (e > s) parts.push(`\n// --- SERVER: ${label} ---\n${src.slice(s, e)}`);
    };
    sliceBetween(serverSource, "if(d.type === 'block_place')", "if (d.type === 'interact_redstone')", 'block_place handler');
    sliceBetween(serverSource, "if(d.type === 'block_break')", "// --- PLAYER INTERACTS WITH ENTITY ---", 'block_break & entity_hit handlers');
    sliceBetween(serverSource, "setInterval(() => {\n    const time = performance.now();", "console.log(\"Server running", 'main 50ms tick loop');
    return parts.join('\n');
}

function extractFallbackCoreClientHTML(html) {
    // Fallback if a client somehow connected without sending coreCode
    const names = ['class SoundManager', 'class ParticleSystem', 'class CelestialManager', 'function createBlockTexture', 'function placeBlockInteraction', 'function breakBlockInteraction', 'function updatePhysics', 'function updateDayNightCycle', 'function animate'];
    const parts = [];
    for (const marker of names) {
        const idx = html.indexOf(marker);
        if (idx < 0) continue;
        let depth = 0, started = false, end = idx;
        for (let i = idx; i < html.length && i < idx + 25000; i++) {
            const ch = html[i];
            if (ch === '{') { depth++; started = true; }
            else if (ch === '}') { depth--; if (started && depth === 0) { end = i + 1; break; } }
        }
        if (end > idx) parts.push(html.slice(idx, end));
    }
    return parts.length > 0 ? parts.join('\n\n') : html.slice(0, 60000);
}

function normalizeCodeLineServer(line) {
    const noComment = line.replace(/(^|[^:])\/\/.*$/, '$1');
    return noComment
        .replace(/\s+/g, ' ')
        .replace(/\s*([(){}\[\];,.:=+\-*/<>!&|?])\s*/g, '$1')
        .trim();
}

function lineDiceSimilarityServer(a, b) {
    if (a === b) return 1.0;
    if (!a || !b) return 0.0;
    if (a.length < 2 || b.length < 2) return a === b ? 1.0 : 0.0;
    const bigrams = new Map();
    for (let i = 0; i < a.length - 1; i++) {
        const bg = a.slice(i, i + 2);
        bigrams.set(bg, (bigrams.get(bg) || 0) + 1);
    }
    let overlap = 0;
    for (let i = 0; i < b.length - 1; i++) {
        const bg = b.slice(i, i + 2);
        const cnt = bigrams.get(bg) || 0;
        if (cnt > 0) { overlap++; bigrams.set(bg, cnt - 1); }
    }
    return (2 * overlap) / ((a.length - 1) + (b.length - 1));
}

function reindentReplacementServer(replaceStr, targetIndent) {
    const repLines = replaceStr.split('\n');
    const firstNonEmpty = repLines.find(l => l.trim().length > 0);
    if (!firstNonEmpty) return replaceStr;
    const baseIndent = (firstNonEmpty.match(/^\s*/) || [''])[0];
    if (baseIndent === targetIndent) return replaceStr;
    return repLines.map(l => {
        if (!l.trim()) return l;
        if (l.startsWith(baseIndent)) return targetIndent + l.slice(baseIndent.length);
        return targetIndent + l.trimStart();
    }).join('\n');
}

function parseAnomalyPatchHunksServer(patchText) {
    const clean = (patchText || '').replace(/\r\n/g, '\n');
    const lines = clean.split('\n');
    const hunks = [];
    const detectHint = (txt) => {
        const low = (txt || '').toLowerCase();
        if (low.includes('server') || low.includes('.js')) return 'server';
        if (low.includes('client') || low.includes('.html')) return 'client';
        return null;
    };

    let i = 0;
    while (i < lines.length) {
        const startMatch = lines[i].match(/^\s*<{3,}\s*SEARCH\b(.*)$/i);
        if (startMatch) {
            const hint = detectHint(startMatch[1]) || detectHint(i > 0 ? lines[i - 1] : '');
            const searchLines = [];
            const replaceLines = [];
            i++;
            while (i < lines.length && !/^\s*={3,}\s*$/.test(lines[i])) {
                searchLines.push(lines[i]);
                i++;
            }
            if (i >= lines.length) break;
            i++; // skip =======
            while (i < lines.length && !/^\s*>{3,}\s*REPLACE\b.*$/i.test(lines[i])) {
                replaceLines.push(lines[i]);
                i++;
            }
            if (i < lines.length) {
                hunks.push({
                    findStr: searchLines.join('\n').replace(/^\n+|\n+$/g, ''),
                    replaceStr: replaceLines.join('\n').replace(/^\n|\n$/g, ''),
                    targetHint: hint
                });
                i++;
            }
            continue;
        }
        i++;
    }

    // Fallback: parse unified diff (@@ hunks) if AI used git-diff syntax instead of SEARCH/REPLACE
    if (hunks.length === 0 && /^@@\s+-\d+/m.test(clean)) {
        let curHint = null;
        let idx = 0;
        while (idx < lines.length) {
            if (/^(\+\+\+|---)\s+/.test(lines[idx])) {
                curHint = detectHint(lines[idx]) || curHint;
                idx++; continue;
            }
            if (/^@@\s+-\d+/.test(lines[idx])) {
                idx++;
                const fLines = [], rLines = [];
                while (idx < lines.length && !/^@@\s+-\d+/.test(lines[idx]) && !/^(\+\+\+|---)\s+/.test(lines[idx])) {
                    const ln = lines[idx];
                    if (ln.startsWith('-')) fLines.push(ln.slice(1));
                    else if (ln.startsWith('+')) rLines.push(ln.slice(1));
                    else if (ln.startsWith(' ')) { fLines.push(ln.slice(1)); rLines.push(ln.slice(1)); }
                    else if (ln === '') { fLines.push(''); rLines.push(''); }
                    idx++;
                }
                if (fLines.some(l => l.trim())) {
                    hunks.push({ findStr: fLines.join('\n'), replaceStr: rLines.join('\n'), targetHint: curHint });
                }
                continue;
            }
            idx++;
        }
    }
    return hunks;
}

function findBestMatchInSourceServer(rawSrc, findStr, replaceStr) {
    if (!findStr || !findStr.trim()) return null;
    const src = rawSrc.replace(/\r\n/g, '\n');

    // Tier 0: Handle ellipsis abbreviation lines (e.g. "// ..." or "...") like a human reading skipped middle code
    const ellipsisRx = /^\s*(?:\/\/\s*|\/\*\s*)?\.\.\.(?:\s*\*\/)?\s*$/;
    const fRawLines = findStr.split('\n');
    if (fRawLines.some(l => ellipsisRx.test(l))) {
        const fSegs = [];
        let cur = [];
        for (const l of fRawLines) {
            if (ellipsisRx.test(l)) { if (cur.length) { fSegs.push(cur.join('\n')); cur = []; } }
            else cur.push(l);
        }
        if (cur.length) fSegs.push(cur.join('\n'));

        const rRawLines = replaceStr.split('\n');
        const rSegs = [];
        let rCur = [];
        for (const l of rRawLines) {
            if (ellipsisRx.test(l)) { if (rCur.length) { rSegs.push(rCur.join('\n')); rCur = []; } }
            else rCur.push(l);
        }
        if (rCur.length) rSegs.push(rCur.join('\n'));

        if (fSegs.length >= 2) {
            const matchedSegs = [];
            let cursor = 0;
            let allOk = true;
            for (const seg of fSegs) {
                const sub = findBestMatchInSourceServer(src.slice(cursor), seg, seg);
                if (!sub || (matchedSegs.length > 0 && sub.start > 8000)) { allOk = false; break; }
                matchedSegs.push({ start: cursor + sub.start, end: cursor + sub.end, indent: sub.indent });
                cursor = cursor + sub.end;
            }
            if (allOk) {
                if (rSegs.length === fSegs.length) {
                    let stitched = '';
                    for (let s = 0; s < matchedSegs.length; s++) {
                        stitched += reindentReplacementServer(rSegs[s], matchedSegs[s].indent);
                        if (s + 1 < matchedSegs.length) {
                            stitched += src.slice(matchedSegs[s].end, matchedSegs[s + 1].start);
                        }
                    }
                    return { start: matchedSegs[0].start, end: matchedSegs[matchedSegs.length - 1].end, replacement: stitched, score: 0.94, method: 'ellipsis-preserve' };
                }
                return {
                    start: matchedSegs[0].start,
                    end: matchedSegs[matchedSegs.length - 1].end,
                    replacement: reindentReplacementServer(replaceStr, matchedSegs[0].indent),
                    score: 0.91,
                    method: 'ellipsis-span'
                };
            }
        }
    }

    // Tier 1: Exact substring match
    const exactIdx = src.indexOf(findStr);
    if (exactIdx !== -1) {
        return { start: exactIdx, end: exactIdx + findStr.length, replacement: replaceStr, score: 1.0, method: 'exact', indent: '' };
    }

    const srcLines = src.split('\n');
    const lineOffsets = new Array(srcLines.length);
    let acc = 0;
    for (let i = 0; i < srcLines.length; i++) { lineOffsets[i] = acc; acc += srcLines[i].length + 1; }
    const spanForLines = (sLine, eLine) => ({
        start: lineOffsets[sLine],
        end: lineOffsets[eLine] + srcLines[eLine].length,
        indent: (srcLines[sLine].match(/^\s*/) || [''])[0]
    });

    // Tier 2: Indentation-insensitive trimmed-line sequence match
    const trimmedFind = fRawLines.map(l => l.trim());
    while (trimmedFind.length && !trimmedFind[0]) trimmedFind.shift();
    while (trimmedFind.length && !trimmedFind[trimmedFind.length - 1]) trimmedFind.pop();
    if (trimmedFind.length > 0) {
        for (let i = 0; i <= srcLines.length - trimmedFind.length; i++) {
            if (srcLines[i].trim() !== trimmedFind[0]) continue;
            let ok = true;
            for (let j = 1; j < trimmedFind.length; j++) {
                if (srcLines[i + j].trim() !== trimmedFind[j]) { ok = false; break; }
            }
            if (ok) {
                const sp = spanForLines(i, i + trimmedFind.length - 1);
                return { ...sp, replacement: reindentReplacementServer(replaceStr, sp.indent), score: 0.97, method: 'trimmed-lines' };
            }
        }
    }

    // Tier 3: Flexible whitespace regex match (single best occurrence)
    try {
        const escaped = findStr.trim().replace(/[.*+?^${}()|[\]\\]/g, '\\$&').replace(/\s+/g, '\\s+');
        const rx = new RegExp(escaped);
        const m = rx.exec(src);
        if (m) {
            const lineStart = src.lastIndexOf('\n', m.index) + 1;
            const indent = (src.slice(lineStart, m.index).match(/^\s*/) || [''])[0];
            return {
                start: m.index,
                end: m.index + m[0].length,
                replacement: reindentReplacementServer(replaceStr, indent),
                score: 0.93,
                method: 'whitespace-regex',
                indent
            };
        }
    } catch (e) {}

    // Tier 4: Comment-stripped & punctuation-normalized exact sequence match
    const srcNorm = srcLines.map(normalizeCodeLineServer);
    const findNorm = fRawLines.map(normalizeCodeLineServer).filter(Boolean);
    if (findNorm.length === 0) return null;

    for (let i = 0; i < srcLines.length; i++) {
        if (srcNorm[i] !== findNorm[0]) continue;
        let k = 1, endLine = i;
        let p = i + 1;
        while (k < findNorm.length && p < srcLines.length) {
            if (!srcNorm[p]) { p++; continue; }
            if (srcNorm[p] === findNorm[k]) { endLine = p; k++; p++; }
            else break;
        }
        if (k === findNorm.length) {
            const sp = spanForLines(i, endLine);
            return { ...sp, replacement: reindentReplacementServer(replaceStr, sp.indent), score: 0.90, method: 'normalized-lines' };
        }
    }

    // Tier 5: Human-like fuzzy anchor + sliding-window line alignment
    let best = null;
    if (findNorm.length === 1) {
        for (let i = 0; i < srcLines.length; i++) {
            if (!srcNorm[i]) continue;
            const sim = lineDiceSimilarityServer(srcNorm[i], findNorm[0]);
            if (sim >= 0.84 && (!best || sim > best.score)) {
                const sp = spanForLines(i, i);
                best = { ...sp, replacement: reindentReplacementServer(replaceStr, sp.indent), score: sim, method: 'fuzzy-single-line' };
            }
        }
        return best;
    }

    const candidateStarts = new Set();
    for (let i = 0; i < srcLines.length; i++) {
        if (!srcNorm[i]) continue;
        if (lineDiceSimilarityServer(srcNorm[i], findNorm[0]) >= 0.48) candidateStarts.add(i);
        if (lineDiceSimilarityServer(srcNorm[i], findNorm[findNorm.length - 1]) >= 0.55) {
            for (let back = Math.max(0, i - Math.ceil(findNorm.length * 1.4)); back <= Math.max(0, i - Math.floor(findNorm.length * 0.6)); back++) {
                if (srcNorm[back]) candidateStarts.add(back);
            }
        }
    }

    for (const s of candidateStarts) {
        let p = s, totalSim = 0, matched = 0, lastMatched = s;
        for (let k = 0; k < findNorm.length; k++) {
            let bestKSim = -1, bestP = -1;
            const maxLook = Math.min(srcLines.length - 1, p + 4);
            for (let scan = p; scan <= maxLook; scan++) {
                if (!srcNorm[scan]) continue;
                const sim = lineDiceSimilarityServer(srcNorm[scan], findNorm[k]);
                if (sim > bestKSim) { bestKSim = sim; bestP = scan; }
            }
            if (bestP >= 0 && bestKSim >= 0.42) {
                totalSim += bestKSim;
                matched++;
                lastMatched = bestP;
                p = bestP + 1;
            }
        }
        const coverage = matched / findNorm.length;
        const avgSim = totalSim / findNorm.length;
        const anchorBonus = (lineDiceSimilarityServer(srcNorm[s], findNorm[0]) + lineDiceSimilarityServer(srcNorm[lastMatched], findNorm[findNorm.length - 1])) * 0.05;
        const score = avgSim * 0.85 + coverage * 0.15 + anchorBonus;
        if (coverage >= 0.68 && score >= 0.74 && (!best || score > best.score)) {
            const sp = spanForLines(s, lastMatched);
            best = { ...sp, replacement: reindentReplacementServer(replaceStr, sp.indent), score: Math.min(0.89, score), method: 'fuzzy-window' };
        }
    }
    return best;
}

function validatePatchedSyntaxServer(code, isHTML) {
    try {
        if (!isHTML) {
            new vm.Script(code);
            return { ok: true };
        }
        const rx = /<script(?![^>]*\bsrc=)[^>]*>([\s\S]*?)<\/script>/gi;
        let largest = '', m;
        while ((m = rx.exec(code)) !== null) {
            if (m[1].length > largest.length) largest = m[1];
        }
        if (largest) new vm.Script(largest);
        return { ok: true };
    } catch (e) {
        return { ok: false, error: e.message };
    }
}

function applyHunkListValidatedServer(source, hunks, isHTML, label) {
    const normalizedSrc = source.replace(/\r\n/g, '\n');
    const logs = [];

    const runApply = (list) => {
        let cur = normalizedSrc;
        let applied = 0;
        const localLogs = [];
        for (let idx = 0; idx < list.length; idx++) {
            const h = list[idx];
            const match = findBestMatchInSourceServer(cur, h.findStr, h.replaceStr);
            if (!match) {
                localLogs.push(`${label} hunk #${idx + 1}: NO MATCH`);
                continue;
            }
            const next = cur.slice(0, match.start) + match.replacement + cur.slice(match.end);
            cur = next;
            applied++;
            localLogs.push(`${label} hunk #${idx + 1}: APPLIED via ${match.method} (score ${match.score.toFixed(2)})`);
        }
        return { patched: cur, count: applied, logs: localLogs };
    };

    // Fast path: apply all routed hunks together and check syntax
    const batch = runApply(hunks);
    const batchValid = validatePatchedSyntaxServer(batch.patched, isHTML);
    if (batchValid.ok) {
        return batch;
    }

    // Safe fallback: apply hunks one by one, rolling back any single hunk that breaks JS syntax
    logs.push(`${label} batch syntax check failed (${batchValid.error}); re-applying hunks individually...`);
    let cur = normalizedSrc;
    let applied = 0;
    for (let idx = 0; idx < hunks.length; idx++) {
        const h = hunks[idx];
        const match = findBestMatchInSourceServer(cur, h.findStr, h.replaceStr);
        if (!match) { logs.push(`${label} hunk #${idx + 1}: NO MATCH`); continue; }
        const candidate = cur.slice(0, match.start) + match.replacement + cur.slice(match.end);
        const check = validatePatchedSyntaxServer(candidate, isHTML);
        if (check.ok) {
            cur = candidate;
            applied++;
            logs.push(`${label} hunk #${idx + 1}: APPLIED via ${match.method} (score ${match.score.toFixed(2)})`);
        } else {
            logs.push(`${label} hunk #${idx + 1}: REVERTED (SyntaxError: ${check.error})`);
        }
    }
    return { patched: cur, count: applied, logs };
}

function applySmartPatchesDual(clientHTML, serverJS, patchText) {
    const hunks = parseAnomalyPatchHunksServer(patchText);
    const clientHunks = [];
    const serverHunks = [];
    const routingLog = [];

    for (let i = 0; i < hunks.length; i++) {
        const h = hunks[i];
        const cMatch = findBestMatchInSourceServer(clientHTML, h.findStr, h.replaceStr);
        const sMatch = findBestMatchInSourceServer(serverJS, h.findStr, h.replaceStr);
        const cScore = cMatch ? cMatch.score + (h.targetHint === 'client' ? 0.15 : 0) : -1;
        const sScore = sMatch ? sMatch.score + (h.targetHint === 'server' ? 0.15 : 0) : -1;

        if (cScore < 0 && sScore < 0) {
            routingLog.push(`Hunk #${i + 1}: unmatched in both Client & Server`);
        } else if (cScore >= sScore) {
            clientHunks.push(h);
        } else {
            serverHunks.push(h);
        }
    }

    const clientRes = applyHunkListValidatedServer(clientHTML, clientHunks, true, 'Client');
    const serverRes = applyHunkListValidatedServer(serverJS, serverHunks, false, 'Server');
    return {
        clientRes,
        serverRes,
        routingLog: [...routingLog, ...clientRes.logs, ...serverRes.logs]
    };
}

function writeAnomalyLogServer({ snapshot, rawPatch, patchedClientHTML, summary }) {
    if (!anomalyLogPath) return;
    try {
        const entry = [
            `\n================================================================================`,
            `MYSTERIOUS DOOR EVENT @ ${new Date().toISOString()}`,
            `SUMMARY:\n${summary}`,
            `\n--- [1] REALITY SNAPSHOT (PRE-PATCH CLIENT HTML) ---\n${snapshot}`,
            `\n--- [2] AI GENERATED PATCHES ---\n${rawPatch}`,
            `\n--- [3] PATCHED CLIENT HTML ---\n${patchedClientHTML}`,
            `================================================================================\n`
        ].join('\n');
        fs.appendFileSync(anomalyLogPath, entry, 'utf8');
        console.log(`Mysterious Door log appended to ${anomalyLogPath}`);
    } catch (e) {
        console.error(`Failed to write Mysterious Door log (${anomalyLogPath}):`, e);
    }
}

initWorld();

// Auto-save every 60 seconds
setInterval(() => {
    saveWorld();
}, 60000);

// Save on shutdown
function handleShutdown() {
    console.log("\nShutting down server...");
    saveWorld();
    process.exit();
}
process.on('SIGINT', handleShutdown);
process.on('SIGTERM', handleShutdown);

setInterval(() => {
    const time = performance.now();
    const delta = (time - prevTime) / 1000;
    
    ticksThisSecond++;
    if (time - lastTpsTime >= 1000) {
        currentTPS = ticksThisSecond / ((time - lastTpsTime) / 1000);
        ticksThisSecond = 0;
        lastTpsTime = time;
    }

    if (delta > 1.0) { prevTime = time; return; } 
    
    const tickStart = performance.now();
    
    updateMobs(delta);

    // Run fluid sim every tick (or throttle if needed)
    updateFluids(delta);
    
    tickRedstoneSensors(delta);

    if (pendingRedstone.size > 0) {
        pendingRedstone.forEach(dim => refreshRedstoneNetworkServer(dim));
        pendingRedstone.clear();
    }
    
    // Attempt Cave Spawning
    attemptCaveMobSpawning();
    attemptSulfurCubeSpawning();
    attemptVoidlingSpawning();
    attemptMercatorSpawning();
    attemptLynxSpawning();

    // Update Spawners, Overworld Chickens, Chest Desert Sky Blocks, & Dropped Items
    updateSpawners(delta);
    updateChickenSpawningServer(delta);
    updateChestDesertServer(delta);
    updateDroppedItemsServer(delta);

    // Status Effects & Void Walker physics
    players.forEach(p => {
        if (p.regenTimer > 0) {
            p.regenTimer -= delta;
            p.regenTick = (p.regenTick || 0) + delta;
            if (p.regenTick > 3) {
                p.regenTick = 0;
                if (p.health < 20 && p.health > 0) {
                    p.health++;
                    const client = getClientById(p.id);
                    if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                }
            }
        }
        if (p.voidWalkerTimer > 0) {
            p.voidWalkerTimer -= delta;
            if (p.voidWalkerTimer < 0) p.voidWalkerTimer = 0;
        }
        if (p.immovableTimer > 0) {
            p.immovableTimer -= delta;
            if (p.immovableTimer < 0) p.immovableTimer = 0;
        }
        if (p.heliumTimer > 0) {
            p.heliumTimer -= delta;
            if (p.heliumTimer < 0) p.heliumTimer = 0;
        }
        if (p.midasTimer > 0) {
            p.midasTimer -= delta;
            const bx = Math.round(p.x / BLOCK_SIZE) * BLOCK_SIZE;
            const bz = Math.round(p.z / BLOCK_SIZE) * BLOCK_SIZE;
            const floorY = Math.round((p.y - 12.5) / BLOCK_SIZE) * BLOCK_SIZE;
            const floorK = getKey(bx, floorY, bz, p.dim);
            const floorBlock = worldBlocks.get(floorK);
            
            if (floorBlock && floorBlock.type !== 'air' && floorBlock.type !== 'bedrock') {
                worldBlocks.delete(floorK);
                broadcast({ type: 'block_update', x: bx, y: floorY, z: bz, blockType: 'air', dim: p.dim });
                
                if (p.mode === 'survival') {
                    p.inventory['gold_nugget'] = (p.inventory['gold_nugget'] || 0) + 1;
                    const client = getClientById(p.id);
                    if (client) client.send(JSON.stringify({ type: 'inventory_update', inventory: p.inventory }));
                }
            }
            if (p.midasTimer < 0) p.midasTimer = 0;
        }
        if (p.determinationTimer > 0) {
            p.determinationTimer -= delta;
            p.detTick = (p.detTick || 0) + delta;
            if (p.detTick > 2) {
                p.detTick = 0;
                p.health--;
                const client = getClientById(p.id);
                if (client) client.send(JSON.stringify({ type: 'damage', health: p.health }));
                if (p.health <= 0) {
                    if (p.in2FAFlow) fail2FAServer(p);
                    else {
                        p.health = 20; p.x = 0; p.y = 60; p.z = 0;
                        if (client) client.send(JSON.stringify({ type: 'respawn', x: 0, y: 60, z: 0 }));
                    }
                }
            }
            if (p.determinationTimer < 0) p.determinationTimer = 0;
        }
        
        // Magic Carpet & Sky Lift Check
        const floorK = getKey(Math.round(p.x/5)*5, Math.round((p.y-12.5)/5)*5, Math.round(p.z/5)*5, p.dim);
        const floorBlock = worldBlocks.get(floorK);
        const feetK = getKey(Math.round(p.x/5)*5, Math.round(p.y/5)*5, Math.round(p.z/5)*5, p.dim);
        const feetBlock = worldBlocks.get(feetK);
        const isMagic = (b) => b && b.type === 'market_carpet_2' && b.state && b.state.isMagicCarpet;
        const isSkyLift = (b) => b && b.type === 'lily_pad' && b.state && b.state.isSkyLift;
        const isPoweredJumpPad = (b) => b && b.type === 'jump_pad' && b.state && b.state.powered;

        if (isPoweredJumpPad(floorBlock) || isPoweredJumpPad(feetBlock)) {
            const nowMs = performance.now();
            if (nowMs - (p.lastJumpPadTime || 0) >= 400) {
                p.lastJumpPadTime = nowMs;
                const client = getClientById(p.id);
                if (client) {
                    client.send(JSON.stringify({ type: 'knockback', vx: 0, vy: 260, vz: 0 }));
                    client.send(JSON.stringify({ type: 'play_jump_pad', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                }
            }
        }
        
        if (isMagic(floorBlock) || isMagic(feetBlock)) {
            if (!p.carpetCooldown) p.carpetCooldown = 0;
            if (worldTime - p.carpetCooldown > 5.0 || worldTime < p.carpetCooldown) { // 5s cooldown
                p.carpetCooldown = worldTime;
                if (p.x > 10000) { p.x = 315; p.y = 30; p.z = 0; }
                else { p.x = 50015; p.y = 30; p.z = 50000; }
                p.vy = 100;
                const client = getClientById(p.id);
                if (client) {
                    client.send(JSON.stringify({ type: 'teleport', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                    client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'The Magic Carpet whisks you away...' }));
                }
            }
        }
        if (isSkyLift(floorBlock) || isSkyLift(feetBlock)) {
            if (!p.carpetCooldown) p.carpetCooldown = 0;
            if (worldTime - p.carpetCooldown > 5.0 || worldTime < p.carpetCooldown) { // 5s cooldown
                p.carpetCooldown = worldTime;
                if (p.y < 100 * BLOCK_SIZE) {
                    p.x = 20015; p.y = 122 * BLOCK_SIZE; p.z = 20000;
                    p.vy = 150;
                    const client = getClientById(p.id);
                    if (client) {
                        client.send(JSON.stringify({ type: 'teleport', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'A geyser of steam blasts you into the Sky Islands!' }));
                    }
                } else {
                    p.x = 15; p.y = 100; p.z = 0;
                    p.vy = 50;
                    const client = getClientById(p.id);
                    if (client) {
                        client.send(JSON.stringify({ type: 'teleport', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                        client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'You drop back down to the Overworld.' }));
                    }
                }
            }
        }

        if (p.y < -600) {
            if (p.voidWalkerTimer > 0) {
                p.y = 150;
                p.vy = 800; // Launch out of void
                p.voidWalkerTimer = 0;
                const client = getClientById(p.id);
                if (client) {
                    client.send(JSON.stringify({ type: 'teleport', x: p.x, y: p.y, z: p.z, dim: p.dim }));
                    client.send(JSON.stringify({ type: 'status_sync', regenTimer: p.regenTimer, voidWalkerTimer: 0 }));
                    client.send(JSON.stringify({ type: 'chat', username: 'SYSTEM', message: 'The Void Charm shatters, saving your life!' }));
                }
            }
        }
    });

    // Check Server 2FA Progress
    players.forEach(p => {
        if (p.in2FAFlow) {
            if (!p.totpSecret) {
                const alive = p.authZombies.filter(zid => {
                    const m = mobs.find(mob => mob.id === zid);
                    return m && !m.isDead;
                });
                if (alive.length === 0) {
                    p.totpSecret = generateBase32Secret();
                    p.totpTimer = 60.0;
                    const client = getClientById(p.id);
                    if (client) client.send(JSON.stringify({ type: 'start_totp', secret: p.totpSecret }));
                }
            } else {
                p.totpTimer -= delta;
                if (p.totpTimer <= 0) {
                    fail2FAServer(p);
                }
            }
        }
    });

    prevTime = time;
    
    broadcast({
        type: 'update',
        players: Array.from(players.values()).map(p => ({
            id: p.id, x: p.x, y: p.y, z: p.z, yaw: p.yaw, dim: p.dim, username: p.username, mode: p.mode, health: p.health
        })),
        mobs: mobs.filter(m => {
            if (m.isDead) return false;
            // Aggressively cull static merchants to save server loop bandwidth!
            if (m.type === 'merchant') {
                for (let p of players.values()) {
                    if (p.dim === m.dim && Math.abs(p.x - m.x) < 250 && Math.abs(p.z - m.z) < 250) return true;
                }
                return false;
            }
            return true;
        }).map(m => ({
            id: m.id, type: m.type, x: m.x, y: m.y, z: m.z, dim: m.dim,
            lookAt: m.lookAt, health: m.health, naturalSpawn: m.naturalSpawn,
            isCharging: m.isCharging, archetype: m.archetype,
            explodeTimer: m.explodeTimer, eatenBlock: m.eatenBlock,
            isInvisible: m.isInvisible, isPeaceful: !!m.isPeaceful
        })),
        timeRatio: worldTime / DAY_DURATION,
        tps: currentTPS,
        tickTime: lastTickDuration
    });
    
    // Tick server-side Weakness & Jumpless status timers + Chapter 5 Mercator encounter
    players.forEach(pl => {
        if (pl.weaknessTimer > 0) {
            pl.weaknessTimer = Math.max(0, pl.weaknessTimer - delta);
        }
        if (pl.jumplessTimer > 0) {
            pl.jumplessTimer = Math.max(0, pl.jumplessTimer - delta);
        }
    });
    updateCh5MercatorEncounterServer(delta);

    // Broadcast Projectiles separately to keep update packet clean (including final empty clear)
    if (projectiles.length > 0 || lastProjectileBroadcastCount > 0) {
        broadcast({
            type: 'projectile_update',
            projectiles: projectiles
        });
        lastProjectileBroadcastCount = projectiles.length;
    }

    if (droppedItems.length > 0 || lastDroppedBroadcastCount > 0) {
        lastDroppedBroadcastCount = droppedItems.length;
        broadcast({
            type: 'dropped_items_update',
            items: droppedItems.map(d => ({
                id: d.id, item: d.item, count: d.count, x: d.x, y: d.y, z: d.z, dim: d.dim
            }))
        });
    }
    
    lastTickDuration = performance.now() - tickStart;
}, 50);

console.log(`Server running on ws://localhost:${port}`);