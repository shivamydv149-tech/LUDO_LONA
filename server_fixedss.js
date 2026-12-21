const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const app = express();
const server = http.createServer(app);
const io = new Server(server, { cors: { origin: '*' } });

app.use(express.json({ limit: '6mb' }));

const PORT = process.env.PORT || 3000;
const DB_FILE = path.join(__dirname, 'data.json');
const UPLOADS_DIR = path.join(__dirname, 'uploads');

if (!fs.existsSync(UPLOADS_DIR)) {
  fs.mkdirSync(UPLOADS_DIR, { recursive: true });
}
app.use('/uploads', express.static(UPLOADS_DIR));

const ADMIN_USER = process.env.ADMIN_USER || 'admin';
const ADMIN_PASS = process.env.ADMIN_PASS || 'ludolona123';
const ADMIN_TOKEN_TTL_MS = 24 * 60 * 60 * 1000; // 24 hours
const adminSessions = new Map(); // token -> expiresAt
const settlingMatches = new Set();

const ENTRY_TIERS = [10, 20, 50, 100, 200, 300, 500, 1000, 1500, 2000, 2500, 3000, 5000];
const HOME_BONUS_PER_GOTI = 56;
const MAX_TURNS_25 = 25;
const FIVE_MIN_MS = 5 * 60 * 1000;
const MATCHMAKING_TIMEOUT_MS = 60 * 1000;
const STALE_MATCH_MS = 30 * 60 * 1000;
const VALID_MODES = ['classic_4goti', '25_turn', '5_minute'];

const MODE_META = {
  '5_minute': {
    label: '5 Minute Mode',
    openGotis: 4,
    maxSkips: 3,
    skipMs: 15 * 1000,
    maxTurns: null,
    durationMs: FIVE_MIN_MS,
    drawRefunds: true
  },
  '25_turn': {
    label: '25 Turn Mode',
    openGotis: 4,
    maxSkips: 3,
    skipMs: 15 * 1000,
    maxTurns: MAX_TURNS_25,
    durationMs: null,
    drawRefunds: true
  },
  classic_4goti: {
    label: 'Classic Ludo',
    openGotis: 2,
    maxSkips: 1,
    skipMs: 60 * 1000,
    maxTurns: null,
    durationMs: null,
    drawRefunds: false
  }
};

const defaultData = {
  settings: {
    minDeposit: 20,
    maxDeposit: 100000,
    minWithdraw: 100,
    maxWithdraw: 5000,
    winnerPercent: 95,
    commissionPercent: 5,
    referralPercent: 2,
    specialScoreBoostMultiplier: 2, // Server-side only; never sent to clients
    upiId: 'ludolona@upi',
    qrImage: '',
    telegramUrl: 'https://t.me/ludolona_help'
  },
  specialWinners: [], // Array of userIds (server-side & admin only)
  users: [],
  deposits: [],
  withdrawals: [],
  matches: [],
  passwordRequests: [],
  referralLogs: []
};

// ---------- PASSWORD HASHING (SCRYPT) ----------
function hashPassword(password) {
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(String(password), salt, 64).toString('hex');
  return `${salt}:${hash}`;
}

function verifyPassword(password, stored) {
  if (!stored || typeof stored !== 'string') return false;
  if (!stored.includes(':')) {
    // Legacy plain-text fallback
    return password === stored;
  }
  const [salt, keyHex] = stored.split(':');
  const derived = crypto.scryptSync(String(password), salt, 64);
  const keyBuf = Buffer.from(keyHex, 'hex');
  if (derived.length !== keyBuf.length) return false;
  return crypto.timingSafeEqual(derived, keyBuf);
}

// ---------- SAFE FILE DB + WRITE LOCK ----------
let dbWriteQueue = Promise.resolve();

function readDB() {
  if (!fs.existsSync(DB_FILE)) {
    fs.writeFileSync(DB_FILE, JSON.stringify(defaultData, null, 2));
  }
  const parsed = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
  const base = JSON.parse(JSON.stringify(defaultData));
  return {
    ...base,
    ...parsed,
    specialWinners: Array.isArray(parsed.specialWinners) ? parsed.specialWinners : [],
    referralLogs: Array.isArray(parsed.referralLogs) ? parsed.referralLogs : [],
    settings: { ...base.settings, ...(parsed.settings || {}) }
  };
}

function writeDB(data) {
  // Atomic temp-file write + serialized queue to prevent corruption under concurrency
  const serialized = JSON.stringify(data, null, 2);
  dbWriteQueue = dbWriteQueue
    .then(() => {
      const tmpFile = `${DB_FILE}.tmp`;
      fs.writeFileSync(tmpFile, serialized);
      fs.renameSync(tmpFile, DB_FILE);
    })
    .catch((err) => {
      console.error('DB write error:', err);
    });
  return dbWriteQueue;
}

const safeUser = ({ password, ...rest }) => rest;

function newId(prefix) {
  return prefix + Date.now().toString(36).toUpperCase() + crypto.randomBytes(3).toString('hex').toUpperCase();
}

function genReferralCode(db) {
  for (let i = 0; i < 50; i++) {
    const code = 'LL' + Math.floor(1000 + Math.random() * 9000);
    if (!db.users.some(u => u.referralCode === code)) return code;
  }
  return 'LL' + crypto.randomBytes(3).toString('hex').toUpperCase();
}

// Next player to move. In 25_turn mode a player who finished all turns is skipped.
function pickNextTurn(match, userId, oppId) {
  if (!oppId) return userId;
  if (match.mode === '25_turn' && (match.scores?.[oppId]?.turnsPlayed || 0) >= MAX_TURNS_25) return userId;
  return oppId;
}

function publicSettings(settings) {
  // Never expose specialScoreBoostMultiplier or internal flags to users
  const { specialScoreBoostMultiplier, ...rest } = settings || {};
  return rest;
}

function saveBase64Image(input, prefix) {
  if (!input || typeof input !== 'string') return '';
  if (!input.startsWith('data:image/')) return input.trim();
  const match = input.match(/^data:image\/(png|jpeg|jpg|webp|gif);base64,(.+)$/);
  if (!match) return '';
  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const fileName = `${prefix}-${Date.now()}-${crypto.randomBytes(4).toString('hex')}.${ext}`;
  fs.writeFileSync(path.join(UPLOADS_DIR, fileName), Buffer.from(match[2], 'base64'));
  return `/uploads/${fileName}`;
}

function calculateScore(stepsMoved = 0, gotisHome = 0) {
  const steps = Math.max(0, Number(stepsMoved) || 0);
  const homes = Math.max(0, Math.min(4, Number(gotisHome) || 0));
  return steps * 1 + homes * HOME_BONUS_PER_GOTI;
}

function recalcBalance(user) {
  user.depositBalance = Number(user.depositBalance || 0);
  user.winningBalance = Number(user.winningBalance || 0);
  user.lockedBalance = Number(user.lockedBalance || 0);
  user.referralEarnings = Number(user.referralEarnings || 0);
  user.balance = user.depositBalance + user.winningBalance + user.referralEarnings;
}

function withNow(match) {
  return { ...match, serverNow: Date.now() };
}

function sanitizeMatchForPublicList(m) {
  // Hide private room codes from public list
  if (m.isPrivate) return null;
  return withNow(m);
}

function emitMatchUpdate(match) {
  io.to(`match:${match.id}`).emit('match:update', withNow(match));
  if (!match.isPrivate) {
    io.emit('matches:mode', { mode: match.mode, match: withNow(match) });
  }
}

function getModeCfg(mode) {
  return MODE_META[mode] || MODE_META['5_minute'];
}

function isSpecialPlayer(db, userId) {
  return Array.isArray(db.specialWinners) && db.specialWinners.includes(userId);
}

function resetTurnTimer(match, userId) {
  const cfg = getModeCfg(match.mode);
  match.turnDeadlines = match.turnDeadlines || {};
  match.turnDeadlines[userId] = Date.now() + cfg.skipMs;
}

function initTimers(match) {
  const cfg = getModeCfg(match.mode);
  match.skips = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.consecutiveSixes = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.turnDeadlines = {};
  const startAt = Date.now() + 3000;
  match.turnDeadlines[match.creatorId] = startAt + cfg.skipMs;
  match.turnDeadlines[match.joinerId] = startAt + cfg.skipMs;
}

function creditReferralWinCommission(db, winner, prize, matchId) {
  if (!winner || !winner.referredBy || winner.referredBy === winner.referralCode) return;
  const referrer = db.users.find(u => u.referralCode === winner.referredBy);
  if (!referrer || referrer.id === winner.id) return;
  const pct = Number(db.settings.referralPercent || 2);
  const commission = Math.floor((prize * pct) / 100);
  if (commission <= 0) return;
  referrer.referralEarnings = (referrer.referralEarnings || 0) + commission;
  recalcBalance(referrer);
  db.referralLogs.unshift({
    id: 'R' + Date.now() + Math.floor(Math.random() * 100),
    type: 'match_win',
    referrerId: referrer.id,
    referrerName: referrer.name,
    fromUserId: winner.id,
    fromUserName: winner.name,
    matchId,
    amount: commission,
    createdAt: new Date().toISOString()
  });
}

function applySkip(db, match, userId) {
  const cfg = getModeCfg(match.mode);
  match.skips = match.skips || {};
  match.scores = match.scores || {};
  match.consecutiveSixes = match.consecutiveSixes || {};
  match.skips[userId] = (match.skips[userId] || 0) + 1;
  match.consecutiveSixes[userId] = 0;

  if (match.mode === 'classic_4goti' && match.joinerId) {
    const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
    return forfeitMatch(db, match, userId, 'classic_skip', oppId);
  }

  const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  if (match.mode === '25_turn') {
    prev.turnsPlayed = Math.min(MAX_TURNS_25, (prev.turnsPlayed || 0) + 1);
  }
  match.scores[userId] = prev;

  const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
  match.currentTurnUserId = pickNextTurn(match, userId, oppId);
  resetTurnTimer(match, match.currentTurnUserId || userId);

  if (match.skips[userId] >= cfg.maxSkips && match.joinerId) {
    return forfeitMatch(db, match, userId, 'skips', oppId);
  }
  return null;
}

function settleIfTurnsDone(db, match) {
  if (match.status !== 'active' || match.mode !== '25_turn') return null;
  const c = match.scores?.[match.creatorId]?.turnsPlayed || 0;
  const j = match.scores?.[match.joinerId]?.turnsPlayed || 0;
  if (c >= MAX_TURNS_25 && j >= MAX_TURNS_25) {
    return settleMatchAutomatic(db, match);
  }
  return null;
}

function forfeitMatch(db, match, leaverId, reason, forcedWinnerId = null) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const winnerId = forcedWinnerId || (leaverId === match.creatorId ? match.joinerId : match.creatorId);
    const winner = db.users.find(u => u.id === winnerId);
    if (!winner) return null;
    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    recalcBalance(winner);
    creditReferralWinCommission(db, winner, prize, match.id);

    match.status = 'completed';
    match.winnerId = winnerId;
    match.loserId = winnerId === match.creatorId ? match.joinerId : match.creatorId;
    match.winnerPrize = prize;
    match.leftBy = leaverId;
    match.leaveReason = reason;
    match.settledAt = new Date().toISOString();
    return { outcome: 'forfeit', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function processTurnTimeouts(db, match) {
  if (match.status !== 'active' || !match.turnDeadlines) return false;
  const now = Date.now();
  const activeUid = match.currentTurnUserId || match.creatorId;
  const sc = match.scores?.[activeUid] || { turnsPlayed: 0 };
  if (match.mode === '25_turn' && sc.turnsPlayed >= MAX_TURNS_25) return false;
  const deadline = match.turnDeadlines[activeUid];
  if (!deadline || now < deadline) return false;
  const res = applySkip(db, match, activeUid);
  if (!res && match.status === 'active') settleIfTurnsDone(db, match);
  return true;
}

function settleMatchAutomatic(db, match) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const creator = db.users.find(u => u.id === match.creatorId);
    const joiner = db.users.find(u => u.id === match.joinerId);
    if (!creator || !joiner) return null;

    const cfg = getModeCfg(match.mode);
    const scores = match.scores || {};
    const cScore = scores[match.creatorId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const jScore = scores[match.joinerId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };

    let winnerId = null;
    if (match.mode === 'classic_4goti') {
      if (cScore.gotisHome >= 4 && jScore.gotisHome < 4) winnerId = match.creatorId;
      else if (jScore.gotisHome >= 4 && cScore.gotisHome < 4) winnerId = match.joinerId;
      else if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    } else {
      if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    }

    // Draw refunds entry fee in 5_minute & 25_turn (even for special players)
    if (!winnerId && cfg.drawRefunds) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      joiner.depositBalance = (joiner.depositBalance || 0) + match.entryFee;
      recalcBalance(creator);
      recalcBalance(joiner);
      match.status = 'refunded_draw';
      match.winnerId = null;
      match.loserId = null;
      match.settledAt = new Date().toISOString();
      return { outcome: 'draw', refunded: match.entryFee };
    }

    if (!winnerId) winnerId = cScore.totalScore >= jScore.totalScore ? creator.id : joiner.id;

    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    const winner = winnerId === creator.id ? creator : joiner;
    const loser = winnerId === creator.id ? joiner : creator;
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    recalcBalance(winner);
    creditReferralWinCommission(db, winner, prize, match.id);

    match.status = 'completed';
    match.winnerId = winner.id;
    match.loserId = loser.id;
    match.winnerPrize = prize;
    match.settledAt = new Date().toISOString();
    return { outcome: 'win', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function expireOpenMatches(db) {
  const expired = [];
  const now = Date.now();
  for (const match of db.matches) {
    if (match.status === 'open' && match.createdAt) {
      if (now - new Date(match.createdAt).getTime() >= MATCHMAKING_TIMEOUT_MS) {
        const creator = db.users.find(u => u.id === match.creatorId);
        if (creator) {
          creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
          recalcBalance(creator);
        }
        match.status = 'expired_refunded';
        match.settledAt = new Date().toISOString();
        expired.push(match);
      }
    }
  }
  return expired;
}

function requireAdmin(req, res, next) {
  const token = req.headers['x-admin-token'];
  if (!token || !adminSessions.has(token)) {
    return res.status(401).json({ error: 'Admin login required' });
  }
  const expiresAt = adminSessions.get(token);
  if (Date.now() > expiresAt) {
    adminSessions.delete(token);
    return res.status(401).json({ error: 'Admin session expired' });
  }
  next();
}

function deductForEntry(user, fee) {
  recalcBalance(user);
  const dep = user.depositBalance;
  const win = user.winningBalance;
  if (dep + win < fee) return false;
  let rem = fee;
  const fromDep = Math.min(dep, rem);
  user.depositBalance = dep - fromDep;
  rem -= fromDep;
  if (rem > 0) user.winningBalance = win - rem;
  recalcBalance(user);
  return true;
}

// ---------- SOCKET.IO ----------
io.on('connection', (socket) => {
  socket.on('match:join_room', (matchId) => {
    if (!matchId) return;
    socket.join(`match:${matchId}`);
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (match) socket.emit('match:update', withNow(match));
  });

  socket.on('match:skip', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    const cfg = getModeCfg(match.mode);
    if ((match.skips?.[userId] || 0) >= cfg.maxSkips) return cb && cb({ error: 'Skip limit khatam ho gayi' });

    const forfeitRes = applySkip(db, match, userId);
    const settlement = forfeitRes || settleIfTurnsDone(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });

  // Server-authoritative dice roll with stealth Special Player boost, 3-six cancel, and 25_turn bonus rule
  socket.on('match:roll', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    if ((match.currentTurnUserId || match.creatorId) !== userId) {
      return cb && cb({ error: 'Abhi aapka turn nahi hai' });
    }

    if (match.mode === '5_minute' && match.startedAt && Date.now() - new Date(match.startedAt).getTime() >= FIVE_MIN_MS) {
      const settlement = settleMatchAutomatic(db, match);
      writeDB(db);
      emitMatchUpdate(match);
      return cb && cb({ error: 'Match ka time khatam ho gaya', match: withNow(match), settlement });
    }
    if (match.mode === '25_turn' && (match.scores?.[userId]?.turnsPlayed || 0) >= MAX_TURNS_25) {
      return cb && cb({ error: 'Aapke 25 turn poore ho chuke hain' });
    }

    match.scores = match.scores || {};
    match.consecutiveSixes = match.consecutiveSixes || {};
    const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const diceValue = Math.floor(Math.random() * 6) + 1;
    const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;

    let turnCancelled = false;
    let bonusTurn = false;
    let addedSteps = diceValue;

    // Stealth boost: ONLY applied server-side for the exact user marked special (all modes)
    if (isSpecialPlayer(db, userId)) {
      const mult = Math.max(1, Number(db.settings.specialScoreBoostMultiplier || 2));
      addedSteps = Math.round(diceValue * mult);
    }

    if (diceValue === 6) {
      match.consecutiveSixes[userId] = (match.consecutiveSixes[userId] || 0) + 1;
      if (match.consecutiveSixes[userId] >= 3) {
        turnCancelled = true;
        match.consecutiveSixes[userId] = 0;
        addedSteps = 0;
      } else {
        bonusTurn = true;
      }
    } else {
      match.consecutiveSixes[userId] = 0;
    }

    let nextTurns = prev.turnsPlayed || 0;
    if (match.mode === '25_turn' && (!bonusTurn || turnCancelled)) {
      nextTurns = Math.min(MAX_TURNS_25, nextTurns + 1);
    }

    const nextSteps = Math.max(0, (prev.stepsMoved || 0) + addedSteps);
    match.scores[userId] = {
      stepsMoved: nextSteps,
      gotisHome: prev.gotisHome || 0,
      turnsPlayed: nextTurns,
      totalScore: calculateScore(nextSteps, prev.gotisHome || 0)
    };
    match.lastRoll = { userId, diceValue, turnCancelled, bonusTurn, at: Date.now() };

    if (!bonusTurn || turnCancelled) {
      match.currentTurnUserId = pickNextTurn(match, userId, oppId);
    }
    resetTurnTimer(match, match.currentTurnUserId || userId);

    const cTurns = match.scores[match.creatorId]?.turnsPlayed || 0;
    const jTurns = match.scores[match.joinerId]?.turnsPlayed || 0;
    const elapsed = match.startedAt ? Date.now() - new Date(match.startedAt).getTime() : 0;

    let settlement = null;
    if (
      (match.mode === '25_turn' && cTurns >= MAX_TURNS_25 && jTurns >= MAX_TURNS_25) ||
      (match.mode === '5_minute' && elapsed >= FIVE_MIN_MS)
    ) {
      settlement = settleMatchAutomatic(db, match);
    }

    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, diceValue, turnCancelled, bonusTurn, match: withNow(match), settlement });
  });

  // Capture (goti cut): attacker gets extra move, victim loses steps taken (min 0)
  socket.on('match:capture', (payload = {}, cb) => {
    const { matchId, userId, stepsLost } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Invalid player' });

    const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
    const loss = Math.max(0, Number(stepsLost) || 0);
    if (oppId && loss > 0) {
      const oppPrev = match.scores?.[oppId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
      const nextOppSteps = Math.max(0, (oppPrev.stepsMoved || 0) - loss);
      match.scores[oppId] = {
        ...oppPrev,
        stepsMoved: nextOppSteps,
        totalScore: calculateScore(nextOppSteps, oppPrev.gotisHome || 0)
      };
    }
    // Attacker gets extra move
    match.currentTurnUserId = userId;
    resetTurnTimer(match, userId);

    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match) });
  });

  socket.on('match:score', (payload = {}, cb) => {
    const { matchId, userId, stepsMoved, gotisHome, turnsPlayed, finishClassic } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });

    match.scores = match.scores || {};
    const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const nextSteps = stepsMoved !== undefined ? Math.max(0, Number(stepsMoved) || 0) : prev.stepsMoved;
    const nextHomes = gotisHome !== undefined ? Math.max(0, Math.min(4, Number(gotisHome) || 0)) : prev.gotisHome;
    const nextTurns = turnsPlayed !== undefined ? Math.max(0, Number(turnsPlayed) || 0) : prev.turnsPlayed;

    match.scores[userId] = {
      stepsMoved: nextSteps,
      gotisHome: nextHomes,
      turnsPlayed: nextTurns,
      totalScore: calculateScore(nextSteps, nextHomes)
    };

    const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
    match.currentTurnUserId = pickNextTurn(match, userId, oppId);
    resetTurnTimer(match, match.currentTurnUserId || userId);

    const cTurns = match.scores[match.creatorId]?.turnsPlayed || 0;
    const jTurns = match.scores[match.joinerId]?.turnsPlayed || 0;
    const elapsed = match.startedAt ? Date.now() - new Date(match.startedAt).getTime() : 0;

    let settlement = null;
    const shouldSettle =
      (match.mode === '25_turn' && cTurns >= MAX_TURNS_25 && jTurns >= MAX_TURNS_25) ||
      (match.mode === '5_minute' && elapsed >= FIVE_MIN_MS) ||
      (match.mode === 'classic_4goti' && (finishClassic || nextHomes >= 4));

    if (shouldSettle) settlement = settleMatchAutomatic(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });
});

// ---------- USER APIs ----------
app.get('/api/settings', (req, res) => res.json(publicSettings(readDB().settings)));

app.post('/api/register', (req, res) => {
  const { name, phone, password, referralCode } = req.body || {};
  if (!name || !phone || !password) return res.status(400).json({ error: 'Name, mobile aur password zaroori hai' });
  const db = readDB();
  const cleanPhone = String(phone).trim();
  if (db.users.some(u => u.phone === cleanPhone)) return res.status(400).json({ error: 'Ye mobile number pehle se registered hai' });
  const refCode = (referralCode || '').trim().toUpperCase();
  const validRef = refCode && db.users.some(u => u.referralCode === refCode) ? refCode : null;

  const user = {
    id: newId('U'),
    name: String(name).trim(),
    phone: cleanPhone,
    password: hashPassword(password),
    avatar: '',
    depositBalance: 0,
    winningBalance: 0,
    lockedBalance: 0,
    referralEarnings: 0,
    balance: 0,
    referralCode: genReferralCode(db),
    referredBy: validRef,
    blocked: false
  };
  db.users.push(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/login', (req, res) => {
  const { phone, password } = req.body || {};
  const db = readDB();
  const user = db.users.find(u => u.phone === String(phone || '').trim());
  if (!user || !verifyPassword(password || '', user.password)) {
    return res.status(401).json({ error: 'Galat mobile number ya password' });
  }
  if (user.blocked) return res.status(403).json({ error: 'Account admin ne block kiya hai' });
  if (!String(user.password).includes(':')) { user.password = hashPassword(password); writeDB(db); } // upgrade legacy plain-text password
  recalcBalance(user);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/forgot-password', (req, res) => {
  const { phone, note } = req.body || {};
  const cleanPhone = String(phone || '').trim();
  if (!cleanPhone) return res.status(400).json({ error: 'Mobile number dalein' });
  const db = readDB();
  const reqItem = { id: newId('P'), phone: cleanPhone, note: String(note || '').trim(), status: 'pending', createdAt: new Date().toISOString() };
  db.passwordRequests.unshift(reqItem);
  writeDB(db);
  res.json({ success: true, request: reqItem, telegramUrl: db.settings.telegramUrl });
});

app.get('/api/user/:id', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  recalcBalance(user);
  const referralsCount = db.users.filter(u => u.referredBy === user.referralCode).length;
  const activeMatch = db.matches.find(
    m => (m.status === 'open' || m.status === 'active') && (m.creatorId === user.id || m.joinerId === user.id)
  );
  res.json({ ...safeUser(user), referralsCount, activeMatchId: activeMatch ? activeMatch.id : null });
});

app.post('/api/user/:id/profile', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (typeof req.body.name === 'string' && req.body.name.trim()) user.name = req.body.name.trim();
  if (typeof req.body.avatar === 'string' && req.body.avatar) user.avatar = saveBase64Image(req.body.avatar, `avatar-${user.id}`);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.get('/api/user/:id/history', (req, res) => {
  const db = readDB();
  const uid = req.params.id;
  res.json({
    deposits: db.deposits.filter(d => d.userId === uid),
    withdrawals: db.withdrawals.filter(w => w.userId === uid),
    games: db.matches.filter(m => m.creatorId === uid || m.joinerId === uid),
    referrals: (db.referralLogs || []).filter(r => r.referrerId === uid)
  });
});

app.post('/api/wallet/convert', (req, res) => {
  const { userId, amount } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const amt = Number(amount);
  if (!Number.isFinite(amt) || amt <= 0) return res.status(400).json({ error: 'Sahi amount dalein' });
  if ((user.winningBalance || 0) < amt) return res.status(400).json({ error: 'Winning cash kam hai' });
  user.winningBalance -= amt;
  user.depositBalance = (user.depositBalance || 0) + amt;
  recalcBalance(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/wallet/redeem-referral', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const refAmt = Number(user.referralEarnings || 0);
  if (refAmt <= 0) return res.status(400).json({ error: 'Redeem karne ke liye referral balance nahi hai' });
  user.referralEarnings = 0;
  user.depositBalance = (user.depositBalance || 0) + refAmt;
  recalcBalance(user);
  writeDB(db);
  res.json({ success: true, redeemed: refAmt, user: safeUser(user) });
});

app.post('/api/deposits', (req, res) => {
  const { userId, amount, utr, orderId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUtr = String(utr || '').trim().toUpperCase();
  if (!Number.isFinite(numAmount) || numAmount < 20 || numAmount > 100000) {
    return res.status(400).json({ error: 'Deposit ₹20 se ₹1,00,000 ke beech hona chahiye' });
  }
  if (!cleanUtr || cleanUtr.length < 6) return res.status(400).json({ error: 'Sahi UTR dalein' });
  if (db.deposits.some(d => d.utr === cleanUtr)) return res.status(400).json({ error: 'Ye UTR pehle hi use ho chuka hai' });
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });

  const dep = {
    id: newId('D'),
    orderId: orderId || ('TXN' + crypto.randomBytes(4).toString('hex').toUpperCase()),
    userId, name: user.name, phone: user.phone, amount: numAmount, utr: cleanUtr,
    status: 'pending', rejectReason: '', createdAt: new Date().toISOString()
  };
  db.deposits.unshift(dep);
  writeDB(db);
  res.json({ success: true, deposit: dep });
});

app.post('/api/withdrawals', (req, res) => {
  const { userId, amount, upiId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUpi = String(upiId || '').trim();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (!Number.isFinite(numAmount) || numAmount < db.settings.minWithdraw || numAmount > db.settings.maxWithdraw) {
    return res.status(400).json({ error: `Withdrawal ₹${db.settings.minWithdraw} se ₹${db.settings.maxWithdraw} ke beech hona chahiye` });
  }
  if (!cleanUpi || !cleanUpi.includes('@')) return res.status(400).json({ error: 'Sahi UPI ID dalein' });
  if ((user.winningBalance || 0) < numAmount) return res.status(400).json({ error: 'Winning Cash mein paryapt balance nahi hai' });

  user.winningBalance -= numAmount;
  user.lockedBalance = (user.lockedBalance || 0) + numAmount;
  recalcBalance(user);
  const wd = {
    id: newId('W'), userId, name: user.name, phone: user.phone,
    amount: numAmount, upiId: cleanUpi, status: 'pending', rejectReason: '', createdAt: new Date().toISOString()
  };
  db.withdrawals.unshift(wd);
  writeDB(db);
  res.json({ success: true, withdrawal: wd, balance: user.balance, lockedBalance: user.lockedBalance });
});

app.get('/api/matches', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const mode = req.query.mode;
  const list = db.matches
    .filter(m => (!mode || m.mode === mode) && !m.isPrivate && m.status === 'open')
    .map(sanitizeMatchForPublicList)
    .filter(Boolean);
  res.json(list);
});

app.get('/api/matches/:id', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  res.json({ match: withNow(match) });
});

app.post('/api/matches', (req, res) => {
  const { userId, mode, entryFee, roomCode } = req.body;
  if (!VALID_MODES.includes(mode)) return res.status(400).json({ error: 'Invalid game mode' });
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const fee = Number(entryFee);
  if (!ENTRY_TIERS.includes(fee)) return res.status(400).json({ error: 'Invalid entry tier' });
  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked) return res.status(403).json({ error: 'Account inactive' });
  const cleanCode = String(roomCode || '').trim().toUpperCase();
  const isPrivate = cleanCode.length > 0;
  if (isPrivate && db.matches.some(m => m.status === 'open' && m.roomCode === cleanCode)) {
    return res.status(400).json({ error: 'Ye room code pehle se active hai' });
  }
  if (!deductForEntry(user, fee)) return res.status(400).json({ error: 'Balance kam hai' });

  const pool = fee * 2;
  const winnerPrize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const cfg = getModeCfg(mode);
  const match = {
    id: newId('M'), mode, openGotis: cfg.openGotis, entryFee: fee, pool, winnerPrize,
    roomCode: cleanCode, isPrivate,
    creatorId: userId, creatorName: user.name, creatorAvatar: user.avatar || '',
    joinerId: null, joinerName: null, joinerAvatar: '',
    currentTurnUserId: userId,
    status: 'open', winnerId: null, loserId: null, startedAt: null,
    scores: { [userId]: { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 } },
    consecutiveSixes: { [userId]: 0 },
    createdAt: new Date().toISOString()
  };
  db.matches.unshift(match);
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

// Private room join strictly by exact roomCode
app.post('/api/matches/join-by-code', (req, res) => {
  const { userId, roomCode } = req.body;
  const cleanCode = String(roomCode || '').trim().toUpperCase();
  if (!cleanCode) return res.status(400).json({ error: 'Room code dalein' });

  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const match = db.matches.find(m => m.status === 'open' && m.isPrivate && m.roomCode === cleanCode);
  if (!match) return res.status(404).json({ error: 'Is room code ka koi open match nahi mila' });
  if (match.creatorId === userId) return res.status(400).json({ error: 'Aap apna hi room join nahi kar sakte' });

  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked || !deductForEntry(user, match.entryFee)) {
    return res.status(400).json({ error: 'Balance kam hai' });
  }

  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.currentTurnUserId = match.creatorId;
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/join', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const match = db.matches.find(m => m.id === req.params.id);
  const user = db.users.find(u => u.id === userId);
  if (!match || match.status !== 'open' || match.creatorId === userId) return res.status(400).json({ error: 'Match join nahi ho sakta' });
  if (match.isPrivate) return res.status(403).json({ error: 'Ye private room hai — sirf exact room code se join hoga' });
  if (!user || user.blocked || !deductForEntry(user, match.entryFee)) return res.status(400).json({ error: 'Balance kam hai' });

  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.currentTurnUserId = match.creatorId;
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/leave', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  if (![match.creatorId, match.joinerId].includes(userId)) return res.status(403).json({ error: 'Aap is match ke player nahi hain' });

  if (match.status === 'open') {
    const creator = db.users.find(u => u.id === match.creatorId);
    if (creator) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      recalcBalance(creator);
    }
    match.status = 'cancelled_refunded';
    match.settledAt = new Date().toISOString();
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), balance: creator ? creator.balance : 0 });
  }

  if (match.status === 'active') {
    const result = forfeitMatch(db, match, userId, 'manual');
    if (!result) return res.status(400).json({ error: 'Match leave nahi ho paya' });
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), result });
  }

  res.status(400).json({ error: 'Match pehle hi khatam ho chuka hai' });
});

// ---------- ADMIN APIs ----------
app.post('/api/admin/login', (req, res) => {
  if (req.body.username === ADMIN_USER && req.body.password === ADMIN_PASS) {
    const token = crypto.randomBytes(24).toString('hex');
    adminSessions.set(token, Date.now() + ADMIN_TOKEN_TTL_MS);
    return res.json({ success: true, token });
  }
  res.status(401).json({ error: 'Galat admin credentials' });
});

app.get('/api/admin/data', requireAdmin, (req, res) => {
  const db = readDB();
  res.json({ ...db, users: db.users.map(safeUser) });
});

app.post('/api/admin/special-winners', requireAdmin, (req, res) => {
  const db = readDB();
  const userId = String(req.body.userId || '').trim();
  const enabled = Boolean(req.body.enabled);
  const set = new Set(db.specialWinners || []);
  if (enabled && userId) set.add(userId);
  else set.delete(userId);
  db.specialWinners = Array.from(set);
  writeDB(db);
  res.json({ success: true, specialWinners: db.specialWinners });
});

app.post('/api/admin/users/:id/wallet', requireAdmin, (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const delta = Number(req.body.delta || 0);
  if (!Number.isFinite(delta)) return res.status(400).json({ error: 'Invalid amount' });
  user.depositBalance = Math.max(0, (user.depositBalance || 0) + delta);
  recalcBalance(user);
  if (typeof req.body.blocked === 'boolean') user.blocked = req.body.blocked;
  writeDB(db);
  res.json({ success: true, balance: user.balance });
});

app.post('/api/admin/password-requests/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const item = db.passwordRequests.find(p => p.id === req.params.id);
  if (!item) return res.status(404).json({ error: 'Request nahi mili' });
  const user = db.users.find(u => u.phone === item.phone);
  if (user && req.body.newPassword) user.password = hashPassword(String(req.body.newPassword).trim());
  item.status = 'resolved';
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/deposits/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const dep = db.deposits.find(d => d.id === req.params.id);
  if (!dep || dep.status !== 'pending') return res.status(400).json({ error: 'Invalid deposit' });
  dep.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (dep.status === 'rejected') dep.rejectReason = String(req.body.reason || 'UTR mismatch').trim();
  if (dep.status === 'approved') {
    const user = db.users.find(u => u.id === dep.userId);
    if (user) {
      user.depositBalance = (user.depositBalance || 0) + dep.amount;
      recalcBalance(user);
      if (user.referredBy && user.referredBy !== user.referralCode) {
        const ref = db.users.find(u => u.referralCode === user.referredBy);
        if (ref && ref.id !== user.id) {
          const bonus = Math.floor((dep.amount * db.settings.referralPercent) / 100);
          ref.referralEarnings = (ref.referralEarnings || 0) + bonus;
          recalcBalance(ref);
          db.referralLogs.unshift({
            id: 'R' + Date.now(),
            type: 'deposit_bonus',
            referrerId: ref.id,
            referrerName: ref.name,
            fromUserId: user.id,
            fromUserName: user.name,
            amount: bonus,
            createdAt: new Date().toISOString()
          });
        }
      }
    }
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/withdrawals/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const wd = db.withdrawals.find(w => w.id === req.params.id);
  if (!wd || wd.status !== 'pending') return res.status(400).json({ error: 'Invalid withdrawal' });
  const user = db.users.find(u => u.id === wd.userId);
  wd.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (user) {
    user.lockedBalance = Math.max(0, (user.lockedBalance || 0) - wd.amount);
    if (wd.status === 'rejected') {
      wd.rejectReason = String(req.body.reason || 'Invalid UPI').trim();
      user.winningBalance = (user.winningBalance || 0) + wd.amount;
    }
    recalcBalance(user);
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/matches/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match || match.status !== 'active') return res.status(400).json({ error: 'Match active nahi hai' });
  const pool = match.entryFee * 2;
  const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const winner = db.users.find(u => u.id === req.body.winnerId);
  if (!winner) return res.status(404).json({ error: 'Winner nahi mila' });
  if (![match.creatorId, match.joinerId].includes(winner.id)) return res.status(400).json({ error: 'Winner is match ka player nahi hai' });
  winner.winningBalance = (winner.winningBalance || 0) + prize;
  recalcBalance(winner);
  creditReferralWinCommission(db, winner, prize, match.id);
  match.winnerId = winner.id;
  match.loserId = match.creatorId === winner.id ? match.joinerId : match.creatorId;
  match.winnerPrize = prize;
  match.status = 'completed';
  match.settledAt = new Date().toISOString();
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, prize });
});

app.post('/api/admin/settings', requireAdmin, (req, res) => {
  const db = readDB();
  const rawWin = Number(req.body.winnerPercent ?? db.settings.winnerPercent);
  const winPct = Number.isFinite(rawWin) ? Math.min(100, Math.max(50, rawWin)) : db.settings.winnerPercent;
  const upiId = typeof req.body.upiId === 'string' ? req.body.upiId.trim() : db.settings.upiId;
  const telegramUrl = typeof req.body.telegramUrl === 'string' ? req.body.telegramUrl.trim() : db.settings.telegramUrl;
  const boostMult = Math.max(1, Number(req.body.specialScoreBoostMultiplier ?? db.settings.specialScoreBoostMultiplier ?? 2));
  let savedQr = db.settings.qrImage;
  if (typeof req.body.qrImage === 'string' && req.body.qrImage.trim()) {
    savedQr = saveBase64Image(req.body.qrImage, 'admin-qr');
  }
  db.settings = {
    ...db.settings, upiId, telegramUrl, qrImage: savedQr,
    minDeposit: 20, maxDeposit: 100000, minWithdraw: 100, maxWithdraw: 5000,
    winnerPercent: winPct, commissionPercent: 100 - winPct, referralPercent: 2,
    specialScoreBoostMultiplier: boostMult
  };
  writeDB(db);
  res.json({ success: true, settings: db.settings });
});

setInterval(() => {
  try {
  const db = readDB();
  let changed = false;
  const expired = expireOpenMatches(db);
  if (expired.length) { changed = true; expired.forEach(emitMatchUpdate); }
  for (const match of db.matches) {
    if (match.status !== 'active' || !match.startedAt) continue;
    const elapsed = Date.now() - new Date(match.startedAt).getTime();
    const limit = match.mode === '5_minute' ? FIVE_MIN_MS : STALE_MATCH_MS;
    if (elapsed >= limit) {
      if (settleMatchAutomatic(db, match)) { changed = true; emitMatchUpdate(match); }
      continue;
    }
    if (processTurnTimeouts(db, match)) { changed = true; emitMatchUpdate(match); }
  }
  if (changed) writeDB(db);
  } catch (err) {
    console.error('Background job error:', err);
  }
}, 1000);

// ---------- USER APP (LudoLona) ----------
app.get('/', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>LudoLona</title>
<style>
:root{--bg:#f4f6fb;--card:#ffffff;--ink:#0f172a;--muted:#64748b;--line:#e2e8f0;--green:#16a34a;--navy:#0f172a;--gold:#facc15}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--ink);padding-bottom:84px}
.wrap{max-width:600px;margin:auto;padding:12px}
.topbar{position:sticky;top:0;z-index:30;display:flex;justify-content:space-between;align-items:center;background:#fff;border-bottom:1px solid var(--line);padding:10px 14px}
.brand{display:flex;align-items:center;gap:8px;font-weight:900}
.logo-badge{width:34px;height:34px;border-radius:10px;background:linear-gradient(135deg,#f59e0b,#ef4444);display:grid;place-items:center;color:#fff;font-size:16px}
.cash-pill{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:7px 12px;font-weight:800;cursor:pointer;display:flex;align-items:center;gap:6px}
.cash-pill .plus{background:var(--gold);color:#0f172a;border-radius:50%;width:18px;height:18px;display:inline-grid;place-items:center;font-weight:900}
.login-btn{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:8px 16px;font-weight:800;cursor:pointer}
.card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:16px;margin-bottom:12px}
.mode-card{display:flex;justify-content:space-between;align-items:center;border-radius:18px;padding:18px;margin-bottom:12px;color:#fff;cursor:pointer}
.mode-5min{background:linear-gradient(125deg,#1d4ed8,#0ea5e9)}
.mode-25turn{background:linear-gradient(125deg,#0f766e,#16a34a)}
.mode-classic{background:linear-gradient(125deg,#15803d,#22c55e)}
.tag-pill{display:inline-block;background:rgba(255,255,255,.22);padding:4px 9px;border-radius:999px;font-size:11px;font-weight:800;margin-right:6px}
.turn-tag{font-size:10px;padding:2px 7px;border-radius:999px;background:rgba(15,23,42,.35);color:#fff;font-weight:900;margin-left:6px}
.match-row{background:#fff;border:1px solid var(--line);border-radius:16px;padding:14px;margin-bottom:10px}
.match-top{display:flex;justify-content:space-between;font-size:12px;color:var(--muted);font-weight:700;margin-bottom:10px}
.match-grid{display:grid;grid-template-columns:1fr auto 1fr;gap:8px;align-items:center}
.pool-box{background:#f1f5f9;border-radius:12px;padding:10px;text-align:center;font-weight:900}
.ready-pill{background:#fef3c7;color:#b45309;padding:6px 12px;border-radius:999px;font-size:12px;font-weight:800}
.entry-btn{background:var(--green);color:#fff;border:none;border-radius:12px;padding:11px 16px;font-weight:900;cursor:pointer}
.wallet-card{background:#fff;border:1px solid var(--line);border-radius:18px;padding:18px;margin-bottom:12px}
.bal-big{font-size:32px;font-weight:900;margin:6px 0}
.chip-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin:12px 0}
.chip{background:#f1f5f9;color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:10px;font-weight:800;cursor:pointer}
.chip.active{background:#dcfce7;border-color:var(--green);color:#14532d}
input,select,button.full{width:100%;padding:12px;margin:6px 0;border-radius:12px;font-size:14px}
input,select{background:#f8fafc;color:var(--ink);border:1px solid var(--line)}
.btn{background:var(--green);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-navy{background:var(--navy);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-blue{background:#4f46e5;color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-red{background:#ef4444;color:#fff;border:none;font-weight:800;cursor:pointer}
.hud-bar{display:flex;justify-content:space-between;align-items:center;background:#fff;border:1px solid var(--line);border-radius:16px;padding:12px 14px;margin-bottom:10px}
.hearts{display:flex;gap:6px;font-size:20px}
.heart.lost{filter:grayscale(1) brightness(.25);opacity:.55}
.ludo-board{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;background:#0f172a;padding:8px;border-radius:18px;margin:10px 0}
.quad{border-radius:12px;padding:10px;min-height:112px;display:flex;flex-direction:column;justify-content:space-between;color:#fff;font-weight:800}
.q-red{background:#ef4444}.q-green{background:#16a34a}.q-yellow{background:#eab308;color:#0f172a}.q-blue{background:#2563eb}
.q-center{background:#f8fafc;color:#0f172a;display:grid;place-items:center;border-radius:12px;font-size:22px}
.tokens{display:flex;gap:6px;flex-wrap:wrap}
.tok{width:22px;height:22px;border-radius:50%;background:#fff;color:#0f172a;display:grid;place-items:center;font-size:11px;font-weight:900}
.dice-ring{width:92px;height:92px;padding:6px;border-radius:24px;background:conic-gradient(var(--gold) var(--p,100%),#e2e8f0 0);display:grid;place-items:center;margin:10px auto}
.dice-btn{width:100%;height:100%;border-radius:18px;border:none;background:#0f172a;color:#fff;font-size:34px;cursor:pointer}
.nav{position:fixed;bottom:0;left:0;right:0;display:grid;grid-template-columns:repeat(5,1fr);background:#fff;border-top:1px solid var(--line);padding:6px 0;z-index:30}
.nav button{background:none;border:none;color:var(--muted);font-size:11px;font-weight:800;cursor:pointer;padding:6px 2px}
.nav button.active{color:var(--navy)}
.row{border-bottom:1px solid var(--line);padding:8px 0;font-size:13px}
.avatar{width:64px;height:64px;border-radius:50%;object-fit:cover;background:#e2e8f0}
.res-avatar{width:54px;height:54px;border-radius:50%;object-fit:cover;background:#e2e8f0}
.popup{position:fixed;inset:0;background:rgba(15,23,42,.7);display:none;align-items:center;justify-content:center;z-index:90;padding:16px}
.popup-card{background:#fff;color:var(--ink);border-radius:18px;padding:22px;max-width:380px;width:100%;text-align:center}
.res-grid{display:grid;grid-template-columns:1fr 1fr;gap:12px;margin:14px 0}
.res-player{background:#f8fafc;border:1px solid var(--line);border-radius:14px;padding:10px}
</style></head><body>

<div class="topbar">
  <div class="brand">
    <button onclick="openTab('profile')" style="background:none;border:none;font-size:20px;cursor:pointer">☰</button>
    <div class="logo-badge">🎲</div>
    <span>LudoLona</span>
  </div>
  <div>
    <button id="topWalletBtn" class="cash-pill" style="display:none" onclick="openTab('wallet')">
      <span>CASH ₹<span id="topBal">0</span></span><span class="plus">+</span>
    </button>
    <button id="topLoginBtn" class="login-btn" onclick="openTab('auth')">LOGIN</button>
  </div>
</div>

<div class="wrap">
  <button id="backToMatch" class="btn-blue full" style="display:none" onclick="returnToMatch()">▶ Match mein wapas jao</button>

  <section id="tab-auth" style="display:none">
    <div class="card"><h3>Login</h3><input id="lPhone" placeholder="Mobile Number"><input id="lPass" type="password" placeholder="Password"><button class="btn full" onclick="login()">Login</button>
      <button class="btn-navy full" onclick="forgotPwd()">Forgot Password?</button></div>
    <div class="card"><h3>Register</h3><input id="rName" placeholder="Full Name"><input id="rPhone" placeholder="Mobile Number"><input id="rPass" type="password" placeholder="Password"><input id="rRef" placeholder="Referral Code (Optional)"><button class="btn full" onclick="register()">Create Account</button></div>
  </section>

  <section id="tab-home">
    <div class="card">
      <h3 style="margin:0 0 8px">Join Private Room (Code Only)</h3>
      <div style="display:flex;gap:8px">
        <input id="joinCodeInput" placeholder="Enter Room Code" style="margin:0">
        <button class="btn-navy" style="border:none;border-radius:12px;padding:0 16px;font-weight:800;cursor:pointer" onclick="joinByCode()">Join</button>
      </div>
    </div>
    <div class="mode-card mode-5min" onclick="selectMode('5_minute')">
      <div><span class="tag-pill">4 GOTI OPEN</span><span class="tag-pill">3×15s SKIP</span><h3 style="margin:8px 0 4px">5 Minute Mode</h3><small>+1/step · +56/home · Draw = Refund</small></div>
      <div style="font-size:36px">⏱️</div>
    </div>
    <div class="mode-card mode-25turn" onclick="selectMode('25_turn')">
      <div><span class="tag-pill">4 GOTI OPEN</span><span class="tag-pill">25 TURNS</span><h3 style="margin:8px 0 4px">25 Turn Mode</h3><small>+1/step · +56/home · 6 = Extra Turn · 3×15s Skip</small></div>
      <div style="font-size:36px">🔢</div>
    </div>
    <div class="mode-card mode-classic" onclick="selectMode('classic_4goti')">
      <div><span class="tag-pill">2 GOTI OPEN</span><span class="tag-pill">1×60s SKIP</span><h3 style="margin:8px 0 4px">Classic Ludo</h3><small>Normal Ludo Rules · Skip = Opponent Wins</small></div>
      <div style="font-size:36px">🎯</div>
    </div>
  </section>

  <section id="tab-matches" style="display:none">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px">
      <button onclick="openTab('home')" style="background:#fff;border:1px solid var(--line);border-radius:10px;padding:8px 12px;font-weight:800;cursor:pointer">← Modes</button>
      <span style="background:#fee2e2;color:#dc2626;padding:6px 12px;border-radius:999px;font-weight:900;font-size:12px">● LIVE NOW</span>
    </div>
    <div class="card">
      <h3 id="modeTitle" style="margin:0 0 8px"></h3>
      <div id="tierChips" class="chip-grid" style="grid-template-columns:repeat(5,1fr)"></div>
      <input id="roomCode" placeholder="Optional Private Room Code (sirf code se join hoga)">
      <button class="btn full" onclick="createMatch()">Create Match</button>
    </div>
    <div id="modeMatches"></div>
  </section>

  <section id="tab-matching" style="display:none">
    <div class="card" style="text-align:center">
      <h3>Opponent waiting...</h3>
      <p id="waitCodeText" style="color:var(--muted);font-weight:800"></p>
      <div style="font-size:24px;font-weight:900;color:var(--green)">Pool: ₹<span id="matchPoolText">0</span></div>
      <small style="color:var(--muted)">60 second mein opponent na aaye toh auto-refund.</small>
      <button class="btn-red full" style="margin-top:12px" onclick="leaveMatch()">Cancel Match</button>
    </div>
  </section>

  <section id="tab-countdown" style="display:none">
    <div class="card" style="text-align:center"><h3>Match Starting...</h3><div id="cdNum" style="font-size:52px;font-weight:900;color:var(--green)">3</div></div>
  </section>

  <section id="tab-game" style="display:none">
    <div class="hud-bar">
      <div>POT: <b style="color:var(--green)">₹<span id="gPool">0</span></b></div>
      <div id="hudModeStat" style="font-weight:900">Turns: <span id="hudStatVal">25</span></div>
      <div id="hudHearts" class="hearts">❤️❤️❤️</div>
    </div>
    <div class="ludo-board">
      <div class="quad q-red"><span id="qSelfName">You</span><div id="selfTokens" class="tokens"></div><span id="gMyScore">0</span></div>
      <div class="q-center">🏠</div>
      <div class="quad q-green"><span id="qOppName">Opponent</span><div id="oppTokens" class="tokens"></div><span id="gOppScore">0</span></div>
      <div class="quad q-blue"><small>Home / Turns</small><b id="gMyHomes">0 Home</b></div>
      <div class="q-center" style="font-size:11px;font-weight:900" id="gModeBadge">5_MINUTE</div>
      <div class="quad q-yellow"><small>My / Opp Turns</small><b id="gMyTurns">0 / 0</b></div>
    </div>
    <div class="card" style="text-align:center">
      <div id="rollStatus" style="font-size:13px;font-weight:800;color:#4f46e5;margin-bottom:4px"></div>
      <div style="font-size:13px;color:var(--muted)">Skip Timer: <b id="turnTimer">15</b>s</div>
      <div class="dice-ring" id="diceRing" style="--p:100%"><button id="diceBtn" class="dice-btn" onclick="rollDice()">🎲</button></div>
      <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px">
        <button class="btn-navy full" onclick="skipTurn()">Skip Turn</button>
        <button class="btn-blue full" onclick="captureGoti()">Capture (-Steps + Extra)</button>
      </div>
      <div style="display:grid;grid-template-columns:1fr 1fr 1fr;gap:6px;margin-top:8px">
        <input id="gSteps" type="number" placeholder="Steps">
        <input id="gHomes" type="number" min="0" max="4" placeholder="Home 0-4">
        <input id="gTurns" type="number" placeholder="Turns">
      </div>
      <button class="btn full" onclick="submitScore()">Update Score</button>
      <button class="btn-red full" onclick="leaveMatch()">Leave Match</button>
    </div>
  </section>

  <section id="tab-wallet" style="display:none">
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">DEPOSIT CASH</small><div class="bal-big">₹<span id="wDep">0</span></div><button class="btn-blue full" onclick="openAddMoney()">+ ADD MONEY</button></div>
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">WINNING CASH</small><div class="bal-big">₹<span id="wWin">0</span></div>
      <small style="color:var(--muted)">Locked (Pending Withdraw): <b>₹<span id="wLock">0</span></b></small>
      <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:8px"><button class="btn" onclick="openTab('withdraw')">↑ WITHDRAW</button><button onclick="convertWinning()" style="background:#fff;border:1px solid var(--line);border-radius:12px;font-weight:800;cursor:pointer">⇄ CONVERT</button></div></div>
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">REFERRAL EARNING (2%)</small><div class="bal-big">₹<span id="wRef">0</span></div><button class="btn-navy full" style="background:#f59e0b;color:#0f172a" onclick="redeemRef()">REDEEM</button></div>
    <div class="card"><h3>History</h3><div id="depHist"></div><div id="wdHist"></div><div id="refHist"></div></div>
  </section>

  <section id="tab-addmoney" style="display:none">
    <div class="card">
      <h3>Add Cash</h3>
      <input id="depAmt" type="number" value="20" min="20" max="100000">
      <div class="chip-grid"><button class="chip" onclick="setDepAmt(100)">+100</button><button class="chip" onclick="setDepAmt(500)">+500</button><button class="chip" onclick="setDepAmt(1000)">+1000</button><button class="chip" onclick="setDepAmt(5000)">+5000</button></div>
      <button class="btn-navy full" onclick="showQrStep()">SHOW QR</button>
    </div>
    <div id="qrBox" class="card" style="display:none;text-align:center">
      <div>ORDER: <b id="qrOrderId"></b> · PAY: ₹<b id="qrPayAmt"></b></div>
      <p>UPI ID: <b id="upiIdText"></b></p>
      <img id="qrImg" style="max-width:210px;display:none;margin:8px auto;border-radius:12px">
      <input id="depUtr" placeholder="Enter UTR / Ref No">
      <button class="btn full" onclick="submitDeposit()">Submit Payment Proof</button>
    </div>
  </section>

  <section id="tab-withdraw" style="display:none">
    <div class="card"><h3>Withdraw Winning Cash</h3><p>Available: <b>₹<span id="wdAvail">0</span></b></p><input id="wdAmt" type="number" placeholder="100 - 5000"><input id="wdUpi" placeholder="name@upi"><button class="btn full" onclick="submitWithdraw()">Request Withdraw</button></div>
  </section>

  <section id="tab-profile" style="display:none">
    <div class="card" style="text-align:center">
      <img id="pAvatar" class="avatar" src=""><br>
      <input type="file" accept="image/*" onchange="onAvatarFile(event)">
      <input id="pName" placeholder="Username">
      <button class="btn full" onclick="saveProfile()">Save Profile</button>
      <p>Referral Code: <b id="refCodeText"></b> (<span id="refCount">0</span> invited)</p>
      <button class="btn-red full" onclick="logout()">Logout</button>
    </div>
  </section>
</div>

<div id="resultPopup" class="popup">
  <div class="popup-card">
    <h2 id="resTitle" style="margin:0 0 6px">Match Result</h2>
    <p id="resSub" style="color:var(--muted);margin:0"></p>
    <div class="res-grid">
      <div class="res-player">
        <img id="resP1Img" class="res-avatar" src="">
        <div id="resP1Name" style="font-weight:900;margin-top:6px"></div>
        <div id="resP1Score" style="color:var(--green);font-weight:900"></div>
      </div>
      <div class="res-player">
        <img id="resP2Img" class="res-avatar" src="">
        <div id="resP2Name" style="font-weight:900;margin-top:6px"></div>
        <div id="resP2Score" style="color:var(--green);font-weight:900"></div>
      </div>
    </div>
    <button class="btn full" onclick="closeResultPopup()">OK</button>
  </div>
</div>

<nav class="nav">
  <button id="nav-home" class="active" onclick="openTab('home')">HOME</button>
  <button id="nav-matches" onclick="openTab('matches')">LIVE</button>
  <button id="nav-game" onclick="openTab('game')">BOARD</button>
  <button id="nav-wallet" onclick="openTab('wallet')">WALLET</button>
  <button id="nav-profile" onclick="openTab('profile')">ACCOUNT</button>
</nav>

<script src="/socket.io/socket.io.js"></script>
<script>
const socket = io();
const TIERS = [10,20,50,100,200,300,500,1000,1500,2000,2500,3000,5000];
const MODE_NAMES = { '5_minute':'5 Minute Mode', '25_turn':'25 Turn Mode', classic_4goti:'Classic Ludo' };
let user = JSON.parse(localStorage.getItem('ll_user')||'null');
let settings = {}, currentMode = '5_minute', selectedTier = 10;
let activeMatchId = localStorage.getItem('ll_match') || null;
let currentMatch = null, countdownDoneForMatch = null;
let timeOffset = 0, myDeadline = 0, turnTick = null, currentOrderId = '', avatarData = '';
const esc = s => String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const api = (u,o={}) => fetch(u,{headers:{'Content-Type':'application/json'},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});

function openTab(t){
  if (t === 'game' && (!currentMatch || currentMatch.status !== 'active')) {
    return alert('Koi active match nahi hai.');
  }
  ['auth','home','matches','matching','countdown','game','wallet','addmoney','withdraw','profile'].forEach(k=>{
    const el=document.getElementById('tab-'+k); if(el) el.style.display = k===t ? 'block' : 'none';
  });
  ['home','matches','game','wallet','profile'].forEach(k=>{
    const b=document.getElementById('nav-'+k); if(b) b.classList.toggle('active', k===t);
  });
  if(t==='wallet' || t==='withdraw' || t==='profile') refreshUser();
  if(t==='matches') loadModeMatches();
}
function returnToMatch(){ if(currentMatch && currentMatch.status==='active') openTab('game'); }
async function forgotPwd(){
  const phone = prompt('Apna mobile number dalein:'); if(!phone) return;
  try{ await api('/api/forgot-password',{method:'POST',body:JSON.stringify({phone})}); alert('Reset request admin ko bhej di gayi.'); }catch(e){ alert(e.message); }
}
async function login(){
  try{ user=(await api('/api/login',{method:'POST',body:JSON.stringify({phone:lPhone.value,password:lPass.value})})).user; localStorage.setItem('ll_user',JSON.stringify(user)); boot(); }catch(e){ alert(e.message); }
}
async function register(){
  try{ user=(await api('/api/register',{method:'POST',body:JSON.stringify({name:rName.value,phone:rPhone.value,password:rPass.value,referralCode:rRef.value})})).user; localStorage.setItem('ll_user',JSON.stringify(user)); boot(); }catch(e){ alert(e.message); }
}
function logout(){ user=null; activeMatchId=null; currentMatch=null; localStorage.removeItem('ll_user'); localStorage.removeItem('ll_match'); boot(); }

function selectMode(m){ if(!user) return openTab('auth'); currentMode=m; modeTitle.textContent=MODE_NAMES[m]||m; renderTiers(); loadModeMatches(); openTab('matches'); }
function renderTiers(){ tierChips.innerHTML=TIERS.map(t=>'<button class="chip '+(t===selectedTier?'active':'')+'" onclick="pickTier('+t+')">₹'+t+'</button>').join(''); }
function pickTier(t){ selectedTier=t; renderTiers(); }

async function loadModeMatches(){
  if(!user) return;
  const ms = await api('/api/matches?mode='+currentMode);
  const pct = settings.winnerPercent || 95;
  modeMatches.innerHTML = ms.map(m=>{
    const pool = Math.floor(m.entryFee*2*pct/100);
    return '<div class="match-row"><div class="match-top"><span>2 PLAYERS · 1 WINNER</span><span>'+(m.openGotis||4)+' OPEN</span></div><div class="match-grid"><div class="pool-box">₹'+pool+'</div><span class="ready-pill">'+m.status+'</span>'+(m.status==='open'&&m.creatorId!==user.id?'<button class="entry-btn" onclick="joinMatch(\\''+m.id+'\\')">₹'+m.entryFee+'</button>':'<div class="pool-box">₹'+m.entryFee+'</div>')+'</div></div>';
  }).join('') || '<div class="card" style="text-align:center;color:var(--muted)">No public live matches yet.</div>';
}

async function createMatch(){
  try{
    const d=await api('/api/matches',{method:'POST',body:JSON.stringify({userId:user.id,mode:currentMode,entryFee:selectedTier,roomCode:roomCode.value})});
    activeMatchId=d.match.id; localStorage.setItem('ll_match',activeMatchId);
    socket.emit('match:join_room',activeMatchId);
    handleMatchUpdate(d.match);
  }catch(e){ alert(e.message); }
}
async function joinByCode(){
  if(!user) return openTab('auth');
  try{
    const d=await api('/api/matches/join-by-code',{method:'POST',body:JSON.stringify({userId:user.id,roomCode:joinCodeInput.value})});
    activeMatchId=d.match.id; localStorage.setItem('ll_match',activeMatchId);
    socket.emit('match:join_room',activeMatchId);
    handleMatchUpdate(d.match);
  }catch(e){ alert(e.message); }
}
async function joinMatch(id){
  try{
    const d=await api('/api/matches/'+id+'/join',{method:'POST',body:JSON.stringify({userId:user.id})});
    activeMatchId=id; localStorage.setItem('ll_match',activeMatchId);
    socket.emit('match:join_room',id);
    handleMatchUpdate(d.match);
  }catch(e){ alert(e.message); }
}
async function leaveMatch(){ if(!activeMatchId) return; try{ const d=await api('/api/matches/'+activeMatchId+'/leave',{method:'POST',body:JSON.stringify({userId:user.id})}); handleMatchUpdate(d.match); }catch(e){ alert(e.message); } }

function showResultPopup(m){
  const cScore = m.scores?.[m.creatorId]?.totalScore || 0;
  const jScore = m.scores?.[m.joinerId]?.totalScore || 0;
  resTitle.textContent = m.status==='refunded_draw' ? 'Match Draw (Fee Refunded)' : (m.status==='expired_refunded' ? 'No Opponent (Auto Refunded)' : (m.winnerId===user.id ? 'You Won! ₹'+(m.winnerPrize||0) : 'Match Over'));
  resSub.textContent = m.status==='completed' ? 'Final Score Card' : m.status;
  const fallbackImg = 'data:image/svg+xml;utf8,<svg xmlns="http://www.w3.org/2000/svg" width="64" height="64"><rect width="64" height="64" fill="%23cbd5e1"/><text x="32" y="40" font-size="24" text-anchor="middle" fill="%230f172a">U</text></svg>';
  resP1Img.src = m.creatorAvatar || fallbackImg;
  resP1Name.textContent = m.creatorName || 'Player 1';
  resP1Score.textContent = 'Score: ' + cScore;
  resP2Img.src = m.joinerAvatar || fallbackImg;
  resP2Name.textContent = m.joinerName || 'Player 2';
  resP2Score.textContent = 'Score: ' + jScore;
  resultPopup.style.display = 'flex';
}
function closeResultPopup(){ resultPopup.style.display = 'none'; openTab('home'); }

function handleMatchUpdate(m){
  if(!user||!m) return;
  if(m.serverNow) timeOffset = m.serverNow - Date.now();
  if(m.id !== activeMatchId) return;
  currentMatch = m;
  backToMatch.style.display = m.status==='active' ? 'block' : 'none';
  if(m.status==='open'){
    matchPoolText.textContent=m.pool;
    waitCodeText.textContent = m.isPrivate ? ('Private Room Code: ' + m.roomCode) : 'Public Matchmaking';
    openTab('matching');
    return;
  }
  if(m.status==='active'){
    if(countdownDoneForMatch!==m.id){
      countdownDoneForMatch=m.id; openTab('countdown');
      let n=3; cdNum.textContent=n;
      const iv=setInterval(()=>{ n--; if(n<=0){ clearInterval(iv); renderGame(m); openTab('game'); } else cdNum.textContent=n; },1000);
    } else { renderGame(m); }
    return;
  }
  if(['completed','refunded_draw','cancelled_refunded','expired_refunded'].includes(m.status)){
    activeMatchId=null; localStorage.removeItem('ll_match');
    currentMatch=null; backToMatch.style.display='none'; clearInterval(turnTick); refreshUser();
    showResultPopup(m);
  }
}
socket.on('match:update', handleMatchUpdate);
socket.on('connect', ()=>{ if(activeMatchId) socket.emit('match:join_room', activeMatchId); });
socket.on('match:countdown', (d)=>{ if(d && d.matchId===activeMatchId){ openTab('countdown'); cdNum.textContent=d.seconds||3; } });

function renderGame(m){
  const isCreator = m.creatorId === user.id;
  const oppId = isCreator ? m.joinerId : m.creatorId;
  const sc = (m.scores && m.scores[user.id]) || { stepsMoved:0, gotisHome:0, turnsPlayed:0, totalScore:0 };
  const oppSc = (oppId && m.scores && m.scores[oppId]) || { stepsMoved:0, gotisHome:0, turnsPlayed:0, totalScore:0 };
  const openCount = m.openGotis || (m.mode==='classic_4goti' ? 2 : 4);
  const activeTurnId = m.currentTurnUserId || m.creatorId;
  const selfOrder = activeTurnId === user.id ? 'FIRST' : 'LAST';
  const oppOrder = oppId && activeTurnId === oppId ? 'FIRST' : 'LAST';

  gPool.textContent = m.pool;
  qSelfName.innerHTML = esc(user.name) + ' <span class="turn-tag">' + selfOrder + '</span>';
  qOppName.innerHTML = esc((isCreator ? m.joinerName : m.creatorName) || 'Opponent') + ' <span class="turn-tag">' + oppOrder + '</span>';
  selfTokens.innerHTML = Array.from({length:openCount},(_,i)=>'<span class="tok">'+(i+1)+'</span>').join('');
  oppTokens.innerHTML = Array.from({length:openCount},(_,i)=>'<span class="tok">'+(i+1)+'</span>').join('');
  gMyScore.textContent = sc.totalScore;
  gOppScore.textContent = oppSc.totalScore;
  gMyHomes.textContent = sc.gotisHome + ' Home';
  gMyTurns.textContent = (25 - (sc.turnsPlayed||0)) + ' / ' + (25 - (oppSc.turnsPlayed||0));
  gModeBadge.textContent = m.mode.toUpperCase();

  const maxSkips = m.mode==='classic_4goti' ? 1 : 3;
  const usedSkips = (m.skips && m.skips[user.id]) || 0;
  hudHearts.innerHTML = Array.from({length:maxSkips},(_,i)=>'<span class="heart '+(i<usedSkips?'lost':'')+'">❤️</span>').join('');

  clearInterval(turnTick);
  myDeadline = (m.turnDeadlines && m.turnDeadlines[activeTurnId]) || 0;
  const totalSkipSec = m.mode==='classic_4goti' ? 60 : 15;
  const tick = ()=>{
    const now = Date.now() + timeOffset;
    if(m.mode==='5_minute' && m.startedAt){
      const leftMs = Math.max(0, 5*60*1000 - (now - new Date(m.startedAt).getTime()));
      hudModeStat.innerHTML = 'Time: <span>'+String(Math.floor(leftMs/60000)).padStart(2,'0')+':'+String(Math.floor((leftMs%60000)/1000)).padStart(2,'0')+'</span>';
    } else if(m.mode==='25_turn'){
      hudModeStat.innerHTML = 'Turns Left: <span>'+Math.max(0, 25 - (sc.turnsPlayed||0))+'</span>';
    } else {
      hudModeStat.innerHTML = 'Classic <span>4 Home</span>';
    }
    const leftSkip = myDeadline ? Math.max(0, (myDeadline - now)/1000) : 0;
    turnTimer.textContent = Math.ceil(leftSkip);
    diceRing.style.setProperty('--p', Math.max(0, Math.min(100, (leftSkip/totalSkipSec)*100)) + '%');
  };
  tick(); turnTick = setInterval(tick, 150);
}

function rollDice(){
  if(!activeMatchId) return;
  socket.emit('match:roll',{matchId:activeMatchId,userId:user.id},(r)=>{
    if(!r || r.error){ rollStatus.textContent = r?.error || ''; return; }
    diceBtn.textContent = ['⚀','⚁','⚂','⚃','⚄','⚅'][r.diceValue-1];
    if(r.turnCancelled) rollStatus.textContent = '3 Six! Turn Cancelled';
    else if(r.bonusTurn) rollStatus.textContent = '6! Extra Turn';
    else rollStatus.textContent = 'Rolled ' + r.diceValue;
  });
}
function captureGoti(){
  if(!activeMatchId) return;
  const lost = Number(prompt('Opponent goti kitne step chali thi? (Score minus)') || 0);
  socket.emit('match:capture',{matchId:activeMatchId,userId:user.id,stepsLost:lost},(r)=>{
    if(r&&r.error) alert(r.error); else rollStatus.textContent = 'Captured! Extra Move!';
  });
}
function skipTurn(){ if(activeMatchId) socket.emit('match:skip',{matchId:activeMatchId,userId:user.id},(r)=>{ if(r&&r.error) alert(r.error); }); }
function submitScore(){
  if(!activeMatchId) return;
  socket.emit('match:score',{
    matchId:activeMatchId, userId:user.id,
    stepsMoved: gSteps.value===''?undefined:Number(gSteps.value),
    gotisHome: gHomes.value===''?undefined:Number(gHomes.value),
    turnsPlayed: gTurns.value===''?undefined:Number(gTurns.value)
  });
}

function openAddMoney(){ qrBox.style.display='none'; openTab('addmoney'); }
function setDepAmt(v){ depAmt.value=v; }
function showQrStep(){
  const amt=Number(depAmt.value);
  if(amt<20||amt>100000) return alert('₹20 se ₹1,00,000 ke beech rakhein');
  currentOrderId='TXN'+Math.random().toString(36).slice(2,10).toUpperCase();
  qrOrderId.textContent=currentOrderId; qrPayAmt.textContent=amt; upiIdText.textContent=settings.upiId||'ludolona@upi';
  if(settings.qrImage){ qrImg.src=settings.qrImage; qrImg.style.display='block'; }
  qrBox.style.display='block';
}
async function submitDeposit(){ try{ await api('/api/deposits',{method:'POST',body:JSON.stringify({userId:user.id,amount:depAmt.value,utr:depUtr.value,orderId:currentOrderId})}); alert('Submitted'); depUtr.value=''; refreshUser(); }catch(e){ alert(e.message); } }
async function submitWithdraw(){ try{ await api('/api/withdrawals',{method:'POST',body:JSON.stringify({userId:user.id,amount:wdAmt.value,upiId:wdUpi.value})}); alert('Requested'); wdAmt.value=''; wdUpi.value=''; refreshUser(); }catch(e){ alert(e.message); } }
async function convertWinning(){ const amt=prompt('Amount to convert?'); if(!amt) return; try{ await api('/api/wallet/convert',{method:'POST',body:JSON.stringify({userId:user.id,amount:Number(amt)})}); refreshUser(); }catch(e){ alert(e.message); } }
async function redeemRef(){ try{ const d=await api('/api/wallet/redeem-referral',{method:'POST',body:JSON.stringify({userId:user.id})}); alert('Redeemed ₹'+d.redeemed); refreshUser(); }catch(e){ alert(e.message); } }
function onAvatarFile(e){ const f=e.target.files[0]; if(!f) return; const r=new FileReader(); r.onload=()=>{ avatarData=r.result; pAvatar.src=avatarData; }; r.readAsDataURL(f); }
async function saveProfile(){ try{ const d=await api('/api/user/'+user.id+'/profile',{method:'POST',body:JSON.stringify({name:pName.value,avatar:avatarData})}); user={...user,...d.user}; localStorage.setItem('ll_user',JSON.stringify(user)); avatarData=''; alert('Saved'); }catch(e){ alert(e.message); } }

async function refreshUser(){
  if(!user) return;
  const u=await api('/api/user/'+user.id);
  user={...user,...u}; localStorage.setItem('ll_user',JSON.stringify(user));
  topBal.textContent=user.balance||0; wDep.textContent=user.depositBalance||0; wWin.textContent=user.winningBalance||0;
  wLock.textContent=user.lockedBalance||0; wdAvail.textContent=user.winningBalance||0; wRef.textContent=user.referralEarnings||0;
  refCodeText.textContent=user.referralCode||''; refCount.textContent=user.referralsCount||0;
  pName.value=user.name||''; pAvatar.src=user.avatar||'data:image/svg+xml;utf8,<svg xmlns="http://www.w3.org/2000/svg" width="64" height="64"><rect width="64" height="64" fill="%23cbd5e1"/><text x="32" y="40" font-size="24" text-anchor="middle" fill="%230f172a">U</text></svg>';
  const h=await api('/api/user/'+user.id+'/history');
  depHist.innerHTML=(h.deposits||[]).map(d=>'<div class="row">+₹'+d.amount+' | '+d.status+(d.rejectReason?' ('+esc(d.rejectReason)+')':'')+'</div>').join('');
  wdHist.innerHTML=(h.withdrawals||[]).map(w=>'<div class="row">-₹'+w.amount+' | '+w.status+(w.rejectReason?' ('+esc(w.rejectReason)+')':'')+'</div>').join('');
  refHist.innerHTML=(h.referrals||[]).map(r=>'<div class="row">Ref +₹'+r.amount+' ('+r.type+')</div>').join('');
  return u;
}

async function boot(){
  settings=await api('/api/settings');
  topWalletBtn.style.display=user?'inline-flex':'none';
  topLoginBtn.style.display=user?'none':'inline-block';
  if(user){
    let u; try{ u = await refreshUser(); }catch(e){ if(/User nahi mila/.test(e.message)){ return logout(); } u = user; }
    const resumeId = activeMatchId || u.activeMatchId;
    if(resumeId){
      try{
        const d = await api('/api/matches/'+resumeId);
        if(d.match && (d.match.status==='open' || d.match.status==='active')){
          activeMatchId = d.match.id; localStorage.setItem('ll_match', activeMatchId);
          socket.emit('match:join_room', activeMatchId);
          return handleMatchUpdate(d.match);
        }
      }catch(e){}
      localStorage.removeItem('ll_match'); activeMatchId=null;
    }
    openTab('home');
  } else { openTab('auth'); }
}
boot();
</script></body></html>`);
});

// ---------- ADMIN PANEL (/admin) ----------
app.get('/admin', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>LudoLona Admin</title>
<style>body{font-family:system-ui,sans-serif;background:#0b1120;color:#f1f5f9;max-width:980px;margin:auto;padding:16px}.card{background:#1e293b;padding:14px;border-radius:10px;margin-bottom:12px}input,button{padding:8px 10px;border-radius:6px;border:none;margin:3px}button{background:#22c55e;color:#052e16;font-weight:700;cursor:pointer}.red{background:#ef4444;color:#fff}.gold{background:#facc15;color:#0f172a}.row{border-bottom:1px solid #334155;padding:8px 0;font-size:13px}</style></head><body>
<h2>LudoLona Admin Panel</h2>
<div id="loginBox" class="card"><input id="admUser" placeholder="Username"><input id="admPass" type="password" placeholder="Password"><button onclick="adminLogin()">Login</button></div>
<div id="panelBox" style="display:none">
  <button onclick="loadData()">Refresh</button><button class="red" onclick="logout()">Logout</button>
  <div class="card"><h3>QR, Economy & Special Boost Settings</h3>
    UPI: <input id="sUpi"><br>Telegram: <input id="sTg" style="width:260px"><br>
    Winner %: <input id="sWin" type="number" style="width:70px">
    Special Score Multiplier: <input id="sBoost" type="number" step="0.5" min="1" style="width:70px"><br>
    QR URL: <input id="sQrUrl" style="width:280px"><input type="file" accept="image/*" onchange="onQrFile(event)"><br>
    <img id="qrPreview" style="max-width:160px;display:none;margin-top:6px"><br><button onclick="saveSettings()">Save QR & Settings</button></div>
  <div class="card"><h3>Pending Deposits</h3><div id="depList"></div></div>
  <div class="card"><h3>Pending Withdrawals</h3><div id="wdList"></div></div>
  <div class="card"><h3>Password Reset Requests</h3><div id="pwdList"></div></div>
  <div class="card"><h3>Active Matches</h3><div id="matchList"></div></div>
  <div class="card"><h3>Users & Special Player Control (All Modes, Stealth)</h3><div id="userList"></div></div>
  <div class="card"><h3>Referral Commission Logs</h3><div id="refLogList"></div></div>
</div>
<script>
const esc = s => String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let token=localStorage.getItem('ll_adm')||'',qrData='',specialSet=new Set();
const aApi=(u,o={})=>fetch(u,{headers:{'Content-Type':'application/json','x-admin-token':token},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});
async function adminLogin(){try{token=(await aApi('/api/admin/login',{method:'POST',body:JSON.stringify({username:admUser.value,password:admPass.value})})).token;localStorage.setItem('ll_adm',token);show();}catch(e){alert(e.message);}}
function logout(){token='';localStorage.removeItem('ll_adm');loginBox.style.display='block';panelBox.style.display='none';}
function show(){loginBox.style.display='none';panelBox.style.display='block';loadData();}
function onQrFile(e){const f=e.target.files[0];if(!f)return;const r=new FileReader();r.onload=()=>{qrData=r.result;qrPreview.src=qrData;qrPreview.style.display='block';};r.readAsDataURL(f);}
async function loadData(){try{const db=await aApi('/api/admin/data');
  specialSet = new Set(db.specialWinners || []);
  sUpi.value=db.settings.upiId||'';sTg.value=db.settings.telegramUrl||'';sWin.value=db.settings.winnerPercent||95;sBoost.value=db.settings.specialScoreBoostMultiplier||2;qrData=db.settings.qrImage||'';if(qrData){qrPreview.src=qrData;qrPreview.style.display='block';}
  depList.innerHTML=db.deposits.filter(d=>d.status==='pending').map(d=>'<div class="row">'+esc(d.name)+' ('+esc(d.phone)+') ₹'+d.amount+' UTR:'+esc(d.utr)+' <button onclick="act(\\'deposits\\',\\''+d.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="actReject(\\'deposits\\',\\''+d.id+'\\')">Reject</button></div>').join('')||'<small>None</small>';
  wdList.innerHTML=db.withdrawals.filter(w=>w.status==='pending').map(w=>'<div class="row">'+esc(w.name)+' ('+esc(w.phone)+') ₹'+w.amount+' UPI:'+esc(w.upiId)+' <button onclick="act(\\'withdrawals\\',\\''+w.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="actReject(\\'withdrawals\\',\\''+w.id+'\\')">Reject</button></div>').join('')||'<small>None</small>';
  pwdList.innerHTML=db.passwordRequests.filter(p=>p.status==='pending').map(p=>'<div class="row">'+esc(p.phone)+' <input id="np_'+p.id+'" placeholder="New password"><button onclick="resolvePwd(\\''+p.id+'\\')">Set & Resolve</button></div>').join('')||'<small>None</small>';
  matchList.innerHTML=db.matches.filter(m=>m.status==='active').map(m=>'<div class="row"><b>'+m.mode+'</b> ₹'+m.entryFee+' '+esc(m.creatorName)+' vs '+esc(m.joinerName)+' <button onclick="resMatch(\\''+m.id+'\\',\\''+m.creatorId+'\\')">'+esc(m.creatorName)+'</button><button onclick="resMatch(\\''+m.id+'\\',\\''+m.joinerId+'\\')">'+esc(m.joinerName)+'</button></div>').join('')||'<small>None</small>';
  userList.innerHTML=db.users.map(u=>{
    const isSpec = specialSet.has(u.id);
    return '<div class="row"><b>'+esc(u.name)+'</b> | '+esc(u.phone)+' | Bal: ₹'+(u.balance||0)+' | Lock: ₹'+(u.lockedBalance||0)+' '+(isSpec?'<b>[SPECIAL]</b>':'')+' <button class="gold" onclick="toggleSpecial(\\''+u.id+'\\','+(!isSpec)+')">'+(isSpec?'Remove Special':'Make Special')+'</button><button onclick="adjWallet(\\''+u.id+'\\',100)">+100</button><button class="red" onclick="toggleBlock(\\''+u.id+'\\','+(!u.blocked)+')">'+(u.blocked?'Unblock':'Block')+'</button></div>';
  }).join('')||'<small>No users</small>';
  refLogList.innerHTML=(db.referralLogs||[]).slice(0,20).map(r=>'<div class="row">'+esc(r.referrerName)+' +₹'+r.amount+' ('+esc(r.type)+' from '+esc(r.fromUserName)+')</div>').join('')||'<small>None</small>';
}catch(e){logout();}}
async function toggleSpecial(userId,enabled){await aApi('/api/admin/special-winners',{method:'POST',body:JSON.stringify({userId,enabled})});loadData();}
async function saveSettings(){const qr=sQrUrl.value.trim()||qrData;const d=await aApi('/api/admin/settings',{method:'POST',body:JSON.stringify({upiId:sUpi.value.trim(),telegramUrl:sTg.value.trim(),winnerPercent:Number(sWin.value),specialScoreBoostMultiplier:Number(sBoost.value),qrImage:qr})});qrData=d.settings.qrImage||'';sQrUrl.value='';alert('Saved');loadData();}
async function act(type,id,action){await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action})});loadData();}
async function actReject(type,id){const reason=prompt('Reject reason?')||'';await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action:'reject',reason})});loadData();}
async function resolvePwd(id){await aApi('/api/admin/password-requests/'+id+'/resolve',{method:'POST',body:JSON.stringify({newPassword:document.getElementById('np_'+id).value})});loadData();}
async function resMatch(id,winnerId){const r=await aApi('/api/admin/matches/'+id+'/resolve',{method:'POST',body:JSON.stringify({winnerId})});alert('Prize ₹'+r.prize);loadData();}
async function adjWallet(id,delta){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({delta})});loadData();}
async function toggleBlock(id,blocked){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({blocked})});loadData();}
if(token)show();
</script></body></html>`);
});


app.use((err, req, res, next) => {
  console.error('Server error:', err);
  res.status(err.status || 500).json({ error: err.message || 'Internal server error' });
});

server.listen(PORT, () => console.log(`LudoLona App: http://localhost:${PORT} | Admin: http://localhost:${PORT}/admin`));
