#!/usr/bin/env python3
"""Generate leanSphincs/Proof/Certificates/H34: exact rational certificates for the FORS lifetimes of leanSphincs.

The key, `leanSphincs` (KEYS, set_key), has hash values of 18 bytes (D = 144, the target q / 2^143), WOTS+C of 36 chains
of length 16 (target sum 340; key generation makes 1 + 36 * 15 + 2 = 543 hash calls per leaf of the top
layer, one SHAKE256 call for the 36 chain starts of a key), a hypertree of three layers 22 + 6 + 6 (H = 34) and FORS of 18 trees of
height 9, with two kept subtrees: b = 34 (the automated users, every instance) and b = 21 (the standard users: 2^9 leaves of the top
layer and everything below them); b is `subtreeHeight`, the index bits of the kept instances. A key signs at most N
messages. PINNED pins, per kept subtree, the limit N at D - 1 = 143 bits, proved on two routes, with the split lx of
the routes. The files are leanSphincs/Proof/Certificates/H34.lean (H34/) and leanSphincs/Proof/LifetimesH34.lean, where each
lifetime is a theorem for every `Params` with the key's fields (`Statements/Security.lean` applies them to `Params.hyper18`). The
threshold of an entry of the large route is on a finer grid near its top (FINE, FINE_FROM).

Usage (from formal/; needs Python 3.12 or later and numpy, for the float searches that choose the parameters
(and scipy for `attack`);
the searches use only the deterministic floats below, so the files are the same on every platform):
    python3 scripts/certificates.py regen [ROOT] [--jobs N]   # every generated file of the key (under ROOT)
    python3 scripts/certificates.py check B N LX              # check one kept subtree at D - 1 bits (exit 1 if
                                                    # it fails)
    python3 scripts/certificates.py limits [B] [--jobs N]     # search the limits (N, lx) at D - 1 bits, printed
                                                    # as the lines of PINNED[key]['limits']
    python3 scripts/certificates.py attack [BITS]             # the upper bound of the searches (attack_bits)
    python3 scripts/certificates.py scan B LX0 LX1 N0 N1 STEP [--den M] [--jobs N]   # both routes on a grid
                                                    # of N and of splits (LX0 down to LX1, step 1/M, default
                                                    # 1/32): the certified set near the crossing of the
                                                    # routes, where it is not monotone in N
(regen runs in parallel tasks, --jobs N, default every core, and writes the same files as --jobs 1; --leaf L sets
the leaf cost of the keygen credit.)
Then `lake build leanSphincs` (the kernel re-checks every certificate). `limits` and `scan` are searches: a result
counts only once it is pinned and the build passes.

For each kept subtree (b, N, lx), with qh = floor(2^(D + lx)) and v the number of chains (36):
  * a Poisson table at rate N/2^b + (2M - 1) qtop / (M denB 2^b), M = 2^(H - b), qtop the largest budget
    it serves (rate_of; checkPT, checkRate);
  * the small route at qh: an option at baseline rho/2^D (checkOpt: one Chernoff factor, checkOptF, or the split
    by big indices with the class law, checkOptJ; the lower bound is kept), the near certificate
    (checkOptN) and the rational check checkSmallF (SmallBudget/Closing.lean, `checkSmallFD`);
  * the large route: a cover of every budget q' in [qh + 1, 2^(D - 1)] at the survival-weighted baseline
    (`checkCoverWD`, LargeBudget/Covers.lean).
Everything below mirrors the Lean checkers exactly (Fractions); floats only choose parameters.
The Lean file stores the scalars of each table, option and near certificate; the Lean functions poisOf,
buildOptD and buildOptND (Certificates/Build.lean, Certificates/BuildLevels.lean) rebuild their lists as fill_poisT,
fill_opt and make_optN do here (in integers, from the numerators P1L, P2L of the moment tables), and a rebuilt
table, option or near certificate passes its checker by construction (checkPT_poisOf, checkOptF_buildD,
checkOptN_buildD): the kernel evaluates the construction and a few scalar conditions. An option of the split by
big indices (OptJ) stores its scalars and its bound, and the kernel evaluates its check (fill_optJ here).
The moment tables P1tab, P2tab (CoverBound/MomentTable.lean) are the closed forms of the FORS moments
(CoverBound/MomentBounds.lean), computed here by the same integer recipe as the Lean kernel.
"""
from fractions import Fraction as Fr
import math, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ---------------- deterministic floats ----------------
#
# Floats only choose parameters, but a choice decides what is generated: exp, log, pow and lgamma of the C library
# and of numpy differ by a unit in the last place between platforms, and the generated files with them. The
# functions below use only +, -, *, / (IEEE 754: the same result everywhere), floor, frexp and ldexp, the same
# sequence on a float and on a numpy array, so the files are the same on every platform.

LN2 = 0.6931471805599453
LN2_HI, LN2_LO = 0.6931471803691238, 1.9082149292705877e-10      # LN2_HI has 32 trailing zero bits: k LN2_HI is exact
INV_LN2 = 1.4426950408889634
SQRT_HALF = 0.7071067811865476
HALF_LOG_2PI = 0.9189385332046727

def fexp(x):
    """exp(x)"""
    if x > 709.0: return math.inf
    if x < -745.0: return 0.0
    k = math.floor(x * INV_LN2 + 0.5)
    r = (x - k * LN2_HI) - k * LN2_LO
    p = 1.0
    for i in range(14, 0, -1): p = 1.0 + r * p / i
    return math.ldexp(p, k)

def fexp_np(x):
    """fexp on an array (entries in [-745, 709]), bit for bit"""
    import numpy as np
    k = np.floor(x * INV_LN2 + 0.5)
    r = (x - k * LN2_HI) - k * LN2_LO
    p = np.ones_like(r)
    for i in range(14, 0, -1): p = 1.0 + r * p / i
    return np.ldexp(p, k.astype(np.int64))

def flog(x):
    """log(x), x > 0"""
    m, e = math.frexp(x)
    if m < SQRT_HALF: m, e = 2.0 * m, e - 1
    s = (m - 1.0) / (m + 1.0)
    z = s * s
    p = 0.0
    for i in range(27, 0, -2): p = p * z + 1.0 / i
    return e * LN2_HI + (2.0 * s * p + e * LN2_LO)

def flog_np(x):
    """flog on an array, bit for bit"""
    import numpy as np
    m, e = np.frexp(x)
    low = m < SQRT_HALF
    m, e = np.where(low, 2.0 * m, m), np.where(low, e - 1, e)
    s = (m - 1.0) / (m + 1.0)
    z = s * s
    p = np.zeros_like(s)
    for i in range(27, 0, -2): p = p * z + 1.0 / i
    return e * LN2_HI + (2.0 * s * p + e * LN2_LO)

def flog1p(x):
    u = 1.0 + x
    return x if u == 1.0 else flog(u) * x / (u - 1.0)

def flog2(x): return flog(x) / LN2

def flgamma(x):
    """log Gamma(x), x >= 1 (Stirling's series from 16 on)"""
    x, a = float(x), 0.0
    while x < 16.0:
        a += flog(x)
        x += 1.0
    r = 1.0 / (x * x)
    return (x - 0.5) * flog(x) - x + HALF_LOG_2PI + (1.0 / 12 - r * (1.0 / 360 - r * (1.0 / 1260 - r / 1680))) / x - a

def fpow2(x):
    """2^x"""
    k = math.floor(x)
    return math.ldexp(fexp((x - k) * LN2), k)

def fpowi(x, k):
    """x^k for an integer k >= 1, by multiplications in a fixed order"""
    r = x
    for _ in range(k - 1): r = r * x
    return r

def two(e): return math.ldexp(1.0, e)       # 2^e, e an integer

def nelder_mead(f, x0, maxiter=4000, xatol=1e-6, fatol=1e-13):
    """Nelder and Mead's simplex search from x0 (a list), with the steps and the stopping rule of
    scipy.optimize.minimize(method='Nelder-Mead'): returns (the least value found, its point). The simplex is
    sorted by a stable sort (numpy's breaks ties differently from one platform to another) and its sums are
    taken in order."""
    n = len(x0)
    sim = [list(x0)]
    for k in range(n):
        y = list(x0)
        y[k] = 1.05 * y[k] if y[k] != 0 else 0.00025
        sim.append(y)
    fs = [f(x) for x in sim]
    def order():
        idx = sorted(range(n + 1), key=lambda i: fs[i])
        sim[:], fs[:] = [sim[i] for i in idx], [fs[i] for i in idx]
    def along(xbar, t):         # xbar + t (xbar - worst)
        return [(1 + t) * xbar[j] - t * sim[-1][j] for j in range(n)]
    order()
    for _ in range(maxiter):
        if (max(abs(sim[i][j] - sim[0][j]) for i in range(1, n + 1) for j in range(n)) <= xatol
                and max(abs(fs[0] - fs[i]) for i in range(1, n + 1)) <= fatol):
            break
        xbar = []
        for j in range(n):
            a = 0.0
            for i in range(n): a = a + sim[i][j]
            xbar.append(a / n)
        xr = along(xbar, 1.0)
        fxr = f(xr)
        shrink = False
        if fxr < fs[0]:
            xe = along(xbar, 2.0)
            fxe = f(xe)
            sim[-1], fs[-1] = (xe, fxe) if fxe < fxr else (xr, fxr)
        elif fxr < fs[-2]:
            sim[-1], fs[-1] = xr, fxr
        elif fxr < fs[-1]:
            xc = along(xbar, 0.5)
            fxc = f(xc)
            if fxc <= fxr: sim[-1], fs[-1] = xc, fxc
            else: shrink = True
        else:
            xcc = along(xbar, -0.5)
            fxcc = f(xcc)
            if fxcc < fs[-1]: sim[-1], fs[-1] = xcc, fxcc
            else: shrink = True
        if shrink:
            for i in range(1, n + 1):
                sim[i] = [sim[0][j] + 0.5 * (sim[i][j] - sim[0][j]) for j in range(n)]
                fs[i] = f(sim[i])
        order()
    return fs[0], sim[0]

def ilog2(x): return math.frexp(x)[1] - 1   # floor(log2(x)), exact

def clog2(x):                               # ceil(log2(x)), exact
    m, e = math.frexp(x)
    return e - 1 if m == 0.5 else e

# ---------------- exact helpers (Base/SplitCert.lean) ----------------

def rdown(x, P): return Fr((x.numerator * 2 ** P) // x.denominator, 2 ** P)
def rup(x, P): return Fr(-((-x.numerator * 2 ** P) // x.denominator), 2 ** P)

def sqUp(P, s, x):
    for _ in range(s):
        x = rup(x * x, P)
    return x

def expUp(u, s, P): return sqUp(P, s, rup(1 / (1 - u / 2 ** s), P))

def expLow(u, J, P):
    j, t, acc = 0, Fr(1), Fr(0)
    for _ in range(J):
        t, acc = rdown(t * u / (j + 1), P), acc + t
        j += 1
    return acc + t

ELOW = Fr(27182818283, 10 ** 10)

# ---------------- the parameter set ----------------
#
# Hash values of N_BYTES bytes: a digest has D = 8 n bits, budgets are in units of 2^D and the target is
# q / 2^(D - 1). The WOTS+C code has CHAINS = v chains of length CHAIN_LENGTH = w (v log2(w) >= D). VC is the chain
# bound v of the small-route checks (a codeword has at most v - 1 unit neighbours at one chain and v (v - 1) in all).
# LEAF is the one parameter of the key-generation cost: the hash calls of key generation per leaf of the tree
# (`Prefix.leafCost` of the scheme: 1 + v (w - 1) + 2 = 543 here, the one SHAKE256 call that derives the chain
# starts, read to n v bytes; the chain steps, the leaf hash and its tree node). It enters only the keygen
# credit K (kcredit) of the large route; the option --leaf N of every command sets it. The certificates of another
# LEAF are kernel-checked only where `Prefix.leafCost` of the scheme is that LEAF.

#
# The key (KEYS, set_key). A key is a hypertree of layers,
# top first, of total height H = TOTAL; the layers below
# the top one are never pruned, and a kept subtree of height b (KEPT) keeps 2^(b - (H - t)) of the 2^t leaves of the
# top layer, t = TOP, and everything below them: 2^b reachable instances of the 2^H, a fresh digest lands with
# probability 2^(b - H). The routes read the instances only through b and H (the Poisson table at N / 2^b, the
# per-index weight 2^-H, the scan signer's M = 2^(H - b)): which index bits are ground does not matter to them, the
# lower layers' WOTS+C keys being paid per query by the linear potential (the library's `Params` has every layer,
# `numLayers`, `lowerHeight`, and the checkers its `totalHeight` and `subtreeHeight`). What the layers change is the
# keygen credit K (kcredit): key generation builds the kept part of the top layer only.

KEYS = {
    # hash values of 18 bytes, WOTS+C of 36 chains of 16 (target sum 340), a hypertree 22 + 6 + 6 (H = 34), FORS of
    # 18 trees of height 9, one SHAKE256 call per WOTS+C key and per FORS tree: the automated users keep every instance (b = 34), the standard users 2^9
    # leaves of the top layer and everything below them (b = 21)
    'leanSphincs': dict(n=18, chains=36, clen=16, layers=(22, 6, 6), k=18, a=9, kept=(34, 21),
                  params=None, family='hyper18'),
}

def set_key(name):
    """Select the key every function below works at (the globals of the parameter set, the moment tables and the
    pinned tables)."""
    global KEY, N_BYTES, D, LEVEL, CHAINS, CHAIN_LENGTH, VC, LEAF, LAYERS, TOP, TOTAL, KQ, FK, FA
    global KEPT, P1, P2, LIMITS, ATTACK
    kd = KEYS[name]
    KEY = name
    N_BYTES = kd['n']
    D = 8 * N_BYTES
    LEVEL = D - 1
    CHAINS, CHAIN_LENGTH = kd['chains'], kd['clen']
    VC = CHAINS
    LEAF = 1 + CHAINS * (CHAIN_LENGTH - 1) + 2     # one SHAKE256 call gives the chain starts of a key
    assert CHAINS * int(math.log2(CHAIN_LENGTH)) >= D
    LAYERS = kd['layers']
    TOP, TOTAL = LAYERS[0], sum(LAYERS)
    assert all(l >= 5 for l in LAYERS[1:]) and all(l == LAYERS[-1] for l in LAYERS[1:]) and TOP >= LAYERS[-1]
    KQ = Fr(1, 2 ** TOTAL)
    FK, FA = kd['k'], kd['a']
    KEPT = kd['kept']
    assert KEPT[0] == TOTAL and all(TOTAL - TOP < b <= TOTAL for b in KEPT)
    P1, P2 = moment_tables(FA)
    LIMITS, ATTACK = PINNED[name]['limits'], PINNED[name]['attack']

def slackOf(D):
    """the exponent of the slack term (q + K + N) / 2^slackOf(D) of the checks (H0.slackOf, Checkers/Levels.lean)"""
    return min(D + 72, 254)

def topKept(b):
    """the height of the kept part of the top layer (`keptHeight topLayer`): b less the layers below the top one"""
    return b - (TOTAL - TOP)

def kcredit(b):
    """Key generation, in hash calls (`Prefix.keygenHashCost`): LEAF per leaf of the kept part of the top layer (its
    chain starts, its chains, its leaf hash and its tree node), 1 per level of the top layer above it (the node of
    the spine; the one key derivation from the seed, P and SK.prf, takes the place of the node that the kept part's
    root does not have) and, when there is such a level, the one SHAKE256 call that derives the surrogates. The
    layers below the top one are not built by key generation (the signer computes them)."""
    kt = topKept(b)
    assert 0 < kt <= TOP
    return LEAF * 2 ** kt + (TOP - kt) + (1 if kt < TOP else 0)
def betaWQ(qb): return Fr(2 * (2 ** D - qb) + 1, 2 ** (2 * D))

# ---------------- the moment tables ----------------

# The moment tables are the closed forms of the FORS moments (CoverBound/MomentBounds.lean), with the
# numerators over 2^128 the Lean kernel computes (p1N, p2N; CoverBound/MomentTable.lean reads no literal).

def cdiv(x, y):
    """ceil(x / y) for y > 0 (cdiv on ℕ, cdivZ on ℤ)"""
    return -((-x) // y)

def p1N(a, n):
    """the numerator of the bound of Ψ1(n) over 2^128 (p1N)"""
    A = 2 ** a
    return cdiv(2 ** 128 * (A ** n - (A - 1) ** n), A ** n)

def z2N(a, n):
    """the exact numerator of Ψ2(n) over A^(n+1) (z2N)"""
    A = 2 ** a
    return A ** (n + 1) - 2 * A * (A - 1) ** n + (A - 1) ** n + (A - 1) * (A - 2) ** n

def p2N(a, n):
    """the numerator of the bound of Ψ2(n) over 2^128 (p2N, an `Int.toNat`)"""
    return max(0, cdiv(2 ** 128 * z2N(a, n), (2 ** a) ** (n + 1)))

def moment_tabs(a):
    """P1tab, P2tab for trees of height a, n <= NMAX = 255 (CoverBound/MomentTable.lean)"""
    return ([Fr(p1N(a, n), 2 ** 128) for n in range(NMAX + 1)],
            [Fr(p2N(a, n), 2 ** 128) for n in range(NMAX + 1)])

NMAX = 255   # the moment tables cover n <= NMAX

_TABS = {}

def moment_tables(a):
    """moment_tabs(a), computed once per tree height"""
    if a not in _TABS:
        _TABS[a] = moment_tabs(a)
        assert all(len(x) == NMAX + 1 for x in _TABS[a])
    return _TABS[a]

def getD(lst, n): return lst[n] if 0 <= n < len(lst) else Fr(0)

# ---------------- the Poisson table (CoverBound/HTermCertificate.lean) ----------------

class PoisT:
    def __init__(self, m, P, J, pm):
        self.m, self.P, self.J, self.pm = m, P, J, pm
        self.mu = Fr(m, 2 ** 64)
        self.n1 = len(pm) - 2
        self.r = self.mu / (self.n1 + 2)
    def pb(self, n): return Fr(self.pm[n] if 0 <= n < len(self.pm) else 0, 2 ** self.P)

def scanMb(b): return 2 ** (TOTAL - b)
def lmaxB(b, q): return 65 * ((q + 64 * scanMb(b) - 1) // (64 * scanMb(b))) + 2 ** 15
def denB(b, q): return 2 ** D - (q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q))
def fair_ok(b, q): return q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** D
def rate_of(b, N, qtop): return Fr(N, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denB(b, qtop) * 2 ** b)

def denHB(b, q): return 2 ** D - (q // 2 + (scanMb(b) - 1) * lmaxB(b, q))
def fairH_ok(b, q): return q // 2 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** D
def rateH_of(b, N, qtop): return Fr(N + 1, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denHB(b, qtop) * 2 ** b)
def checkRateH(b, N, qtop, t): return fairH_ok(b, qtop) and rateH_of(b, N, qtop) <= t.mu

def fill_poisT(m, P, J, n1):
    """the table of rate m / 2^64 from its scalars (poisOf, Certificates/Build.lean, is given pm[0])"""
    x = Fr(2 ** P) / expLow(Fr(m, 2 ** 64), J, P)
    pm = [-((-x.numerator) // x.denominator)]
    for n in range(n1 + 1):
        d = (n + 1) * 2 ** 64
        pm.append((pm[-1] * m + (d - 1)) // d)
    return PoisT(m, P, J, pm)

def make_poisT(b, N, qtop, n1=150, P=220, heavy=False):
    assert fairH_ok(b, qtop) if heavy else fair_ok(b, qtop)
    num = (rateH_of(b, N, qtop) if heavy else rate_of(b, N, qtop)) * 2 ** 64
    m = -((-num.numerator) // num.denominator)
    J = int(float(Fr(m, 2 ** 64)) + 14 * math.sqrt(float(Fr(m, 2 ** 64))) + 60)
    return fill_poisT(m, P, J, n1)

def checkPT(t):
    if not len(t.pm) >= 2: return False
    if not Fr(2 ** t.P) <= t.pm[0] * expLow(t.mu, t.J, t.P): return False
    for n in range(len(t.pm) - 1):
        if not t.pm[n] * t.m <= t.pm[n + 1] * ((n + 1) * 2 ** 64): return False
    return t.r < 1

def checkRate(b, N, qtop, t):
    return fair_ok(b, qtop) and rate_of(b, N, qtop) <= t.mu

def checkLeaf(tab, J):
    if not len(tab) >= 2: return False
    if not tab[0] >= 0: return False
    for n in range(len(tab) - 1):
        if not tab[n] <= tab[n + 1]: return False
    for n in range(len(tab) - 2):
        if not 2 * tab[n + 1] <= tab[n] + tab[n + 2]: return False
    return tab[-1] - tab[-2] <= J

def tailSum(t, tab, J):
    r = t.r
    return sum((t.pb(n) * tab[n] for n in range(t.n1 + 1)), Fr(0)) + \
        t.pb(t.n1 + 1) * (tab[t.n1] / (1 - r) + J / (1 - r) ** 2)

def convexify(xs):
    h = [xs[0]]
    for n in range(1, len(xs)):
        if n == 1: h.append(max(xs[1], h[0]))
        else: h.append(max(xs[n], 2 * h[-1] - h[-2]))
    return h

# ---------------- options (CoverBound/HTermOption.lean) ----------------

class OptF:
    kind = 'F'

def gBound(o, n): return min(KQ * getD(P1, n) ** FK, KQ ** 2 * getD(P2, n) ** FK / (4 * o.c1))
def hBound(o, n): return min(o.eC - 1, o.th * KQ * getD(P1, n) ** FK + o.A2 * KQ ** 2 * getD(P2, n) ** FK)

def optB(b, t, o):
    return 2 ** b * o.Eg + sqUp(t.P, b, 1 + o.Ee) / (expLow(o.th * o.cthr, t.J, t.P) * ELOW * o.th)

def checkOptF(b, t, o):
    n1 = t.n1
    if not (0 < o.c1 and 0 < o.th and 0 <= o.cthr and o.th * o.c1 < 2 ** o.s): return False
    if not expUp(o.th * o.c1, o.s, t.P) <= o.eC: return False
    if not (o.eC - 1 - o.th * o.c1) / o.c1 ** 2 <= o.A2: return False
    if not (n1 <= NMAX and len(o.gt) == n1 + 1 and len(o.ht) == n1 + 1): return False
    if not (checkLeaf(o.gt, o.Jg) and checkLeaf(o.ht, o.Jh)): return False
    for n in range(n1 + 1):
        if not gBound(o, n) <= o.gt[n]: return False
        if not hBound(o, n) <= o.ht[n]: return False
    if not KQ <= o.gt[n1] + o.Jg: return False
    if not o.eC - 1 <= o.ht[n1] + o.Jh: return False
    if not tailSum(t, o.gt, o.Jg) <= o.Eg: return False
    if not tailSum(t, o.ht, o.Jh) <= o.Ee: return False
    if not optB(b, t, o) <= o.B: return False
    return 0 <= o.Eg and 0 <= o.Ee

PG = 64

def fill_opt(b, t, c1, th, s, cthr):
    """the option from its scalars (buildOptD, Certificates/BuildLevels.lean)"""
    o = OptF()
    o.c1, o.th, o.s, o.cthr = c1, th, s, cthr
    n1 = t.n1
    o.eC = expUp(th * c1, s, t.P)
    o.A2 = rup((o.eC - 1 - th * c1) / c1 ** 2, 2 * 127 + PG)
    gs = [gBound(o, n) for n in range(n1 + 1)]
    hs = [hBound(o, n) for n in range(n1 + 1)]
    o.gt = convexify([rup(x, D + 63) for x in gs])
    o.ht = convexify([rup(x, PG + 64) for x in hs])
    o.Jg = max(o.gt[-1] - o.gt[-2], KQ - o.gt[-1], Fr(0))
    o.Jh = max(o.ht[-1] - o.ht[-2], o.eC - 1 - o.ht[-1], Fr(0))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), D + 63 + 2 * b)
    o.Ee = rup(tailSum(t, o.ht, o.Jh), PG + 2 * b)
    o.B = rup(optB(b, t, o), D + 63)
    return o

class FModel:
    """float model in units 2^-(D - 1)"""
    def __init__(self, t):
        self.mu = float(t.mu)
        n1 = t.n1
        self.ps = [fexp(-self.mu + n * flog(self.mu) - flgamma(n + 1)) if n > 0 else fexp(-self.mu)
                   for n in range(n1 + 1)]
        self.m1 = [two(D - 1 - TOTAL) * fpowi(float(P1[n]), FK) for n in range(n1 + 1)]
        self.m2 = [two(2 * (D - 1 - TOTAL)) * fpowi(float(P2[n]), FK) for n in range(n1 + 1)]
    def H(self, L, c1, th, c):
        A = (fexp(th * c1) - 1 - th * c1) / (c1 * c1)
        eh = sum(p * min(a, b2 / (4 * c1)) for p, a, b2 in zip(self.ps, self.m1, self.m2))
        E = fexp(th * c1)
        ee = sum(p * min(E, 1 + th * a + A * b2) for p, a, b2 in zip(self.ps, self.m1, self.m2))
        v = L * flog(ee) - th * c - 1 - flog(th)
        return L * eh + fexp(min(v, 700))
    def best(self, L, c):
        """the grid minimum of H; the same floats as calling H at each grid point (best_slow), the sums over n
        vectorized across theta (fsum_like reproduces the builtin sum)"""
        import numpy as np
        if not hasattr(self, '_arr'):
            self._arr = [np.array(x) for x in (self.ps, self.m1, self.m2)]
        best = (1e300, None, None)
        for f in [0.3 + 0.05 * i for i in range(15)]:
            c1 = f * c
            ths = []
            for e in range(-32, 400, 2):
                th = fpow2(e / 16)
                if th * c1 > 600: break
                ths.append(th)
            if not ths: continue
            eh = sum(p * min(a, b2 / (4 * c1)) for p, a, b2 in zip(self.ps, self.m1, self.m2))
            E = [fexp(th * c1) for th in ths]
            A = np.array([(E[i] - 1 - th * c1) / (c1 * c1) for i, th in enumerate(ths)])
            E, TH = np.array(E), np.array(ths)
            ps, m1, m2 = self._arr
            ee = fsum_like(ps[n] * np.where(1 + TH * m1[n] + A * m2[n] < E, 1 + TH * m1[n] + A * m2[n], E)
                           for n in range(len(ps)))
            for th, eev in zip(ths, ee.tolist()):
                v = L * flog(eev) - th * c - 1 - flog(th)
                v = L * eh + fexp(min(v, 700))
                if v < best[0]: best = (v, c1, th)
        return best
    def best_slow(self, L, c):
        best = (1e300, None, None)
        for f in [0.3 + 0.05 * i for i in range(15)]:
            c1 = f * c
            for e in range(-32, 400, 2):
                th = fpow2(e / 16)
                if th * c1 > 600: break
                v = self.H(L, c1, th, c)
                if v < best[0]: best = (v, c1, th)
        return best

def dyadic_down(x, bits):
    e = ilog2(x) - bits
    return Fr(math.floor(math.ldexp(x, -e))) * Fr(2) ** e

def dyadic(x, bits=24):
    e = ilog2(x) - bits
    return Fr(round(math.ldexp(x, -e))) * Fr(2) ** e

def make_optF(b, t, fm, cthr):
    """an option of one Chernoff factor at the exact threshold cthr (absolute units)"""
    L = 2 ** b
    H, c1s, ths = fm.best(L, float(cthr * 2 ** (D - 1)))
    c1 = dyadic(c1s, 24) * Fr(1, 2 ** (D - 1))
    th = dyadic(ths, 24) * 2 ** (D - 1)
    u = float(th * c1)
    s = max(0, clog2(u + 1e-300) + 12)
    o = fill_opt(b, t, c1, th, s, cthr)
    o.seed = (c1s, ths)
    return o, H

# ---------------- the option of the split by big indices (CoverBound/HTermOptionJ.lean) ----------------

# An option OptJ: the cap c1, the Chernoff parameters th = [th_0, ..., th_m], the threshold cthr, s squarings, the
# big-index count nb (c2 = U(nb) = nb^k / 2^(H + a k) <= c1), the counts nx read through the class law with
# overflow T, and the bound B. Everything here mirrors the Lean definitions of HTermOptionJ.lean, in integers
# (checkOptJ evaluates them directly): the per-index tables are the support bound, the class law on nx and the
# moment tables elsewhere, made convex, and B = BJ is their bound rounded up.

M_TERMS = 2          # m: the terms j = 0..m of the split
TCL = 8              # T: the overflow of the class law
NX_LEN = 5           # nx = nb, ..., nb + NX_LEN - 1

def sqUpN(P, s, x):
    for _ in range(s):
        x = (x * x + (2 ** P - 1)) // 2 ** P
    return x

def expUpN(un, ud, s, P):
    d = 2 ** s * ud
    assert un < d
    return sqUpN(P, s, (2 ** P * d + (d - un - 1)) // (d - un))

def expQN(u, s, P):
    u = Fr(u)
    assert u >= 0
    return expUpN(u.numerator, u.denominator, s, P)

def expAtN(th, cap, E, Y, s, P):
    th, cap = Fr(th), Fr(cap)
    return expUpN(th.numerator * min(Y * cap.denominator, cap.numerator * 2 ** E), th.denominator * 2 ** E * cap.denominator, s, P)

def chooseF(n, r): return math.factorial(n) // (math.factorial(r) * math.factorial(n - r))

def descF(A, n):
    out = 1
    for i in range(n): out *= A - i
    return out

_LAWZ = {}

def lawZ(k, a, n, T):
    """the classes (w, v), v <= w < T, as (lawWt, lawY), and the overflow ((2^a)^(n k) - lawMass, lawY k n T 0)"""
    key = (k, a, n, T)
    if key not in _LAWZ:
        A = 2 ** a
        W0 = descF(A, n)
        W1 = n * (n - 1) // 2 * descF(A, n - 1)
        W2 = A ** n - W0 - W1
        assert W2 >= 0
        sts = []
        for w in range(T):
            for v in range(w + 1):
                wt = chooseF(k, w) * chooseF(w, v) * W0 ** (k - w) * W1 ** (w - v) * W2 ** v
                sts.append((wt, n ** (k - w) * (n - 1) ** (w - v) * (n - 2) ** v))
        mass = sum(wt for wt, _ in sts)
        over = A ** (n * k) - mass
        assert over >= 0
        _LAWZ[key] = (sts, (over, n ** (k - T) * (n - 1) ** T))
    return _LAWZ[key]

def lawSumN(k, a, n, T, f):
    sts, (over, Yo) = lawZ(k, a, n, T)
    return sum(wt * f(Y) for wt, Y in sts) + over * f(Yo)

class OptJ:
    kind = 'J'

def c2Q(nb): return Fr(nb ** FK, 2 ** (TOTAL + FA * FK))

def optJ_m(o): return len(o.th) - 1

def capQ(o, j): return c2Q(o.nb) if j < optJ_m(o) else o.c1

def tabJ(n1, f):
    return convexify([f(n) for n in range(n1 + 1)])

def leafJ(n1, tab, cap):
    return max(tab[n1] - tab[n1 - 1], cap - tab[n1], Fr(0))

def fill_optJ(b, t, c1, ths, s, cthr, nb, nx, T=TCL):
    """the option from its scalars, B = BJ (checkOptJ, CoverBound/HTermOptionJ.lean)"""
    H, k, a = TOTAL, FK, FA
    E = H + a * k
    o = OptJ()
    o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T = Fr(c1), [Fr(x) for x in ths], s, Fr(cthr), nb, list(nx), T
    m, n1, P = optJ_m(o), t.n1, t.P
    c1 = o.c1
    c1n, c1d = c1.numerator, c1.denominator
    def gEntry(n):
        if n ** k * c1d <= c1n * 2 ** E: return 0
        if n in o.nx:
            return cdiv(2 ** (D + 63) * lawSumN(k, a, n, T, lambda Y: max(0, Y * c1d - c1n * 2 ** E)), (2 ** a) ** (n * k) * (2 ** E * c1d))
        return min(cdiv(p1N(a, n) ** k * 2 ** (D + 63), 2 ** (H + 128 * k)),
                   cdiv(p2N(a, n) ** k * c1d * 2 ** (D + 63), 2 ** (2 * H + 128 * k) * 4 * c1n))
    def lawEN(n, th, cap):
        return cdiv(2 ** 128 * lawSumN(k, a, n, T, lambda Y: expAtN(th, cap, E, Y, s, P)), (2 ** a) ** (n * k) * 2 ** P)
    gk = tabJ(n1, gEntry)
    o.gt = [Fr(x, 2 ** (D + 63)) for x in gk]
    o.Jg = leafJ(n1, o.gt, Fr(1, 2 ** H))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), D + 63 + 2 * b)
    o.at, o.Ja, o.Ea, o.ht, o.Jh, o.Eh = [], [], [], [], [], []
    for j in range(m + 1):
        th, cap = o.th[j], capQ(o, j)
        eA = expQN(th * c1, s, P)
        eH = expQN(th * cap, s, P)
        eH1 = cdiv(2 ** 128 * (eH - 2 ** P), 2 ** P)
        def aEntry(n):
            if n <= o.nb: return 0
            if n in o.nx: return lawEN(n, th, c1)
            return cdiv(2 ** 128 * eA, 2 ** P)
        def hEntry(n):
            if j < m and o.nb < n: return eH1
            if n in o.nx: return max(0, lawEN(n, th, cap) - 2 ** 128)
            # the quadratic bound with the cap z = U(n) when it is below cap (y <= U(n) with n views): zQ, A2Jn
            z = c2Q(n) if 1 <= n and c2Q(n) < cap else cap
            A2n = rup((Fr(expQN(th * z, s, P), 2 ** P) - 1 - th * z) / z ** 2, 2 * 127 + 64)
            return min(eH1, cdiv((th.numerator * A2n.denominator * p1N(a, n) ** k * 2 ** H +
                                  A2n.numerator * th.denominator * p2N(a, n) ** k) * 2 ** 128,
                                 th.denominator * A2n.denominator * 2 ** (2 * H + 128 * k)))
        at = [Fr(x, 2 ** 128) for x in tabJ(n1, aEntry)]
        Ja = leafJ(n1, at, Fr(eA, 2 ** P))
        ht = [Fr(x, 2 ** 128) for x in tabJ(n1, hEntry)]
        Jh = leafJ(n1, ht, Fr(eH, 2 ** P) - 1)
        o.at.append(at); o.Ja.append(Ja); o.Ea.append(rup(tailSum(t, at, Ja), 64 + 2 * b))
        o.ht.append(ht); o.Jh.append(Jh); o.Eh.append(rup(tailSum(t, ht, Jh), 64 + 2 * b))
    o.B = rup(optBJ(b, t, o), D + 63)
    return o

def optBJ(b, t, o):
    """2^b Eg + sum_j C(2^b, j) Ea_j^j sqUp(1 + Eh_j) / (expLow(th_j cthr) e th_j)"""
    tot = 2 ** b * o.Eg
    for j in range(optJ_m(o) + 1):
        th = o.th[j]
        tot += Fr(descF(2 ** b, j) // math.factorial(j)) * o.Ea[j] ** j * sqUp(t.P, b, 1 + o.Eh[j]) / \
            (expLow(th * o.cthr, t.J, t.P) * ELOW * th)
    return tot

def okJ(b, t, o):
    H, k, a = TOTAL, FK, FA
    c1 = o.c1
    m = optJ_m(o)
    return (0 < c1 and len(o.th) >= 1 and all(0 < th and th * c1 < 2 ** o.s for th in o.th) and 0 <= o.cthr and
            1 <= o.nb and o.nb ** k * c1.denominator <= c1.numerator * 2 ** (H + a * k) and o.T <= k and
            all(2 <= n for n in o.nx) and 1 <= t.n1 <= NMAX and 0 <= o.gt[0] and
            all(0 <= o.at[j][0] and 0 <= o.ht[j][0] for j in range(m + 1)) and 0 <= o.Eg and
            all(0 <= o.Ea[j] and 0 <= o.Eh[j] for j in range(m + 1)))

def checkOptJ(b, t, o):
    again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
    return okJ(b, t, again) and optBJ(b, t, again) <= o.B

def Uq(n): return Fr(min(n, 2 ** FA) ** FK, 2 ** (TOTAL + FA * FK))

def class_law_f(k, a, n, T):
    """the class law in floats: [(y 2^H A^k / ..., P)] as (Y, P) with y = Y / 2^(H + a k)"""
    sts, (over, Yo) = lawZ(k, a, n, T)
    den = (2 ** a) ** (n * k)
    return [(Y, float(Fr(wt, den))) for wt, Y in sts] + [(Yo, float(Fr(over, den)))]

def conv_np(v):
    h = [v[0]]
    for i in range(1, len(v)):
        h.append(max(v[1], h[0]) if i == 1 else max(v[i], 2 * h[-1] - h[-2]))
    return h

def conv_fast(v):
    """np.array(conv_np(list(v))) for a float array v, bit for bit: the recurrence runs only from a point where the
    convex hull leaves v (found vectorized) until it rejoins v at two consecutive points"""
    import numpy as np
    v = np.asarray(v, dtype=float)
    n = len(v)
    if n < 2: return v
    viol = np.zeros(n, dtype=bool)
    viol[1] = v[0] > v[1]
    if n > 2: viol[2:] = 2 * v[1:-1] - v[:-2] > v[2:]
    idx = np.flatnonzero(viol)
    if len(idx) == 0: return v
    vl = v.tolist()
    h = list(vl)
    i = int(idx[0])
    while True:
        x = h[0] if i == 1 else 2 * h[i - 1] - h[i - 2]
        if x > vl[i]: h[i] = x
        i += 1
        if i >= n: break
        if h[i - 1] is vl[i - 1] and h[i - 2] is vl[i - 2]:      # back on v: the next point leaving it
            k = int(np.searchsorted(idx, i))
            if k == len(idx): break
            i = int(idx[k])
    return np.array(h)

def _sum_is_compensated():
    return sum([1.0, 1e100, 1.0, -1e100]) == 2.0

SUM_COMPENSATED = _sum_is_compensated()    # Python >= 3.12: the builtin sum of floats is Neumaier's

def fsum_like(terms):
    """the builtin sum (from the int 0) of a sequence of float arrays, elementwise and bit for bit"""
    import numpy as np
    it = iter(terms)
    f = 0.0 + next(it)
    if not SUM_COMPENSATED:
        for x in it: f = f + x
        return f
    c = np.zeros_like(f)
    for x in it:
        t = f + x
        c = c + np.where(np.abs(f) >= np.abs(x), (f - t) + x, (x - t) + f)
        f = t
    return np.where((c != 0) & np.isfinite(c), f + c, f)

class JModel:
    """float model of BJ in units 2^-(D - 1)"""
    def __init__(self, t, nb, nx):
        import numpy as np
        self.np = np
        H, k, a = TOTAL, FK, FA
        self.t, self.nb, self.nx = t, nb, [n for n in nx if n <= t.n1]
        mu = float(t.mu)
        ps = [fexp(-mu + n * flog(mu) - flgamma(n + 1)) for n in range(t.n1 + 1)]
        # the float model stops where the Poisson weights vanish (the tables are convexified from the left)
        n1 = max([n for n in range(t.n1 + 1) if ps[n] > 1e-60 * max(ps)] + [min(t.n1, nb + NX_LEN + 1)])
        self.ps = np.array(ps[:n1 + 1])
        sc = two(D - 1)
        self.m1 = np.array([sc * two(-H) * fpowi(float(P1[n]), k) for n in range(n1 + 1)])
        self.m2 = np.array([two(2 * (D - 1 - H)) * fpowi(float(P2[n]), k) for n in range(n1 + 1)])
        self.U = np.array([sc * float(Uq(n)) for n in range(n1 + 1)])
        scY = sc * two(-(H + a * k))
        self.laws = {}
        for n in self.nx:
            law = class_law_f(k, a, n, TCL)
            self.laws[n] = (np.array([scY * float(Y) for Y, _ in law]), np.array([p for _, p in law]))
        self.ns = np.arange(n1 + 1)
    def pmean(self, v):
        return float(self.np.sum(self.ps * conv_fast(v)))
    def B(self, L, c, c1, ths):
        np = self.np
        nb = self.nb
        c2 = self.U[nb]; m = len(ths) - 1
        if c1 < c2: return 1e300
        g = np.where(self.U <= c1, 0.0, np.minimum(self.m1, self.m2 / (4 * c1)))
        for n, (y, p) in self.laws.items():
            if self.U[n] > c1: g[n] = np.sum(p * np.maximum(y - c1, 0))
        tot = L * self.pmean(g)
        for j, th in enumerate(ths):
            cap = c1 if j == m else c2
            if th * c1 > 600: return 1e300
            eA, eH = fexp(th * c1), fexp(th * cap)
            capn = np.minimum(self.U, cap); capn = np.where(capn > 0, capn, cap)
            A2 = (fexp_np(th * capn) - 1 - th * capn) / (capn * capn)
            h = np.minimum(eH - 1, th * self.m1 + A2 * self.m2)
            if j < m: h = np.where(self.ns > nb, eH - 1, h)
            av = np.where(self.ns > nb, eA, 0.0)
            for n, (y, p) in self.laws.items():
                if not (j < m and n > nb): h[n] = np.sum(p * fexp_np(th * np.minimum(y, cap))) - 1
                if n > nb: av[n] = np.sum(p * fexp_np(th * np.minimum(y, c1)))
            Eh = self.pmean(h)
            Ea = self.pmean(av) if j > 0 else 1.0
            if Ea <= 0: return 1e300
            lt = flgamma(L + 1) - flgamma(j + 1) - flgamma(L - j + 1) + j * flog(Ea) + \
                L * flog1p(Eh) - th * c - 1 - flog(th)
            tot += fexp(min(lt, 700))
        return tot
    def best(self, L, c, seeds=()):
        """Nelder-Mead over (log c1, log th_0, ..., log th_m) from a few starts: three relative to the threshold c
        and the seeds (c1, th), absolute (one Chernoff factor: every th_j = th)"""
        np = self.np
        c2 = float(self.U[self.nb])
        def f(z):
            c1 = fexp(z[0]); ths = [fexp(x) for x in z[1:]]
            if c1 <= c2 * (1 + 1e-6): return 1e300
            return float(self.B(L, c, c1, ths))
        best = None
        starts = [flog_np(np.array(s0[:M_TERMS + 2]) * np.array([c / 2] + [2 / c] * (M_TERMS + 1)))
                  for s0 in ([1.77, 8.0, 2.6, 0.5], [1.6, 8.0, 3.0, 0.6], [1.9, 8.0, 2.3, 0.45])]
        starts += [flog_np(np.array([c1] + [th] * (M_TERMS + 1))) for c1, th in seeds]
        for x0 in starts:
            x0 = x0.tolist()
            x0[0] = max(x0[0], flog(c2 * 1.01 + 1e-300))
            r = nelder_mead(f, x0)
            if best is None or r[0] < best[0]: best = r
        val, z = best
        return val, fexp(z[0]), [fexp(x) for x in z[1:]]

def nb_of(c):
    """the largest count of views n with U(n) <= c (absolute units)"""
    n = 1
    while n + 1 <= 150 and Uq(n + 1) <= c: n += 1
    return n

_JM = {}

def make_optJ(b, t, cthr, seeds=()):
    """the best option of the split by big indices at the threshold cthr, None if none is found; seeds: float
    parameters (c1, th) of one Chernoff factor in units 2^-(D - 1), 2^(D - 1) (FModel.best)"""
    L = 2 ** b
    c = float(cthr * 2 ** (D - 1))
    best = None
    nb0 = nb_of(cthr)
    for nb in (nb0 - 1, nb0):
        if nb < 1 or Uq(nb) == 0: continue
        key = (id(t), nb)
        if key not in _JM:
            _JM[key] = JModel(t, nb, range(max(2, nb), nb + NX_LEN))
        jm = _JM[key]
        val, c1s, ths = jm.best(L, c, seeds)
        if not val < 1e299: continue
        c1 = dyadic(c1s, 24) * Fr(1, 2 ** (D - 1))
        while Uq(nb) > c1: c1 += Fr(1, 2 ** (D - 1)) * Fr(2) ** (ilog2(c1s) - 24)
        thq = [dyadic(x, 24) * 2 ** (D - 1) for x in ths]
        s = max(0, clog2(float(max(thq) * c1) + 1e-300) + 12)
        o = fill_optJ(b, t, c1, thq, s, cthr, nb, jm.nx)
        if okJ(b, t, o) and (best is None or o.B < best.B): best = o
    return best

USE_J = True         # also try the option of the split by big indices; the smaller bound is kept

def make_opt(b, t, fm, cthr):
    """the option of the smaller bound at the exact threshold cthr: one Chernoff factor (OptF) or the split by
    big indices (OptJ)"""
    o, H = make_optF(b, t, fm, cthr)
    if USE_J:
        oj = make_optJ(b, t, cthr, seeds=[o.seed])
        if oj is not None and oj.B < o.B:
            return oj, H
    return o, H

def checkOpt(b, t, o):
    return checkOptJ(b, t, o) if o.kind == 'J' else checkOptF(b, t, o)

# ---------------- the near certificate (CoverBound/NearOption.lean) ----------------

class OptN:
    pass

def nBound(n): return FK * KQ * getD(P1, n) ** (FK - 1)

def make_optN(b, t):
    """the near certificate of a table (buildOptND, Certificates/BuildLevels.lean)"""
    o = OptN()
    n1 = t.n1
    o.nt = convexify([rup(x, D + 63) for x in [nBound(n) for n in range(n1 + 1)]])
    o.Jn = max(o.nt[-1] - o.nt[-2], FK * KQ - o.nt[-1], Fr(0))
    o.En = rup(tailSum(t, o.nt, o.Jn), D + 63 + 2 * b)
    return o

def checkOptN(t, o):
    n1 = t.n1
    if not (n1 <= NMAX and len(o.nt) == n1 + 1 and checkLeaf(o.nt, o.Jn)): return False
    for n in range(n1 + 1):
        if not nBound(n) <= o.nt[n]: return False
    if not FK * KQ <= o.nt[n1] + o.Jn: return False
    return tailSum(t, o.nt, o.Jn) <= o.En

# ---------------- the small route (SmallBudget/Closing.lean) ----------------

def nearJ(qh, cN):
    """the cut J of the capped near forecasts: the first J with J cN >= 1 (at most qh), where the bound
    qh - J + cN J (J - 1) / 2 of sum_{j < qh} min(1, j cN) is least"""
    if cN <= 0: return qh
    return min(qh, -((-cN.denominator) // cN.numerator))

def contactC(b, cN):
    """the per-level increment of the capped contact risk: the near H-term cN and the creation rate of the scan signer
    (2 M - 1) / (M 2^D), M = 2^(H - b), which bounds the coin risk of a contact, and 2^-D, the chance per remaining
    query of a later contact related to it (the pair term, paid inside the capped coefficient)"""
    return cN + Fr(2 * scanMb(b) - 1, scanMb(b) * 2 ** D) + Fr(1, 2 ** D)

def nearCap(qh, J, cN):
    """`nearCapD`: the per-query near forecast at the right end qh, (qh - J + cN J (J - 1) / 2) / qh, a bound of
    (1 / y) sum_{j < y} min(1, j cN) for every budget y <= qh"""
    return (Fr(qh) - J + cN * J * (J - 1) / 2) / qh

def checkSmallF(b, N, qh, rho, cthr, B, cN, J):
    x = Fr(qh, 2 ** D)
    rate = Fr(N, 2 ** b * 2 ** FA)
    conds = [Fr(3, 2) <= rho, rho <= 2, 1 + VC * (VC - 1) * (2 - rho) * x <= rho, 1 + (VC + 2) * x <= rho, VC * x <= 1,
             qh <= 2 ** (D - 1), N <= 2 ** (slackOf(D) - D - 2), cthr <= rho / 2 ** D, 0 <= B, 0 <= cN, 1 <= qh, J <= qh,
             rate <= rho - 1]
    if not all(conds): return False
    return small_lhs(b, N, qh, rho, B, cN, J) <= 2

def small_lhs(b, N, qh, rho, B, cN, J):
    x = Fr(qh, 2 ** D)
    rate = Fr(N, 2 ** b * 2 ** FA)
    return rho + 2 ** D * B + (2 - rho + rate) * nearCap(qh, J, contactC(b, cN)) + Fr(1, 2 ** 60)

def choose_rho(qh):
    x = Fr(qh, 2 ** D)
    xf = float(x)
    r = max(1.5, 2 - 1 / (1 + VC * (VC - 1) * xf), 1 + (VC + 2) * xf)
    rho = Fr(math.ceil(r * 2 ** 40), 2 ** 40)
    while not (1 + VC * (VC - 1) * (2 - rho) * x <= rho and 1 + (VC + 2) * x <= rho and Fr(3, 2) <= rho):
        rho += Fr(1, 2 ** 40)
    return rho

# ---------------- the large route (LargeBudget/Covers.lean) ----------------

def entry_ok(b, N, o, qa, qb):
    if not (2 * qb <= 2 ** D): return False
    if not (o.cthr <= betaWQ(qb)): return False
    lhs = qb * o.B + Fr(qb + kcredit(b) + N, 2 ** slackOf(D))
    rhs = Fr(qa, 2 ** D) ** 2 + Fr(kcredit(b), 2 ** (D - 1))
    return lhs <= rhs

GRID = 64
# Near the top of the large route (x > 2^FINE_FROM) the threshold of an entry is taken on the finer grid 1/FINE in
# log2 x: there the baseline 2 (1 - x) falls to one unit and the coarse grid's rounding of x up to the next 1/64
# (threshold 1 unit for every x in (2^(-1 - 1/64), 1/2)) stalls the chain of the full key (b = H) below the top.
# A key counts in units of 1/FINE (a multiple of FINE / GRID below 2^FINE_FROM, the coarse grid as before); the
# checker asks only cthr <= betaWQ(qb) of every entry.
FINE, FINE_FROM = 4096, -1.25

class Builder:
    def __init__(self, b, N, t, fm):
        self.b, self.N, self.t, self.fm = b, N, t, fm
        self.opts = {}
    def opt_for(self, key):
        if key not in self.opts:
            xg = fpow2(key / FINE)
            # the threshold betaWQ(qb) >= 2^-(D - 1) (1 - qb/2^D) > 2^-(D - 1) (1 - xg) for every qb <= xg 2^D
            cthr = dyadic_down((1 - xg) * (1 - 1e-9), 40) * Fr(1, 2 ** (D - 1))
            o, _ = make_opt(self.b, self.t, self.fm, cthr)
            self.opts[key] = o
        return self.opts[key]
    def key_of(self, qb):
        l = flog2(qb / two(D))
        if l > FINE_FROM: return math.ceil(l * FINE)
        return math.ceil(l * GRID) * (FINE // GRID)
    def ok(self, qa, qb):
        if 2 * qb > 2 ** D: return None
        k = self.key_of(qb)
        return k if entry_ok(self.b, self.N, self.opt_for(k), qa, qb) else None
    def build(self, qstart, TOP=None, maxint=4000):
        if TOP is None: TOP = 2 ** (D - 1)
        qa = qstart
        out = []
        while True:
            if len(out) >= maxint: return None
            if self.ok(qa, qa) is None: return None
            k = self.ok(qa, TOP)
            if k is not None:
                out.append((qa, TOP, k))
                return out
            def qb_of(i): return min(TOP, int(qa * fpow2(i / 256.0)))
            lo, i = 0, 1
            while qb_of(i) < TOP and self.ok(qa, qb_of(i)) is not None:
                lo = i
                i *= 2
            hi = i
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if self.ok(qa, qb_of(mid)) is not None: lo = mid
                else: hi = mid
            qb = qb_of(lo)
            if lo == 0:
                a, z = qa, qb_of(1)
                while z - a > 1:
                    mm = (a + z) // 2
                    if self.ok(qa, mm) is not None: a = mm
                    else: z = mm
                qb = a
            k = self.ok(qa, qb)
            if k is None: return None
            out.append((qa, qb, k))
            qa = qb + 1

def chainF(b, N, qtop, opts, last, entries):
    for (qa, qb, j) in entries:
        if not (qa <= last): return False
        if not (j < len(opts) and entry_ok(b, N, opts[j], qa, qb)): return False
        last = qb + 1
    return qtop < last

def segments(b, qh):
    """budget ranges of the covers: each has its own table (rate fixed by its top)"""
    top = 2 ** (D - 1) - 1 - kcredit(b)
    if b == TOTAL:
        return [2 ** (D - 1)]
    qlight = (64 * 2 ** D - 2 ** (D - 68)) // 257
    return [q for q in (2 ** (D - 4), qlight) if q > qh]

# ---------------- one kept subtree ----------------

def small_route(b, N, lx, verbose=True):
    """the small route at qh = floor(2^(D + lx)): its table, rate, option and near certificate, None if
    checkSmallF fails"""
    qh = int(fpow2(D + lx))
    t = make_poisT(b, N, qh)
    assert checkPT(t) and checkRate(b, N, qh, t)
    fm = FModel(t)
    rho = choose_rho(qh)
    cthr = rho / 2 ** D
    o, _ = make_opt(b, t, fm, cthr)
    assert checkOpt(b, t, o)
    on = make_optN(b, t)
    assert checkOptN(t, on)
    cN = 2 ** b * on.En
    J = nearJ(qh, contactC(b, cN))
    lhs = small_lhs(b, N, qh, rho, o.B, cN, J)
    ok_small = checkSmallF(b, N, qh, rho, o.cthr, o.B, cN, J)
    if verbose:
        print('b %d N %d lx %s: rho %.6f 2^%dB %.5f small lhs %.6f %s' % (b, N, lx, float(rho), D, float(2 ** D * o.B),
              float(lhs), 'OK' if ok_small else 'FAIL'), flush=True)
    if not ok_small:
        return None
    return dict(qh=qh, rho=rho, t=t, o=o, on=on, J=J)

# ---------------- the small route at graded rates (SmallBudget/ClosingLD.lean, `checkSmallLD`) ----------------
#
# The level y (the unit of budget met with y + 1 units left) is charged its own rate rho_y: the segments
# [(top_1, r_0), ..., (qh, r_{K-1})] give the rate r_k to the levels [top_k, top_{k+1}). An event that arms the
# linear potential costs the rates of the remaining levels, sum_{j < y} (2 - rho_j), so the late levels can be
# charged little (rho_y -> 3/2), and there the contact weight kappa_y = 2 - rho_y + top_y / 2^D + N rate is large while
# the near forecast min(1, y c) of a contact made with y units left is small. The first rate is the baseline of
# the cover potential (its option is built at cthr = r_0 / 2^D). Everything below mirrors Checkers/Levels.lean.

GRADED = True              # the small route at graded rates (checkSmallLD) in place of checkSmallF
SEG_K = 1024               # segments, geometric from qh 2^-SEG_SPAN to qh
SEG_SPAN = 16
SEG_P = 40                 # rates rounded up to multiples of 2^-SEG_P
SEG_FLOORS = (Fr(3, 2), Fr(8, 5), Fr(17, 10), Fr(9, 5))   # candidate first rates (cover baselines)

def sumIco(a, b):
    """sum_{a <= j < b} j (sumIco)"""
    return max(0, (b * (b - 1)) // 2 - (a * (a - 1)) // 2)

def segsOKD(Nr, lo, W, prev, segs):
    V = VC * (VC - 1)
    for top, r in segs:
        W2 = W + Fr(max(0, top - lo)) * (2 - r) / 2 ** D
        if not (lo < top and prev <= r and r <= 2 and 1 + V * W2 <= r and
                1 + (VC + 2) * Fr(top, 2 ** D) <= r and 2 - r + Nr <= 1):
            return False
        lo, W, prev = top, W2, r
    return True

def segsLast(lo, segs):
    return segs[-1][0] if segs else lo

def segsSumD(Nr, PB, c, J, lo, segs):
    tot = Fr(0)
    for top, r in segs:
        e = min(max(J, lo), top)
        tot += Fr(max(0, top - lo)) * (r + PB) + (2 - r + Nr) * (c * sumIco(lo, e) + max(0, top - e))
        lo = top
    return tot

def checkSmallL(b, N, qh, segs, cthr, B, cN, J):
    """checkSmallLD (Checkers/Levels.lean)"""
    if not segs: return False
    r0 = segs[0][1]
    Nr = Fr(N, 2 ** b * 2 ** FA)
    c = contactC(b, cN)
    return (Fr(3, 2) <= r0 and segsOKD(Nr, 0, Fr(0), r0, segs) and segsLast(0, segs) == qh and
            VC * Fr(qh, 2 ** D) <= 1 and qh <= 2 ** (D - 1) and N <= 2 ** (slackOf(D) - D - 2) and
            cthr <= r0 / 2 ** D and 0 <= B and 0 <= cN and 1 <= qh and 1 <= J and J <= qh and
            (J - 1) * c <= 1 and segsSumD(Nr, 2 ** D * B, c, J, 0, segs) + Fr(qh, 2 ** 60) <= 2 * qh)

def small_lhsL(b, N, qh, segs, B, cN, J):
    """the mean cost of the levels below qh (at most 2 when the check passes)"""
    Nr = Fr(N, 2 ** b * 2 ** FA)
    return (segsSumD(Nr, 2 ** D * B, contactC(b, cN), J, 0, segs) + Fr(qh, 2 ** 60)) / qh

def make_segs(b, N, qh, floor):
    """the segments: geometric tops, each rate the least that meets its segment's conditions (rounded up)"""
    V = VC * (VC - 1)
    nu = Fr(1, 2 ** D)
    Nr = Fr(N, 2 ** b * 2 ** FA)
    tops = sorted(set([max(1, int(qh * fpow2(-SEG_SPAN * (SEG_K - 1 - i) / (SEG_K - 1)))) for i in range(SEG_K)] +
                      [qh]))
    tops = [x for x in tops if x <= qh]
    segs, W, lo, prev = [], Fr(0), 0, floor
    for top in tops:
        if top <= lo: continue
        n = top - lo
        r1 = (1 + V * W + 2 * V * n * nu) / (1 + V * n * nu)
        r = max(floor, prev, r1, 1 + (VC + 2) * top * nu, 1 + Nr)
        r = Fr(-((-r.numerator * 2 ** SEG_P) // r.denominator), 2 ** SEG_P)
        if r > 2: return None
        segs.append((top, r))
        W += n * nu * (2 - r)
        lo, prev = top, r
    return segs

def small_route_L(b, N, lx, verbose=True):
    """the small route at graded rates at qh = floor(2^(D + lx)): the best first rate of SEG_FLOORS, None if
    checkSmallL fails at all of them"""
    qh = int(fpow2(D + lx))
    t = make_poisT(b, N, qh)
    assert checkPT(t) and checkRate(b, N, qh, t)
    fm = FModel(t)
    on = make_optN(b, t)
    assert checkOptN(t, on)
    cN = 2 ** b * on.En
    J = nearJ(qh, contactC(b, cN))
    best = None
    for floor in SEG_FLOORS:
        segs = make_segs(b, N, qh, floor)
        if segs is None: continue
        o, _ = make_opt(b, t, fm, floor / 2 ** D)
        assert checkOpt(b, t, o)
        lhs = small_lhsL(b, N, qh, segs, o.B, cN, J)
        if best is None or lhs < best[0]:
            best = (lhs, segs, o)
    if best is None:
        return None
    lhs, segs, o = best
    ok = checkSmallL(b, N, qh, segs, o.cthr, o.B, cN, J)
    if verbose:
        print('b %d N %d lx %s: graded, rate0 %.4f, %d segments, 2^%dB %.5f, mean cost %.6f %s' % (
            b, N, lx, float(segs[0][1]), len(segs), D, float(2 ** D * o.B), float(lhs), 'OK' if ok else 'FAIL'),
            flush=True)
    if not ok:
        return None
    return dict(qh=qh, segs=segs, t=t, o=o, on=on, J=J)


def cover_segs(b, qh, qstart):
    """the segments (qtop, heavy, qstart) of the large route from qstart: each starts where the previous one stops,
    so that they can be built independently (large_covers, regen)"""
    out = []
    for qtop, hv in [(qtop, False) for qtop in segments(b, qh)] + ([] if b == TOTAL else [(2 ** (D - 1), True)]):
        out.append((qtop, hv, qstart))
        qstart = qtop + 1
    return out

def cover_segment(b, N, qtop, hv, qstart, verbose=True):
    """the cover of the budgets [qstart, qtop] (heavy: one heavy message), None if it fails"""
    tc = make_poisT(b, N, qtop, heavy=hv)
    assert checkPT(tc) and (checkRateH(b, N, qtop, tc) if hv else checkRate(b, N, qtop, tc))
    B = Builder(b, N, tc, FModel(tc))
    raw = B.build(qstart, TOP=qtop)
    if raw is None:
        if verbose: print('  large route FAIL in [2^%.3f, 2^%.3f]' % (math.log2(qstart), math.log2(qtop)), flush=True)
        return None
    keys = sorted(set(k for (_, _, k) in raw))
    idx = {k: i for i, k in enumerate(keys)}
    opts = [B.opts[k] for k in keys]
    entries = [(qa, qb, idx[k]) for (qa, qb, k) in raw]
    assert all(checkOpt(b, tc, oo) for oo in opts)
    assert chainF(b, N, qtop, opts, qstart, entries)
    if verbose: print('  cover up to 2^%.4f OK: %d entries, %d options' % (math.log2(qtop), len(entries), len(opts)), flush=True)
    return dict(qtop=qtop, qstart=qstart, t=tc, opts=opts, entries=entries)

def assemble_covers(b, segs, results):
    """(covers, heavy, complete) from the segments and their covers, None if one failed"""
    covers, heavy, qstart = [], [], None
    for (qtop, hv, _), cv in zip(segs, results):
        if cv is None: return None
        (heavy if hv else covers).append(cv)
        qstart = qtop + 1
    return covers, heavy, 2 ** (D - 1) <= qstart + kcredit(b)

def large_covers(b, N, qh, qstart, verbose=True):
    """the large route's covers of every budget from qstart (segments above qh), None if a cover fails"""
    segs = cover_segs(b, qh, qstart)
    results = []
    for qtop, hv, qs in segs:
        cv = cover_segment(b, N, qtop, hv, qs, verbose)
        if cv is None: return None
        results.append(cv)
    covers, heavy, complete = assemble_covers(b, segs, results)
    qstart = segs[-1][0] + 1
    if verbose and not complete:
        print('  covers stop at 2^%.4f: the heavy range is not certified' % math.log2(qstart - 1), flush=True)
    return covers, heavy, complete

def certify(b, N, lx, verbose=True):
    s = small_route_L(b, N, lx, verbose) if GRADED else small_route(b, N, lx, verbose)
    if s is None:
        return None
    r = large_covers(b, N, s['qh'], s['qh'] + 1, verbose)
    if r is None:
        return None
    covers, heavy, complete = r
    return dict(K=kcredit(b), b=b, N=N, lx=lx, qh=s['qh'], rho=s.get('rho'), segs=s.get('segs'), t=s['t'], o=s['o'],
                on=s['on'], J=s['J'], covers=covers, heavy=heavy, complete=complete)

# ---------------- Lean output ----------------

def q(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)

# The Lean file stores only the scalars of a table, an option and a near certificate: `poisOf` (Certificates/Build.lean),
# `buildOptD` and `buildOptND` (Certificates/BuildLevels.lean) rebuild the lists, as fill_poisT, fill_opt and make_optN
# do here. The checkers and the builders take the digest size (`checkRateD 144`, `buildOptD 144`, ...:
# Checkers/Levels.lean), the small-route checks also the chain bound (`checkSmallLD 144 36`).

OPT_FIELDS = ('c1', 'th', 'cthr', 's', 'eC', 'A2', 'gt', 'Jg', 'ht', 'Jh', 'Eg', 'Ee', 'B')

def lean_opt(b, tab, t, o):
    if o.kind == 'J':
        again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
        assert okJ(b, t, again) and again.B == o.B, 'the scalars do not give the bound'
        return '.J ⟨%s,\n    [%s],\n    %s, %d, %d, [%s], %d,\n    %s⟩' % (
            q(o.c1), ', '.join(q(x) for x in o.th), q(o.cthr), o.s, o.nb, ', '.join(str(n) for n in o.nx), o.T, q(o.B))
    again = fill_opt(b, t, o.c1, o.th, o.s, o.cthr)
    assert all(getattr(again, f) == getattr(o, f) for f in OPT_FIELDS), 'the scalars do not rebuild the option'
    return '.F (buildOptD %d %d %d %d %d %s\n    (%s) %s %d\n    (%s))' % (D, TOTAL, b, FK, FA, tab, q(o.c1), q(o.th), o.s, q(o.cthr))

def lean_opt_proof(o):
    """the proof of the check of an option: by construction (OptF) or evaluated (OptJ)"""
    return 'by decide +kernel' if o.kind == 'J' else None

def lean_optN(b, tab, t, on):
    again = make_optN(b, t)
    assert (again.nt, again.Jn, again.En) == (on.nt, on.Jn, on.En), 'the table does not rebuild the near certificate'
    return 'buildOptND %d %d %d %d %d %s' % (D, TOTAL, b, FK, FA, tab)

def lean_tab(t):
    again = fill_poisT(t.m, t.P, t.J, t.n1)
    assert (again.m, again.P, again.J, again.pm) == (t.m, t.P, t.J, t.pm), 'the scalars do not rebuild the table'
    return 'poisOf %d %d %d %d\n    %d' % (t.m, t.P, t.J, t.n1, t.pm[0])

def upper1(s): return s[:1].upper() + s[1:]

def tag_of(c):
    """the tag of a kept subtree in the Lean names and the module paths: `h34_b34`, `h34_b21`"""
    return 'h%d_b%d' % (TOTAL, c['b'])

def describe(c):
    if len(LAYERS) > 1:
        if c['b'] == TOTAL:
            return 'every instance kept, %s signatures' % format(c['N'], ',')
        return 'kept subtree of height %d (2^%d of the 2^%d leaves of the top layer), %s signatures' % (
            c['b'], topKept(c['b']), TOP, format(c['N'], ','))
    if c['b'] == TOTAL:
        return 'full key, %s signatures' % format(c['N'], ',')
    return 'kept subtree of height %d, %s signatures' % (c['b'], format(c['N'], ','))

HEADER = '''import leanSphincs.Proof.Certificates.BuildLevels

/-! Certificates for the FORS lifetimes at %(level)d bits: total height %(h)d%(shape)s, FORS with %(k)d trees of height %(a)d
(hash values of %(n)d bytes: digests of %(D)d bits; WOTS+C of %(v)d chains of length %(w)d: key generation makes
%(leaf)d hash calls per leaf, which the keygen credit `K` of the cover chains counts; generated by
`scripts/certificates.py`, checked by the kernel with `decide +kernel`, exact rational
arithmetic, no `native_decide`). The checkers are those of `Checkers/Levels.lean` at `D = %(D)d` (and the chain
bound `v = %(v)d` in the small route). For each kept subtree: a Poisson table, the small-route option at
baseline `ρ / 2^%(D)d`, the near certificate and `checkSmallFD` at `qh ≈ 2^(%(D)d + lx)`, and a cover of
every larger budget up to `2^%(D1)d` at the survival-weighted baseline. The tables, the options and the
near certificates are rebuilt from their scalars (`poisOf`, `buildOptD`, `buildOptND`) and pass their
checkers by construction (`checkPT_poisOf`, `checkOptBD_build`, `checkOptN_buildD`, `BuildLevels.lean`); an option
of the split by big indices (`.J`) stores its scalars and its bound and is checked directly (`checkOptJD`);
a cover is checked from its options and its table (`checkCoverWD_of_pt`). -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false
'''

def shape_words():
    """the layers of a hypertree in the headers (nothing for one layer)"""
    if len(LAYERS) == 1:
        return ''
    return (' (a hypertree of layers %s, top first; a kept subtree of height `b` keeps `2^(b - %d)` leaves\nof the '
            'top layer and every layer below them)' % (' + '.join(map(str, LAYERS)), TOTAL - TOP))

def words(**kw):
    """the words of a header"""
    return dict(level=LEVEL, n=N_BYTES, D=D, D1=D - 1, v=CHAINS, w=CHAIN_LENGTH, leaf=LEAF, h=TOTAL, k=FK, a=FA,
                shape=shape_words(), **kw)

def cover_def(name, qtop, tab, opts, entries):
    ents = ',\n    '.join('(%d, %d, %d)' % e for e in entries)
    return 'def %s : CoverW where\n  qtop := %d\n  tab := %s\n  opts := [%s]\n  entries := [\n    %s]\n' % (
        name, qtop, tab, ', '.join(opts), ents)

def emit(certs, path):
    """The certificates of the kept subtrees (c['cover_names']: the names of the covers, for Lifetimes.lean)."""
    out = [HEADER % words()]
    for c in certs:
        emit_one(out, c)
    out.append('end leanSphincs.Security.H0\n')
    write_layout(path, '\n'.join(out))

def emit_one(out, c):
    """Append the certificate of one kept subtree to out."""
    b, N, K, H, k, a = c['b'], c['N'], c['K'], TOTAL, FK, FA
    tag = tag_of(c)
    out.append('/-- Poisson table of the small route, %s. -/' % describe(c))
    out.append('def tab_%s : PoisT := %s\n' % (tag, lean_tab(c['t'])))
    out.append('theorem tab_%s_ok : checkPT tab_%s = true := checkPT_poisOf (by decide +kernel)\n' % (tag, tag))
    out.append('theorem rate_%s_ok : checkRateD %d %d %d %d %d tab_%s = true := by decide +kernel\n'
               % (tag, D, H, b, N, c['qh'], tag))
    out.append('/-- The small-route option at baseline `ρ / 2^%d`. -/' % D)
    out.append('def small_%s : Opt := %s\n' % (tag, lean_opt(b, 'tab_' + tag, c['t'], c['o'])))
    out.append('theorem small_%s_ok : checkOptD %d %d %d %d %d tab_%s small_%s = true :=\n    %s\n'
               % (tag, D, H, b, k, a, tag, tag, lean_opt_proof(c['o']) or 'checkOptF_buildD (by decide +kernel)'))
    on = c['on']
    out.append('/-- The near certificate. -/')
    out.append('def near_%s : OptN := %s\n' % (tag, lean_optN(b, 'tab_' + tag, c['t'], on)))
    out.append('theorem near_%s_ok : checkOptN %d %d %d tab_%s near_%s = true :=\n    checkOptN_buildD (by decide +kernel)\n'
               % (tag, H, k, a, tag, tag))
    out.append('/-- The cut of the capped near forecasts. -/')
    out.append('def cut_%s : ℕ := %d\n' % (tag, c['J']))
    if c.get('segs') is not None:
        out.append('/-- The segments of the graded rates: `(top, ρ)`, the levels below `top` and above the previous top. -/')
        out.append('def segs_%s : List (ℕ × ℚ) := [\n    %s]\n' % (tag, ',\n    '.join('(%d, %s)' % (tp, q(r)) for tp, r in c['segs'])))
        out.append('theorem check_%s_ok : ForsPotential.checkSmallLD %d %d %d %d %d %d %d segs_%s small_%s.cthr small_%s.B\n'
                   '    (2 ^ %d * near_%s.En) cut_%s = true := by decide +kernel\n'
                   % (tag, D, VC, H, b, a, N, c['qh'], tag, tag, tag, b, tag, tag))
    else:
        out.append('/-- The plain rate `ρ`. -/')
        out.append('def rho_%s : ℚ := %s\n' % (tag, q(c['rho'])))
        out.append('theorem check_%s_ok : ForsPotential.checkSmallFD %d %d %d %d %d %d %d rho_%s small_%s.cthr small_%s.B\n'
                   '    (2 ^ %d * near_%s.En) cut_%s = true := by decide +kernel\n'
                   % (tag, D, VC, H, b, a, N, c['qh'], tag, tag, tag, b, tag, tag))
    names = {'': [], 'h': []}
    for kind, lst, chk, of in (('', c['covers'], 'checkCoverWD', 'checkCoverWD_of_pt'),
                               ('h', c['heavy'], 'checkCoverHD', 'checkCoverHD_of_pt')):
        for ci, cv in enumerate(lst):
            own = 'cover%s_%s_%d' % (kind, tag, ci)
            out.append('/-- Poisson table of %scover %d (budgets up to %d). -/' % ('heavy ' if kind else '', ci, cv['qtop']))
            out.append('def tabc%s_%s_%d : PoisT := %s\n' % (kind, tag, ci, lean_tab(cv['t'])))
            out.append('theorem tabc%s_%s_%d_ok : checkPT tabc%s_%s_%d = true := checkPT_poisOf (by decide +kernel)\n'
                       % (kind, tag, ci, kind, tag, ci))
            for oi, o in enumerate(cv['opts']):
                out.append('/-- Option %d of %scover %d. -/' % (oi, 'heavy ' if kind else '', ci))
                name, tabn = 'large%s_%s_%d_%d' % (kind, tag, ci, oi), 'tabc%s_%s_%d' % (kind, tag, ci)
                out.append('def %s : Opt := %s\n' % (name, lean_opt(b, tabn, cv['t'], o)))
                out.append('/-- Its threshold and its bound. -/')
                out.append('def %s_cB : ℚ × ℚ :=\n    (%s,\n     %s)\n' % (name, q(o.cthr), q(o.B)))
                out.append('theorem %s_ok : checkOptBD %d %d %d %d %d %s %s %s_cB = true :=\n    %s\n'
                           % (name, D, H, b, k, a, tabn, name, name,
                              lean_opt_proof(o) or 'checkOptBD_build (by decide +kernel)'))
            onames = ['large%s_%s_%d_%d' % (kind, tag, ci, oi) for oi in range(len(cv['opts']))]
            out.append('/-- %s %d: every budget from %d to %d. -/' % (
                'Heavy cover (one heavy message, one spare slot)' if kind else 'Cover', ci, cv['qstart'], cv['qtop']))
            out.append(cover_def(own, cv['qtop'], 'tabc%s_%s_%d' % (kind, tag, ci), onames, cv['entries']))
            names[kind].append(own)
            out.append('theorem %s_ok : %s %d %d %d %d %d %d %d %d %s = true :='
                       % (own, chk, D, H, b, k, a, K, N, cv['qstart'], own))
            out.append('  %s [%s]\n    (%s)\n    tabc%s_%s_%d_ok\n    (by decide +kernel)\n' %
                       (of, ', '.join(n + '_cB' for n in onames),
                        ' <| '.join(['.cons %s_ok' % n for n in onames] + ['.nil']), kind, tag, ci))
    assert c['complete'], tag
    c['cover_names'] = names
    out.append('/-- The covers reach every budget below `2^%d`. -/' % (D - 1))
    out.append('theorem covers_%s_ok : ForsPotential.checkCoversHD %d %d %d %d %d %d %d %d [%s] [%s] = true := by'
               % (tag, D, H, b, k, a, K, N, c['qh'] + 1, ', '.join(names['']), ', '.join(names['h'])))
    lems = ', '.join(['cover_%s_%d_ok' % (tag, ci) for ci in range(len(c['covers']))] +
                     ['coverh_%s_%d_ok' % (tag, ci) for ci in range(len(c['heavy']))])
    out.append('  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]')
    out.append('  exact ⟨%s, by decide +kernel⟩\n' % lems)

# ---------------- Module layout ----------------
# The certificates are written as many small modules, so that the kernel checks build in parallel and start as soon
# as the checkers are built (`leanSphincs/Proof/Checkers/*.lean`, through `Certificates/BuildLevels.lean`), not after the proofs.
# `H34.lean` is the text of `emit` (its header and its declarations) cut into modules by name: for a kept subtree
# with tag T (`h34_b34`, `h34_b21`: tag_of), in `H34/<T'>/` (T' = `B34`, `B21`):
#   * Data.lean: every definition (tables, options and their thresholds and bounds, near certificates, rates,
#     covers), no check;
#   * Small.lean: the checks of the tables and of the small route (`tab*_ok`, `rate_ok`, `small_ok`, `near_ok`,
#     `check_ok`);
#   * Checks<i>.lean: the checks of the cover options (`large*_ok`), cut where the estimated kernel time of a
#     module would pass OPT_CHUNK seconds (OPT_COST: an option of the split by big indices, `.J`, takes about 2.2 s,
#     an option of one Chernoff factor, `.F`, about 0.7 s);
#   * H34/<T'>.lean: the checks of the covers (`cover*_ok`, `covers_ok`), importing the modules above.
# `H34.lean` keeps the header's documentation and imports the kept subtrees. A module imports the modules that
# declare the names it uses. With single=True each kept subtree is one module H34/<T'>.lean.
OPT_COST = {'J': 2.2, 'F': 0.7}
OPT_CHUNK = 9.0

CERT_NAME = re.compile(r'^([a-z]+\d*)_(h\d+_b\d+)(_.*)?$')

def cert_items(text):
    """the header (up to the options) and the declarations (paragraphs) of a certificate file"""
    head, body = text.split('set_option Elab.async false\n', 1)
    body = body.strip('\n')
    assert body.endswith('end leanSphincs.Security.H0'), 'not a certificate file'
    items = [p for p in body[:-len('end leanSphincs.Security.H0')].strip('\n').split('\n\n')]
    return head + 'set_option Elab.async false\n', items

def item_name(p):
    m = re.search(r'^(def|theorem) (\S+)', p, re.M)
    return (m.group(1), m.group(2)) if m else (None, None)

def write_layout(path, text, single=False):
    """write the text of a certificate file (`emit`) at `path` as its modules"""
    import shutil
    head, items = cert_items(text)
    d = path[:-len('.lean')]
    parts = d.split(os.sep)
    base = '.'.join(parts[len(parts) - 1 - parts[::-1].index('leanSphincs'):])
    heads = [l.split()[1] for l in head.split('\n') if l.startswith('import ')]
    rest = '\n'.join(l for l in head.split('\n') if not l.startswith('import ')).lstrip('\n')
    doc, opts = rest.split('namespace leanSphincs.Security.H0\n', 1)
    # assign each declaration to a kept subtree and a module
    configs, mods, owner = [], {}, {}
    pending, kind_of, cost = [], {}, {}
    for p in items:
        kind, name = item_name(p)
        if kind is None:                 # a comment: it goes with the next declaration
            pending.append(p)
            continue
        m = CERT_NAME.match(name)
        assert m, name
        pre, tag, suf = m.group(1), m.group(2), m.group(3) or ''
        if tag not in mods:
            configs.append(tag)
            mods[tag] = {}
        sub = upper1(tag.split('_', 1)[1])
        if single:
            part = ''
        elif kind == 'def':
            part = 'Data'
            if pre.startswith('large') and not suf.endswith('_cB'):
                kind_of[name] = 'J' if ':= .J' in p else 'F'
        elif suf.endswith('_ok') and pre.startswith('large'):
            part = 'Checks'
        elif pre.startswith('cover'):
            part = ''
        else:
            part = 'Small'
        if part == 'Checks':
            c = OPT_COST[kind_of[name[:-len('_ok')]]]
            i, acc = cost.get(tag, (0, 0.0))
            if acc > 0 and acc + c > OPT_CHUNK:
                i, acc = i + 1, 0.0
            cost[tag] = (i, acc + c)
            part = 'Checks%d' % i
        mod = base + '.' + sub + ('.' + part if part else '')
        mods[tag].setdefault(mod, []).extend(pending + [p])
        pending = []
        owner[name] = mod
    assert not pending
    ident = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    files = {}
    def module_text(mod, ps, imports, what):
        out = ['module', '', '\n'.join('public import %s' % i for i in imports), '', '@[expose] public section', '',
               '/-! %s -/' % what, '', 'namespace leanSphincs.Security.H0\n' + opts.rstrip('\n'), '']
        out.append('\n\n'.join(ps))
        out.append('\nend leanSphincs.Security.H0\n')
        return '\n'.join(out)
    hname = base.split('.Certificates.', 1)[1].replace('.', '/') + '.lean'
    for tag in configs:
        sub = upper1(tag.split('_', 1)[1])
        top = base + '.' + sub
        for mod, ps in mods[tag].items():
            uses = {w for p in ps for w in ident.findall(p)}
            deps = sorted({owner[w] for w in uses if w in owner and owner[w] != mod})
            part = mod[len(top) + 1:]
            if mod == top:
                deps = sorted(set(deps) | {m for m in mods[tag] if m != top})
            if part == 'Data' or single:
                deps = heads + [x for x in deps if x not in heads]
            what = {
                'Data': 'The certificate `%s` (`Certificates/%s`): its definitions, checked in the modules beside this one.',
                'Small': 'The certificate `%s` (`Certificates/%s`): the checks of its Poisson tables and of its small route.',
                '': 'The certificate `%s` (`Certificates/%s`): the checks of its covers.' if not single else
                    'The certificate `%s` (`Certificates/%s`).',
            }.get(part, 'The certificate `%%s` (`Certificates/%%s`): the checks of its cover options, part %s.' %
                  part[len('Checks'):]) % (tag, hname)
            files[mod] = module_text(mod, ps, deps, what)
    # the height: the documentation of the header, and the kept subtrees
    doc = doc.rstrip('\n')
    assert doc.endswith(' -/')
    eg = '`%s` for `%s`' % (upper1(configs[0].split('_', 1)[1]), configs[0])
    doc = doc[:-3] + ('\n\nEach kept subtree is a module `%s/T.lean` (`T` from its tag: %s)%s; the modules build in parallel. -/' % (
                          hname[:-len('.lean')], eg, '' if single else ', which imports the modules\n'
                          '`Data`, `Small` and `Checks*` beside it'))
    files[base] = 'module\n\n' + '\n'.join(['public import %s.%s' % (base, upper1(t.split('_', 1)[1])) for t in configs]) + '\n\n' + doc + '\n'
    if os.path.isdir(d):
        shutil.rmtree(d)
    for mod, txt in files.items():
        p = os.path.join(os.path.dirname(d), *mod.split('.')[len(base.split('.')) - 1:]) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w').write(txt)
    return sorted(files)

# ---------------- the limits ----------------

# PINNED, by key:
#  * `limits`: the signature limits at D - 1 = 143 bits, by kept subtree height b: (N, lx), the largest N that both
#    routes certify, rounded down to four significant digits, and its split lx, found by `limits` (the grid of step
#    1/32) and then `scan` on finer splits around the crossing of the routes;
#  * `attack`: an upper bound for the searches (the lifetime at which a digest query covers an instance's FORS trees
#    with probability 2^-(D - 1), `attack_bits`); it is not used by any certificate.
PINNED = {
    'leanSphincs': dict(
        limits={
            34: (1480000000, -7.609375),
            21: (715800, -5.5458984375),
        },
        attack={34: 1604659488, 21: 1030089}),
}

def pinned_ok():
    """every kept subtree of the key has its limits pinned"""
    return tuple(LIMITS) == tuple(ATTACK) == KEPT

set_key('leanSphincs')    # the key of this tree
assert pinned_ok()

def pname(c):
    """the name of a kept subtree's theorem (with `_bits`) in LifetimesH<H>.lean: `kept34`, `kept21`"""
    return 'kept%d' % c['b']

# A key without a `Params` constructor (KEYS: params None): every lifetime is a theorem for every `Params` whose
# fields are those of the key, as hypotheses (the arguments hD hv hH hb hk ha hK hN of det_bitsFHD, and hb0: the top
# layer keeps a leaf), so that the kernel checks the certificates against the closing theorems now and a constructor
# discharges the hypotheses later.

LIFETIMES_PARAM_HEADER = '''module

public import leanSphincs.Proof.Certificates.Closing
public import leanSphincs.Proof.Certificates.H%(h)d

@[expose] public section

/-! **Proofs of the lifetimes at %(level)d bits of the key of height %(h)d** (generated by `scripts/certificates.py`,
key `%(key)s`): hash values of %(n)d bytes (digests of `D = %(D)d` bits), WOTS+C of %(v)d chains of length %(w)d
(key generation makes `Prefix.leafCost` = %(leaf)d hash calls per leaf of the top layer), a hypertree of layers
%(layers)s (top first), FORS with %(k)d trees of height %(a)d. Each theorem holds for every `Params` with the key's
fields (`Statements/Security.lean` applies them to `Params.%(params)s`): the digest size, the chain bound, the total height, the kept
subtree height `b` (`subtreeHeight`: the top layer keeps `2^(b - %(below)d)` of its `2^%(t)d` leaves, the layers below
are whole), the FORS shape, the keygen credit `K` (`Prefix.keygenHashCost` = `%(leaf)d · 2^(b - %(below)d) + (%(t)d - (b - %(below)d))`, and one more
for the derivation of the surrogates when the top layer is pruned, `b - %(below)d < %(t)d`)
and the limit `N`, and a kept top layer that is not empty (`0 < keptHeight topLayer`). Each is
`ForsPotential.det_bitsFLHD` (the small route at graded rates) at the chain bound `v = %(v)d`, applied to the certificates of the kept subtree
(`Certificates/H%(h)d.lean`). -/

namespace leanSphincs.LifetimesH%(h)d

open Security ForsPotential
'''

def param_binders(b, N, K=None):
    """the hypotheses of a lifetime stated for every `Params` with the key's fields"""
    out = ('(P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = %d)\n    (hv : numChains ≤ %d) '
           '(hH : totalHeight = %d) (hb : subtreeHeight = %d) (hk : forsTrees = %d) (ha : forsHeight = %d)\n    '
           % (D, VC, TOTAL, b, FK, FA))
    if K is not None:
        out += '(hK : Prefix.keygenHashCost = %d) ' % K
    return out + '(hN : signatureLimit = %d)' % N

def emit_lifetimes_param(certs, path):
    out = [LIFETIMES_PARAM_HEADER % words(key=KEY, layers=' + '.join(map(str, LAYERS)), below=TOTAL - TOP, t=TOP,
                                          params=KEYS[KEY]['family'])]
    for c in certs:
        b, N, K = c['b'], c['N'], c['K']
        tag = tag_of(c)
        out.append("/-- %s, `K = %d`. -/" % (upper1(describe(c)), K))
        names = ', '.join('H0.' + n for n in c['cover_names'][''])
        hnames = ', '.join('H0.' + n for n in c['cover_names']['h'])
        out.append('theorem %s_bits %s :\n    SecurityBits P %d :=' % (pname(c), param_binders(b, N, K), LEVEL))
        out.append(('  @' + ('det_bitsFLHD' if c.get('segs') is not None else 'det_bitsFHD') + ' P hb0 %d %d %d %d %d %d %d %d hD hv hH hb hk ha hK hN\n    %d\n'
                   '    H0.' + ('segs' if c.get('segs') is not None else 'rho') + '_%s H0.tab_%s H0.small_%s H0.near_%s H0.cut_%s H0.tab_%s_ok H0.rate_%s_ok H0.small_%s_ok\n'
                   '    H0.near_%s_ok H0.check_%s_ok [%s] [%s] H0.covers_%s_ok\n')
                   % (D, VC, TOTAL, b, FK, FA, K, N, c['qh'], tag, tag, tag, tag, tag, tag, tag, tag, tag, tag, names,
                      hnames, tag))
    out.append('end leanSphincs.LifetimesH%d\n' % TOTAL)
    open(path, 'w').write('\n'.join(out))

# ---------------- the cover attack's lifetimes (an upper bound for the limit searches) ----------------

def attack_bits(b, bits):
    """the cover attack's lifetime at `bits` bits of the key that keeps 2^b leaves: E[Y] = 2^-bits per digest query,
    exact binomial loads (floats: within a few units of `attack` of `scripts/scheme.py`, ../scripts)"""
    from scipy.stats import binom
    import numpy as np
    r = np.arange(0, 2000)
    cov = (1 - (1 - 2.0 ** -FA) ** r) ** FK
    def log2EY(N):
        return (b - TOTAL) + math.log2((binom.pmf(r, N, 2.0 ** -b) * cov).sum() + 1e-300)
    lo, hi = 1, 2
    while log2EY(hi) <= -bits: lo, hi = hi, 2 * hi
    while hi - lo > max(1, lo >> 30):
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if log2EY(mid) <= -bits else (lo, mid)
    return lo

def sig4(n):
    """n rounded down to four significant digits"""
    e = max(0, len(str(n)) - 4)
    return n // 10 ** e * 10 ** e

# ---------------- the full regeneration, in parallel ----------------
#
# Every kept subtree splits into independent tasks: its small route, each segment of its large route (a segment
# starts where the previous one stops: cover_segs). Each task is
# deterministic (a function of its arguments), so the parallel run writes the same files as the sequential one.

import time

def task_small(b, N, lx):
    return small_route_L(b, N, lx, verbose=False) if GRADED else small_route(b, N, lx, verbose=False)

def task_seg(b, N, qtop, hv, qstart):
    return cover_segment(b, N, qtop, hv, qstart, verbose=False)

_TASKS = dict(small=task_small, seg=task_seg)

def _run(task):
    t0 = time.time()
    r = _TASKS[task[0]](*task[1:])
    return r, time.time() - t0

def _label(task):
    k = task[0]
    if k == 'small': return 'small  b%d N %d' % (task[1], task[2])
    return 'cover  b%d N %d to 2^%.4f%s' % (task[1], task[2], math.log2(task[3]), ' heavy' if task[4] else '')

class Engine:
    """runs tasks in a pool of forked workers (jobs > 1) or in this process; results by task"""
    def __init__(self, jobs, verbose=True):
        self.jobs, self.verbose, self.futs, self.res, self.t0, self.cpu = jobs, verbose, {}, {}, time.time(), 0.0
        if jobs > 1:
            import concurrent.futures as cf, multiprocessing as mp
            sys.modules.setdefault('certificates', sys.modules[__name__])
            self.ex = cf.ProcessPoolExecutor(jobs, mp_context=mp.get_context('fork'))
    def submit(self, task):
        if task in self.res or task in self.futs: return
        if self.jobs > 1: self.futs[task] = self.ex.submit(_run, task)
        else: self._done(task, _run(task))
    def _done(self, task, out):
        r, dt = out
        self.cpu += dt
        self.res[task] = r
        if self.verbose:
            print('[%7.1fs] %6.1fs  %s%s' % (time.time() - self.t0, dt, _label(task), '' if r is not None else '  FAIL'),
                  flush=True)
    def get(self, task):
        self.submit(task)
        if task not in self.res: self._done(task, self.futs.pop(task).result())
        return self.res[task]
    def close(self):
        if self.jobs > 1: self.ex.shutdown()

def config_tasks(b, N, lx):
    qh = int(fpow2(D + lx))
    return ('small', b, N, lx), [('seg', b, N, qtop, hv, qs) for qtop, hv, qs in cover_segs(b, qh, qh + 1)]

def regen(root, jobs):
    """certify every kept subtree (parallel tasks, Engine) and write under root: Certificates/H<H>.lean and its
    modules, and LifetimesH<H>.lean"""
    assert pinned_ok(), 'the limits of key %s are not all pinned' % KEY
    E = Engine(jobs)
    t0 = time.time()
    plan = {b: config_tasks(b, *LIMITS[b]) for b in KEPT}
    # the longest tasks first: the large routes, the full key's before the others
    segs = [t for b in KEPT for t in plan[b][1]]
    for t in sorted(segs, key=lambda t: (t[1] != TOTAL, -t[3])): E.submit(t)
    for b in KEPT: E.submit(plan[b][0])
    certs = []
    for b in KEPT:
        (N, lx), (ts, tsegs) = LIMITS[b], plan[b]
        s = E.get(ts)
        assert s is not None, ('small route', b)
        r = assemble_covers(b, [(t[3], t[4], t[5]) for t in tsegs], [E.get(t) for t in tsegs])
        assert r is not None and r[2], ('large route', b)
        certs.append(dict(K=kcredit(b), b=b, N=N, lx=lx, qh=s['qh'], rho=s.get('rho'), segs=s.get('segs'), t=s['t'],
                          o=s['o'], on=s['on'], J=s['J'],
                          covers=r[0], heavy=r[1], complete=r[2]))
    d = os.path.join(root, 'leanSphincs', 'Proof', 'Certificates')
    os.makedirs(d, exist_ok=True)
    emit(certs, os.path.join(d, 'H%d.lean' % TOTAL))
    emit_lifetimes_param(certs, os.path.join(root, 'leanSphincs', 'Proof', 'LifetimesH%d.lean' % TOTAL))
    E.close()
    print('written under %s: %.1fs wall, %.1fs in tasks' % (root, time.time() - t0, E.cpu), flush=True)

# ---------------- the search of the limits (`limits`, `scan`) ----------------
#
# For a signature limit N, the small route passes up to a split lx_s(N), which falls as N grows, and the large route
# from a split lx_l(N), which rises with N: at a split lx the two routes certify min(Ns(lx), Nl(lx)), Ns the largest N
# of the small route there (falling in lx) and Nl that of the large route (rising). `limit_search` finds the split of
# the grid where they cross: Ns by bisection (the small route alone, a few seconds per N), one run of the large route
# at Ns per split tried, and a bisection of the large route at the split below the crossing.
LX_GRID = [i / 32 for i in range(-448, -159)]    # the splits tried: -14, -13.96875, ..., -4.96875

def limit_search(b, att, log=None):
    """(N, lx): the largest signature limit that the two routes certify on LX_GRID for the kept subtree of height b,
    rounded down to four significant digits, and its split; (None, None) if nothing is certified. `att`: the cover
    attack's lifetime (the search stays below 1.02 att)."""
    say = log or (lambda *x: None)
    top, tol = int(1.02 * att), lambda n: max(1, n // 20000)
    def small(N, lx):
        try: return (small_route_L(b, N, lx, verbose=False) if GRADED else small_route(b, N, lx, verbose=False)) is not None
        except Exception: return False
    def large(N, lx):
        qh = int(fpow2(D + lx))
        try: r = large_covers(b, N, qh, qh + 1, verbose=False)
        except Exception: return False
        return r is not None and r[2]
    memo = {}
    def Ns(i):
        if i not in memo:
            lx, lo, hi = LX_GRID[i], max(1, att // 8), top
            if not small(lo, lx): memo[i] = 0
            elif small(hi, lx): memo[i] = hi
            else:
                while hi - lo > tol(lo):
                    mid = (lo + hi) // 2
                    lo, hi = (mid, hi) if small(mid, lx) else (lo, mid)
                memo[i] = lo
            say('  lx %s: small route up to N = %d' % (lx, memo[i]))
        return memo[i]
    pm = {}
    def P(i):
        if i not in pm:
            pm[i] = Ns(i) == 0 or large(Ns(i), LX_GRID[i])
            say('  lx %s: the large route %s at N = %d' % (LX_GRID[i], 'passes' if pm[i] else 'fails', Ns(i)))
        return pm[i]
    lo, hi = -1, len(LX_GRID) - 1
    assert P(hi), 'the large route fails at the last split of the grid'
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if P(mid) else (mid, hi)
    best = (Ns(hi), LX_GRID[hi])
    if lo >= 0:                                # the split below the crossing: the large route's limit there
        lx, nlo, nhi = LX_GRID[lo], best[0], Ns(lo)
        if large(nlo + tol(nlo), lx):
            nlo += tol(nlo)
            while nhi - nlo > tol(nlo):
                mid = (nlo + nhi) // 2
                nlo, nhi = (mid, nhi) if large(mid, lx) else (nlo, mid)
            best = (nlo, lx)
            say('  lx %s: the large route up to N = %d' % best[::-1])
    N, lx = sig4(best[0]), best[1]
    for _ in range(40):
        if N == 0: return None, None
        if small(N, lx) and large(N, lx): return N, lx
        N = sig4(N - max(1, N // 1000))
    return None, None

def _limit_task(b):
    t0 = time.time()
    N, lx = limit_search(b, ATTACK.get(b) or attack_bits(b, LEVEL))
    return b, N, lx, time.time() - t0

def _scan_task(t):
    b, N, lx = t
    try:
        if (small_route_L(b, N, lx, verbose=False) if GRADED else small_route(b, N, lx, verbose=False)) is None: return b, N, lx, 'small'
        qh = int(fpow2(D + lx))
        r = large_covers(b, N, qh, qh + 1, verbose=False)
        return b, N, lx, 'OK' if (r is not None and r[2]) else 'large'
    except Exception:
        return b, N, lx, 'error'

def scan_limits(jobs, b, lx0, lx1, n0, n1, step, den=32):
    """`scan`: both routes at every N = n0, n0 + step, ..., <= n1 and every split lx of the grid of step 1/32 from
    lx0 down to lx1, in parallel; prints each result and the largest N certified at each split. Near the crossing
    of the routes the certified set is not monotone in N (the float searches pick the options and the covers), so
    `limits` (a bisection) can stop below a larger certified N: the pinned limits are the
    largest N of such a scan, checked to fail at N + step at their split and both of its neighbours. `den`: the
    splits on the grid of step 1/den (default 32; --den N)."""
    import concurrent.futures as cf, multiprocessing as mp
    lxs = [lx0 - i / den for i in range(int(round((lx0 - lx1) * den)) + 1)]
    tasks = [(b, N, lx) for lx in lxs for N in range(n0, n1 + 1, step)]
    best = {}
    with cf.ProcessPoolExecutor(jobs, mp_context=mp.get_context('fork')) as ex:
        for b_, N, lx, r in ex.map(_scan_task, tasks, chunksize=4):
            print('b %d N %d lx %r: %s' % (b_, N, lx, r), flush=True)
            if r == 'OK': best[lx] = max(best.get(lx, 0), N)
    for lx in lxs:
        print('lx %r: largest N certified %s' % (lx, best.get(lx)), flush=True)
    return best

def search_limits(jobs, kept=None):
    """`limits`: the limits (N, lx) of the kept subtrees at D - 1 bits, searched in parallel (one worker per kept
    subtree), printed as the lines of LIMITS"""
    kept = KEPT if kept is None else kept
    import concurrent.futures as cf, multiprocessing as mp
    res = {}
    with cf.ProcessPoolExecutor(min(jobs, len(kept)), mp_context=mp.get_context('fork')) as ex:
        for b, N, lx, dt in ex.map(_limit_task, kept):
            res[b] = (N, lx)
            print('b %-3d N %s lx %s  (%s of the cover attack %d)  %.0fs' % (
                b, N, lx, 'none' if N is None else '%.1f%%' % (100.0 * N / (ATTACK.get(b) or attack_bits(b, LEVEL))),
                ATTACK.get(b) or attack_bits(b, LEVEL), dt), flush=True)
    print('LIMITS = {')
    for b in kept:
        if res[b][0] is not None:
            print('    %d: (%d, %r),' % (b, res[b][0], res[b][1]))
    print('}', flush=True)
    return res

def opt_jobs(argv):
    """--jobs N (default: every core) and the remaining arguments; --leaf N sets LEAF"""
    global LEAF
    if '--key' in argv:
        i = argv.index('--key')
        set_key(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    if '--leaf' in argv:
        i = argv.index('--leaf')
        LEAF, argv = int(argv[i + 1]), argv[:i] + argv[i + 2:]
    if '--jobs' in argv:
        i = argv.index('--jobs')
        return int(argv[i + 1]), argv[:i] + argv[i + 2:]
    return os.cpu_count() or 1, argv

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else None
    jobs, argv = opt_jobs(sys.argv[2:])
    if cmd == 'check':
        # check B N LX: the two routes of one kept subtree at the limit N and the split LX
        b, N, lx = int(argv[0]), int(float(argv[1])), float(argv[2])
        c = certify(b, N, lx)
        if c is None or not c['complete']:
            sys.exit('NOT certified')
    elif cmd == 'regen':
        # regen [ROOT] [--jobs N]: every generated file, under ROOT (another root: a regression copy)
        regen(argv[0] if argv else ROOT, jobs)
        print('written')
    elif cmd == 'limits':
        # limits [B] [--jobs N]: search the limits at D - 1 bits (of every kept subtree, or of one), to pin in LIMITS
        search_limits(jobs, (int(argv[0]),) if argv else KEPT)
    elif cmd == 'scan':
        # scan B LX0 LX1 N0 N1 STEP [--jobs N]: both routes on the grid of N and of the splits from LX0 down to LX1
        den = 32
        if '--den' in argv:
            i = argv.index('--den')
            den, argv = int(argv[i + 1]), argv[:i] + argv[i + 2:]
        scan_limits(jobs, int(argv[0]), float(argv[1]), float(argv[2]), int(argv[3]), int(argv[4]), int(argv[5]), den)
    elif cmd == 'attack':
        # attack [BITS] [--key NAME]: the cover attack's lifetimes of the kept subtrees at BITS bits (default D - 1)
        bits = int(argv[0]) if argv else LEVEL
        for b in KEPT:
            print('    %d: %d,' % (b, attack_bits(b, bits)), flush=True)
    else:
        sys.exit(__doc__)
