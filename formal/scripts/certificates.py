#!/usr/bin/env python3
"""Generate the certificates of the FORS lifetimes of leanSphincs: Proof/Certificates/H28.lean (H28/) and
Proof/LifetimesH28.lean. Exact rational arithmetic; floats only choose parameters.

The key: hash values of 18 bytes (D = 144), WOTS+C of 36 chains of length 16 (target sum 340), a hypertree of
three layers 18 + 5 + 5 (H = 28), FORS of 16 trees of height 10. A key keeps the instances idx < 2^r,
r = `subtreeHeight`: r = 28 (the automated users) or r = 20 (the standard users: 2^10 leaves of the top layer). The
variable `b` of this script and the tags `b28`, `b20` of the Lean names hold r. LIMITS pins, per r, the signature
limit N at 143 bits and the split lx of the two routes that prove it.

The count: only the adversary's own hash calls and those of the final verification are charged (key generation
and the signer are free). The checks are stated at a level x = q + VERIFY, q the adversary's own hash calls and
VERIFY = 812 those of one verification; the target is (q + VERIFY + 2) / 2^143 (`SecurityBits`).

Usage (Python 3.12 or later and numpy):
    python3 scripts/certificates.py regen [ROOT] [--jobs N]   # every generated file, under ROOT
Then `lake build leanSphincs`: the kernel re-checks every certificate.

For each kept subtree (r, N, lx), with qh = floor(2^(D + lx)):
  * a Poisson table (rate_of; checkPT, checkRateD);
  * the small route at qh: an option (checkOptD), the near certificate (checkOptN) and the check at graded rates
    checkSmallLD (Checkers/Levels.lean);
  * the large route: a cover of every level in [qh + 1, 2^(D - 1)] (checkCoverWD, checkCoverHD).
The functions below mirror the Lean checkers exactly (Fractions). The Lean files store the scalars of each table,
option and near certificate; poisOf, buildOptD and buildOptND (Certificates/Build.lean, BuildLevels.lean) rebuild
them as fill_poisT, fill_opt and make_optN do here.
"""
from fractions import Fraction as Fr
import math, os, re, sys, time

assert sys.version_info >= (3, 12)      # the builtin sum of floats is Neumaier's (fsum_like)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ---------------- deterministic floats ----------------
#
# Floats choose parameters, so they decide what is generated. The functions below use only +, -, *, /, floor,
# frexp and ldexp, in the same order on a float and on a numpy array: the files are the same on every platform.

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
    scipy.optimize.minimize(method='Nelder-Mead'): (the least value found, its point). The simplex is sorted by a
    stable sort and its sums are taken in order."""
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
# Hash values of N_BYTES bytes: a digest has D = 8 n bits. The WOTS+C code has CHAINS = v chains of length
# CHAIN_LENGTH = w and target sum TARGET_SUM; VC is the chain bound v of the small-route checks.
#
# The key is a hypertree of layers, top first, of total height H = TOTAL. A kept subtree `b` (the library's
# `subtreeHeight`, r) keeps 2^(b - (H - t)) of the 2^t leaves of the top layer, t = TOP, and everything below them:
# 2^b of the 2^H instances. The routes read the instances only through b and H.
#
# The level x of a check is the number of charged hash calls: the adversary's own and the VERIFY calls of the final
# verification. The two routes bound the advantage at the level x by (x + CUSHION) / 2^(D - 1) plus the guesses of
# the seed and of `SK.prf` among the 2^70 hash calls that are not charged, less than 1 / 2^(D - 1): the closing
# theorem (`det_bitsFLHD`, Own/Closing.lean) gives (q + SLACK) / 2^(D - 1) for q hash calls of the adversary.

KEY = 'leanSphincs'
N_BYTES = 18
D = 8 * N_BYTES
LEVEL = D - 1
CHAINS, CHAIN_LENGTH = 36, 16
VC = CHAINS
TARGET_SUM = 340
LAYERS = (18, 5, 5)
TOP, TOTAL = LAYERS[0], sum(LAYERS)
KQ = Fr(1, 2 ** TOTAL)
FK, FA = 16, 10
assert CHAINS * int(math.log2(CHAIN_LENGTH)) >= D
assert all(l >= 5 for l in LAYERS[1:]) and all(l == LAYERS[-1] for l in LAYERS[1:]) and TOP >= LAYERS[-1]

# The signature limits at D - 1 = 143 bits, by kept subtree (r): (N, lx), the largest N that both routes certify,
# rounded down to four significant digits, and its split lx. The automated users keep every instance (28), the
# standard users 2^10 leaves of the top layer (20). The rates of the small route cap the split: (v + 2) qh <= 2^D
# (`segsOKD`), lx <= -log2(38) = -5.2479.
LIMITS = {
    28: (32480000, -5.25390625),
    20: (307800, -5.248046875),
}
KEPT = tuple(LIMITS)
assert KEPT[0] == TOTAL and all(TOTAL - TOP < b <= TOTAL for b in KEPT)

def slackOf(D):
    """the exponent of the slack term (x + K + N) / 2^slackOf(D) of the checks (H0.slackOf, Checkers/Levels.lean)"""
    return min(D + 72, 254)

def topKept(b):
    """the height of the kept part of the top layer (`keptHeight topLayer`): b less the layers below the top one"""
    return b - (TOTAL - TOP)

# The cushion of the large-route checks, the argument `K` of the Lean checkers (checkEntryFD, checkCoverWD,
# checkCoverHD, checkCoversHD): at a level x an entry has the slack (x + CUSHION + N) / 2^slackOf(D) and the target
# (x + CUSHION) / 2^(D - 1), and the covers reach every level x with x + CUSHION < 2^(D - 1). The unit pays the
# additive terms of the bounds (the cap terms of the scan signer; it is not a count of hash calls).
CUSHION = 1

# One verification in hash calls (`Security.verifierHashCalls`): digestCalls + forsTrees (1 + forsHeight) + 1 +
# numLayers (2 + verifierChainSteps) + totalHeight, with verifierChainSteps = v (w - 1) - TARGET_SUM. SLACK is the
# constant of the lifetimes: VERIFY, the cushion and one unit for the hash calls that are not charged.
VERIFY = (N_BYTES + 31) // 32 + FK * (1 + FA) + 1 + len(LAYERS) * (2 + CHAINS * (CHAIN_LENGTH - 1) - TARGET_SUM) + TOTAL
SLACK = VERIFY + CUSHION + 1
assert (VERIFY, SLACK) == (812, 814)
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

P1, P2 = moment_tables(FA)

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
    def best(self, L, c):
        """the grid minimum of the float bound over (c1, th): (value, c1, th); the sums over n are vectorized
        across th (fsum_like reproduces the builtin sum)"""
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
# overflow T, and the bound B = BJ. This mirrors HTermOptionJ.lean in integers; checkOptJ evaluates it directly.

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

def conv_fast(v):
    """`convexify` on a float array v, bit for bit: the recurrence runs only from a point where the convex hull
    leaves v (found vectorized) until it rejoins v at two consecutive points"""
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

def fsum_like(terms):
    """the builtin sum (from the int 0) of a sequence of float arrays, elementwise and bit for bit"""
    import numpy as np
    it = iter(terms)
    f = 0.0 + next(it)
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

def make_opt(b, t, fm, cthr):
    """the option of the smaller bound at the exact threshold cthr: one Chernoff factor (OptF) or the split by
    big indices (OptJ)"""
    o, H = make_optF(b, t, fm, cthr)
    oj = make_optJ(b, t, cthr, seeds=[o.seed])
    if oj is not None and oj.B < o.B:
        return oj, H
    return o, H

def checkOpt(b, t, o):
    return checkOptJ(b, t, o) if o.kind == 'J' else checkOptF(b, t, o)

# ---------------- the near certificate (CoverBound/NearOption.lean) ----------------

# A FORS contact counts only at a leaf whose sibling's value is disclosed (the leaf values are hidden until a
# signature opens the leaf or its sibling): the free tree of a near cover contributes the cover fraction too, and
# the near bound is k kappa P1(n)^k.

class OptN:
    pass

def nBound(n): return FK * KQ * getD(P1, n) ** FK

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
    qh - J + cN J (J - 1) / 2 of sum_{j < qh} min(1, j cN) is least (J = qh when no forecast reaches the cap)"""
    if cN <= 0: return qh
    return min(qh, -((-cN.denominator) // cN.numerator))

def contactC(b, cN):
    """the per-level increment of the capped contact risk: the near H-term cN, the creation rate of the scan signer
    (2 M - 1) / (M 2^D), M = 2^(H - b), and the pair term 2^-D"""
    return cN + Fr(2 * scanMb(b) - 1, scanMb(b) * 2 ** D) + Fr(1, 2 ** D)

# ---------------- the large route (LargeBudget/Covers.lean) ----------------

def entry_ok(b, N, o, qa, qb):
    if not (2 * qb <= 2 ** D): return False
    if not (o.cthr <= betaWQ(qb)): return False
    lhs = qb * o.B + Fr(qb + CUSHION + N, 2 ** slackOf(D))
    rhs = Fr(qa, 2 ** D) ** 2 + Fr(CUSHION, 2 ** (D - 1))
    return lhs <= rhs

GRID = 64
# Near the top of the large route (x > 2^FINE_FROM) the threshold of an entry is taken on the finer grid 1/FINE in
# log2 x: the coarse grid's rounding stalls the chain of the key that keeps every instance below the top. The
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
    def build(self, qstart, TOP, maxint=4000):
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
    if b == TOTAL:
        return [2 ** (D - 1)]
    qlight = (64 * 2 ** D - 2 ** (D - 68)) // 257
    return [q for q in (2 ** (D - 4), qlight) if q > qh]

# ---------------- one kept subtree ----------------

# ---------------- the small route at graded rates (SmallBudget/ClosingLD.lean, `checkSmallLD`) ----------------
#
# The level y (the unit of budget met with y + 1 units left) is charged its own rate rho_y: the segments
# [(top_1, r_0), ..., (qh, r_{K-1})] give the rate r_k to the levels [top_k, top_{k+1}). The first rate is the
# baseline of the cover potential (its option is built at cthr = r_0 / 2^D). This mirrors Checkers/Levels.lean.
#
# A rate below 2 spends the arming budget of the WOTS chains, sum (2 - rho_y) / 2^D <= 1 / (v (v - 1)) (`segsOKD`):
# a high first rate lowers the cover excess of every level and spends the budget later. `small_route_L` tries the
# first rates of SEG_FLOORS and keeps the one of least mean cost.

SEG_K = 1024               # segments, geometric from qh 2^-SEG_SPAN to qh
SEG_SPAN = 16
SEG_P = 40                 # rates rounded up to multiples of 2^-SEG_P
# candidate first rates (cover baselines), dyadic as the other rates
SEG_FLOORS = (Fr(3, 2), Fr(7, 4), Fr(15, 8), Fr(61, 32), Fr(31, 16))

def revealR(b, N):
    """the reveal rate Nr of the small route: a signature reveals the value of a FORS leaf when its digest selects
    the leaf or its sibling, 2 of the 2^a leaves of a tree"""
    return Fr(2 * N, 2 ** b * 2 ** FA)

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
    Nr = revealR(b, N)
    c = contactC(b, cN)
    return (Fr(3, 2) <= r0 and segsOKD(Nr, 0, Fr(0), r0, segs) and segsLast(0, segs) == qh and
            VC * Fr(qh, 2 ** D) <= 1 and qh <= 2 ** (D - 1) and N <= 2 ** (slackOf(D) - D - 2) and
            cthr <= r0 / 2 ** D and 0 <= B and 0 <= cN and 1 <= qh and 1 <= J and J <= qh and
            (J - 1) * c <= 1 and segsSumD(Nr, 2 ** D * B, c, J, 0, segs) + Fr(qh, 2 ** 60) <= 2 * qh)

def small_lhsL(b, N, qh, segs, B, cN, J):
    """the mean cost of the levels below qh (at most 2 when the check passes)"""
    Nr = revealR(b, N)
    return (segsSumD(Nr, 2 ** D * B, contactC(b, cN), J, 0, segs) + Fr(qh, 2 ** 60)) / qh

# The kernel checks the segments chunk by chunk (its time is quadratic in the length of a list): a chunk starts
# from the state (lo, W, prev) that the segments below it leave, `checkChunkLD`; `checkSmallLD_of_chunks`
# (Certificates/BuildLevels.lean) gives `checkSmallLD` from the chunks.

SEG_CHUNK = 64             # segments per chunk

def segsW(lo, W, segs):
    """segsW (Checkers/Levels.lean)"""
    for top, r in segs:
        W, lo = W + Fr(max(0, top - lo)) * (2 - r) / 2 ** D, top
    return W

def checkChunkL(b, N, B, cN, J, st, segs, st2, S):
    """checkChunkLD (Checkers/Levels.lean)"""
    lo, W, prev = st
    Nr = revealR(b, N)
    return (segsOKD(Nr, lo, W, prev, segs) and segsLast(lo, segs) == st2[0] and segsW(lo, W, segs) == st2[1] and
            (segs[-1][1] if segs else prev) == st2[2] and
            segsSumD(Nr, 2 ** D * B, contactC(b, cN), J, lo, segs) <= S)

def seg_chunks(b, N, segs, B, cN, J):
    """the chunks (state before, segments, cost) of the segments, and the state after the last"""
    Nr = revealR(b, N)
    st, out = (0, Fr(0), segs[0][1]), []
    for i in range(0, len(segs), SEG_CHUNK):
        ch = segs[i:i + SEG_CHUNK]
        st2 = (ch[-1][0], segsW(st[0], st[1], ch), ch[-1][1])
        S = segsSumD(Nr, 2 ** D * B, contactC(b, cN), J, st[0], ch)
        assert checkChunkL(b, N, B, cN, J, st, ch, st2, S)
        out.append((st, ch, S))
        st = st2
    return out, st

def make_segs(b, N, qh, floor):
    """the segments: geometric tops, each rate the least that meets its segment's conditions (rounded up)"""
    V = VC * (VC - 1)
    nu = Fr(1, 2 ** D)
    Nr = revealR(b, N)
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

def small_route_L(b, N, lx):
    """the small route at graded rates at qh = floor(2^(D + lx)): the best first rate of SEG_FLOORS, None if
    checkSmallLD fails at all of them"""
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
    _, segs, o = best
    if not checkSmallL(b, N, qh, segs, o.cthr, o.B, cN, J):
        return None
    return dict(qh=qh, segs=segs, t=t, o=o, on=on, J=J)

def cover_segs(b, qh, qstart):
    """the segments (qtop, heavy, qstart) of the large route from qstart: each starts where the previous one stops,
    so that they can be built independently"""
    out = []
    for qtop, hv in [(qtop, False) for qtop in segments(b, qh)] + ([] if b == TOTAL else [(2 ** (D - 1), True)]):
        out.append((qtop, hv, qstart))
        qstart = qtop + 1
    return out

def cover_segment(b, N, qtop, hv, qstart):
    """the cover of the budgets [qstart, qtop] (heavy: one heavy message), None if it fails"""
    tc = make_poisT(b, N, qtop, heavy=hv)
    assert checkPT(tc) and (checkRateH(b, N, qtop, tc) if hv else checkRate(b, N, qtop, tc))
    B = Builder(b, N, tc, FModel(tc))
    raw = B.build(qstart, qtop)
    if raw is None:
        return None
    keys = sorted(set(k for (_, _, k) in raw))
    idx = {k: i for i, k in enumerate(keys)}
    opts = [B.opts[k] for k in keys]
    entries = [(qa, qb, idx[k]) for (qa, qb, k) in raw]
    assert all(checkOpt(b, tc, oo) for oo in opts)
    assert chainF(b, N, qtop, opts, qstart, entries)
    return dict(qtop=qtop, qstart=qstart, t=tc, opts=opts, entries=entries)

def assemble_covers(b, segs, results):
    """(covers, heavy, complete) from the segments and their covers, None if one failed"""
    covers, heavy, qstart = [], [], None
    for (qtop, hv, _), cv in zip(segs, results):
        if cv is None: return None
        (heavy if hv else covers).append(cv)
        qstart = qtop + 1
    return covers, heavy, 2 ** (D - 1) <= qstart + CUSHION

# ---------------- Lean output ----------------

def q(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)

def qt(x):
    """q with its type: a long list of typed literals elaborates in linear time (quadratic without the types)"""
    x = Fr(x)
    return '(%d : ℚ)' % x.numerator + ('' if x.denominator == 1 else ' / %d' % x.denominator)

# The checkers and the builders take the digest size (`checkRateD 144`, `buildOptD 144`, ...), the small-route
# check also the chain bound (`checkSmallLD 144 36`).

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
    """the tag of a kept subtree in the Lean names and the module paths: `h28_b28`, `h28_b20` (H and r)"""
    return 'h%d_b%d' % (TOTAL, c['b'])

def describe(c):
    if c['b'] == TOTAL:
        return 'every instance kept, %s signatures' % format(c['N'], ',')
    return 'the instances below 2^%d (2^%d of the 2^%d leaves of the top layer), %s signatures' % (
        c['b'], topKept(c['b']), TOP, format(c['N'], ','))

HEADER = '''import Proof.Certificates.BuildLevels

/-! Certificates for the FORS lifetimes at %(level)d bits (generated by `scripts/certificates.py`, checked by the
kernel with `decide +kernel`): total height %(h)d%(shape)s, FORS with %(k)d trees of height %(a)d, hash values of
%(n)d bytes, WOTS+C of %(v)d chains of length %(w)d. The levels of the checks count the adversary's own hash calls
and those of the final verification. For each kept subtree: a Poisson table, the small-route option, the near
certificate and `checkSmallLD` at `qh ≈ 2^(%(D)d + lx)`, and a cover of every larger level up to `2^%(D1)d`, checked
with the cushion `K = %(cushion)d`. Tables, options and near certificates are rebuilt from their scalars (`poisOf`,
`buildOptD`, `buildOptND`). -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false
'''

def shape_words():
    """the layers of the hypertree in the headers"""
    return (' (layers %s, top first; a key keeps the instances\n`idx < 2^r`, `2^(r - %d)` leaves of the top layer)'
            % (' + '.join(map(str, LAYERS)), TOTAL - TOP))

def words(**kw):
    """the words of a header"""
    return dict(level=LEVEL, n=N_BYTES, D=D, D1=D - 1, v=CHAINS, w=CHAIN_LENGTH, cushion=CUSHION, verify=VERIFY, slack=SLACK, h=TOTAL, k=FK, a=FA,
                shape=shape_words(), **kw)

def cover_def(name, qtop, tab, opts, entries):
    ents = ',\n    '.join('(%d, %d, %d)' % e for e in entries)
    return 'def %s : CoverW where\n  qtop := %d\n  tab := %s\n  opts := [%s]\n  entries := [\n    %s]\n' % (
        name, qtop, tab, ', '.join(opts), ents)

def emit(certs, path):
    """The certificates of the kept subtrees (c['cover_names']: the names of the covers, for LifetimesH<H>.lean)."""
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
    chunks, last = seg_chunks(b, N, c['segs'], c['o'].B, 2 ** b * on.En, c['J'])
    args = '%d %d %d %d %d %d small_%s.B (2 ^ %d * near_%s.En) cut_%s' % (D, VC, H, b, a, N, tag, b, tag, tag)
    for j, (st, ch, S) in enumerate(chunks + [(last, None, None)]):
        out.append('/-- The state %s: the top, the arming cost and the rate of the last segment. -/'
                   % ('after the last chunk' if ch is None else 'before chunk %d of the segments' % j))
        out.append('def lvl_%s_%d : ℕ × ℚ × ℚ := (%d, %s, %s)\n' % (tag, j, st[0], q(st[1]), q(st[2])))
        if ch is None: break
        out.append('/-- Chunk %d of the segments. -/' % j)
        out.append('def segs_%s_%d : List (ℕ × ℚ) := [\n    %s]\n' % (
            tag, j, ',\n    '.join('((%d : ℕ), %s)' % (tp, qt(r)) for tp, r in ch)))
        out.append('/-- The cost of chunk %d. -/' % j)
        out.append('def lvlsum_%s_%d : ℚ := %s\n' % (tag, j, q(S)))
        out.append('theorem check_%s_%d_ok : ForsPotential.checkChunkLD %s\n'
                   '    lvl_%s_%d segs_%s_%d lvl_%s_%d lvlsum_%s_%d = true := by decide +kernel\n'
                   % (tag, j, args, tag, j, tag, j, tag, j + 1, tag, j))
    out.append('/-- The segments of the graded rates: `(top, ρ)`, the levels below `top` and above the previous top. -/')
    out.append('def segs_%s : List (ℕ × ℚ) :=\n    %s\n' % (tag, ' ++ '.join('segs_%s_%d' % (tag, j) for j in range(len(chunks)))))
    n = len(chunks) - 1
    opens = ['(ForsPotential.checkChunkLD_append ' * len(range(i, min(i + 3, n))) for i in range(0, n, 3)]
    proof = '\n    '.join([''] + [o.rstrip() for o in opens[:-1]] + opens[-1:]) if n else ' '
    proof += 'check_%s_0_ok' % tag + ''.join('\n    check_%s_%d_ok)' % (tag, j) for j in range(1, n + 1))
    out.append('theorem check_%s_ok : ForsPotential.checkSmallLD %d %d %d %d %d %d %d segs_%s small_%s.cthr small_%s.B\n'
               '    (2 ^ %d * near_%s.En) cut_%s = true :=\n  ForsPotential.checkSmallLD_of_chunks%s\n    (by decide +kernel)\n'
               % (tag, D, VC, H, b, a, N, c['qh'], tag, tag, tag, b, tag, tag, proof))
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
                name, tabn = 'large%s_%s_%d_%d' % (kind, tag, ci, oi), 'tabc%s_%s_%d' % (kind, tag, ci)
                out.append('def %s : Opt := %s\n' % (name, lean_opt(b, tabn, cv['t'], o)))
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
    c['cover_names'] = names
    out.append('/-- The covers reach every budget below `2^%d`. -/' % (D - 1))
    out.append('theorem covers_%s_ok : ForsPotential.checkCoversHD %d %d %d %d %d %d %d %d [%s] [%s] = true := by'
               % (tag, D, H, b, k, a, K, N, c['qh'] + 1, ', '.join(names['']), ', '.join(names['h'])))
    lems = ', '.join(['cover_%s_%d_ok' % (tag, ci) for ci in range(len(c['covers']))] +
                     ['coverh_%s_%d_ok' % (tag, ci) for ci in range(len(c['heavy']))])
    out.append('  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]')
    out.append('  exact ⟨%s, by decide +kernel⟩\n' % lems)

# ---------------- Module layout ----------------
# The certificates are written as small modules, so that the kernel checks build in parallel. `H28.lean` is the text
# of `emit` cut into modules by name: for a kept subtree with tag T (`h28_b28`, `h28_b20`), in `H28/<T'>/`
# (T' = `B28`, `B20`):
#   * Data.lean: every definition, no check;
#   * Small.lean: the checks of the tables and of the small route's option and near certificate;
#   * Levels<i>.lean: the checks of the chunks of the small route at graded rates (`check_*_<j>_ok`), cut where the
#     estimated kernel time of a module would pass LEVEL_CHUNK seconds (LEVEL_COST: about 1.7 s for a chunk);
#   * Checks<i>.lean: the checks of the cover options (`large*_ok`), cut where the estimated kernel time of a module
#     would pass OPT_CHUNK seconds (OPT_COST: about 2.2 s for an option `.J`, 0.7 s for an option `.F`);
#   * H28/<T'>.lean: the small route at graded rates from its chunks and the checks of the covers, importing the
#     modules above.
# A module imports the modules that declare the names it uses.
OPT_COST = {'J': 2.2, 'F': 0.7}
OPT_CHUNK = 9.0
LEVEL_COST = 1.7
LEVEL_CHUNK = 7.0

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

def write_layout(path, text):
    """write the text of a certificate file (`emit`) at `path` as its modules"""
    import shutil
    head, items = cert_items(text)
    d = path[:-len('.lean')]
    parts = d.split(os.sep)
    base = '.'.join(parts[len(parts) - 1 - parts[::-1].index('Proof'):])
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
        if kind == 'def':
            part = 'Data'
            if pre.startswith('large') and not suf.endswith('_cB'):
                kind_of[name] = 'J' if ':= .J' in p else 'F'
        elif suf.endswith('_ok') and pre.startswith('large'):
            part = 'Checks'
        elif pre.startswith('cover'):
            part = ''
        elif pre == 'check':
            part = 'Levels' if suf != '_ok' else ''
        else:
            part = 'Small'
        if part in ('Checks', 'Levels'):
            c, top = (OPT_COST[kind_of[name[:-len('_ok')]]], OPT_CHUNK) if part == 'Checks' else (LEVEL_COST, LEVEL_CHUNK)
            i, acc = cost.get((tag, part), (0, 0.0))
            if acc > 0 and acc + c > top:
                i, acc = i + 1, 0.0
            cost[tag, part] = (i, acc + c)
            part = '%s%d' % (part, i)
        mod = base + '.' + sub + ('.' + part if part else '')
        mods[tag].setdefault(mod, []).extend(pending + [p])
        pending = []
        owner[name] = mod
    assert not pending
    ident = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    files = {}
    def module_text(ps, imports, what):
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
            if part == 'Data':
                deps = heads + [x for x in deps if x not in heads]
            what = {
                'Data': 'its definitions, checked in the modules beside this one.',
                'Small': 'the checks of its Poisson tables and of the option and the near certificate of its small route.',
                '': 'its small route at graded rates from its chunks, and the checks of its covers.',
                'Levels': 'the checks of the chunks of its small route at graded rates, part %s.' % part[len('Levels'):],
                'Checks': 'the checks of its cover options, part %s.' % part[len('Checks'):],
            }[part.rstrip('0123456789')]
            what = 'The certificate `%s` (`Certificates/%s`): %s' % (tag, hname, what)
            files[mod] = module_text(ps, deps, what)
    # the height: the documentation of the header, and the kept subtrees
    doc = doc.rstrip('\n')
    assert doc.endswith(' -/')
    eg = '`%s` for `%s`' % (upper1(configs[0].split('_', 1)[1]), configs[0])
    doc = doc[:-3] + ('\n\nEach kept subtree is a module `%s/T.lean` (`T` from its tag: %s, the tag holding `r`), '
                      'which imports\nthe modules `Data`, `Small`, `Levels*` and `Checks*` beside it. -/' % (hname[:-len('.lean')], eg))
    files[base] = 'module\n\n' + '\n'.join(['public import %s.%s' % (base, upper1(t.split('_', 1)[1])) for t in configs]) + '\n\n' + doc + '\n'
    if os.path.isdir(d):
        shutil.rmtree(d)
    for mod, txt in files.items():
        p = os.path.join(os.path.dirname(d), *mod.split('.')[len(base.split('.')) - 1:]) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w').write(txt)
    return sorted(files)

def pname(c):
    """the name of a kept subtree's theorem (with `_bits`) in LifetimesH<H>.lean: `kept28`, `kept20`"""
    return 'kept%d' % c['b']

# Every lifetime is a theorem for every `Params` whose fields are those of the key, as hypotheses (hD hv hH hb hk
# ha hV hN, and hb0: the top layer keeps a leaf): the theorems of the two keys discharge them.

LIFETIMES_PARAM_HEADER = '''module

public import Proof.Own.Closing
public import Proof.Certificates.H%(h)d

@[expose] public section

/-! Proofs of the lifetimes at %(level)d bits of the key of height %(h)d (generated by `scripts/certificates.py`,
key `%(key)s`), at the adversary's own count: an adversary that itself makes at most `q` hash calls forges with
probability at most `(q + %(slack)d) / 2^%(level)d`, where %(slack)d is the %(verify)d hash calls of one verification and 2
(`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every `Params` with the key's fields: the digest
size, the chain bound, the total height, `r = subtreeHeight` (the top layer keeps `2^(r - %(below)d)` of its `2^%(t)d`
leaves), the FORS shape, the hash calls of a verification and the limit `N`. Each applies the closing theorem of
`Own/Closing.lean` to the certificates of the kept subtree (`Certificates/H%(h)d.lean`), checked with the cushion
`K = %(cushion)d`. -/

namespace leanSphincs.LifetimesH%(h)d

open Security ForsPotential
'''

def param_binders(b, N):
    """the hypotheses of a lifetime stated for every `Params` with the key's fields"""
    out = ('(P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = %d)\n    (hv : numChains ≤ %d) '
           '(hH : totalHeight = %d) (hb : subtreeHeight = %d) (hk : forsTrees = %d) (ha : forsHeight = %d)\n    '
           % (D, VC, TOTAL, b, FK, FA))
    return out + '(hV : verifierHashCalls = %d) (hN : signatureLimit = %d)' % (VERIFY, N)

def emit_lifetimes_param(certs, path):
    out = [LIFETIMES_PARAM_HEADER % words(key=KEY, below=TOTAL - TOP, t=TOP)]
    for c in certs:
        b, N = c['b'], c['N']
        tag = tag_of(c)
        out.append("/-- %s. -/" % upper1(describe(c)))
        names = ', '.join('H0.' + n for n in c['cover_names'][''])
        hnames = ', '.join('H0.' + n for n in c['cover_names']['h'])
        out.append('theorem %s_bits %s :\n    SecurityBits P %d %d := by' % (pname(c), param_binders(b, N), LEVEL, SLACK))
        out.append(("  have h := @det_bitsFLHD P hb0 %d %d %d %d %d %d %d hD hv hH hb hk ha hN\n    %d\n"
                    '    H0.segs_%s H0.tab_%s H0.small_%s H0.near_%s H0.cut_%s H0.tab_%s_ok H0.rate_%s_ok H0.small_%s_ok\n'
                    '    H0.near_%s_ok H0.check_%s_ok [%s] [%s] H0.covers_%s_ok\n  rwa [hV] at h\n')
                   % (D, VC, TOTAL, b, FK, FA, N, c['qh'], tag, tag, tag, tag, tag, tag, tag, tag, tag, tag, names,
                      hnames, tag))
    out.append('end leanSphincs.LifetimesH%d\n' % TOTAL)
    open(path, 'w').write('\n'.join(out))

# ---------------- the full regeneration, in parallel ----------------
#
# Every kept subtree splits into independent tasks: its small route and each segment of its large route. Each task
# is a function of its arguments, so the parallel run writes the same files as the sequential one.

_TASKS = dict(small=small_route_L, seg=cover_segment)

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
    def __init__(self, jobs):
        self.jobs, self.futs, self.res, self.t0, self.cpu = jobs, {}, {}, time.time(), 0.0
        if jobs > 1:
            import concurrent.futures as cf, multiprocessing as mp
            self.ex = cf.ProcessPoolExecutor(jobs, mp_context=mp.get_context('fork'))
    def submit(self, task):
        if task in self.res or task in self.futs: return
        if self.jobs > 1: self.futs[task] = self.ex.submit(_run, task)
        else: self._done(task, _run(task))
    def _done(self, task, out):
        r, dt = out
        self.cpu += dt
        self.res[task] = r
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
    E = Engine(jobs)
    t0 = time.time()
    plan = {b: config_tasks(b, *LIMITS[b]) for b in KEPT}
    # the longest tasks first: the large routes, those of the key that keeps every instance before the others
    segs = [t for b in KEPT for t in plan[b][1]]
    for t in sorted(segs, key=lambda t: (t[1] != TOTAL, -t[3])): E.submit(t)
    for b in KEPT: E.submit(plan[b][0])
    certs = []
    for b in KEPT:
        N, (ts, tsegs) = LIMITS[b][0], plan[b]
        s = E.get(ts)
        assert s is not None, ('small route', b)
        r = assemble_covers(b, [(t[3], t[4], t[5]) for t in tsegs], [E.get(t) for t in tsegs])
        assert r is not None and r[2], ('large route', b)
        certs.append(dict(K=CUSHION, b=b, N=N, qh=s['qh'], segs=s['segs'], t=s['t'], o=s['o'], on=s['on'],
                          J=s['J'], covers=r[0], heavy=r[1]))
    d = os.path.join(root, 'Proof', 'Certificates')
    os.makedirs(d, exist_ok=True)
    emit(certs, os.path.join(d, 'H%d.lean' % TOTAL))
    emit_lifetimes_param(certs, os.path.join(root, 'Proof', 'LifetimesH%d.lean' % TOTAL))
    E.close()
    print('written under %s: %.1fs wall, %.1fs in tasks' % (root, time.time() - t0, E.cpu), flush=True)

if __name__ == '__main__':
    argv = sys.argv[1:]
    jobs = os.cpu_count() or 1
    if '--jobs' in argv:
        i = argv.index('--jobs')
        jobs, argv = int(argv[i + 1]), argv[:i] + argv[i + 2:]
    if argv[:1] != ['regen'] or len(argv) > 2:
        sys.exit(__doc__)
    regen(argv[1] if len(argv) > 1 else ROOT, jobs)
