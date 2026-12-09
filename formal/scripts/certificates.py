#!/usr/bin/env python3
"""Generate the unified FORS lifetime certificates of leanSPHINCS:
  - Proof/Certificates/H28.lean
  - Proof/Certificates/H28/B28.lean and H28/B28/{UData,UEnv,UNear*,UP1_*,UExc*,UCands*,UIvs*,UCheck}.lean
  - Proof/Certificates/H28/B20.lean and H28/B20/{UData,UEnv,UNear*,UP1_*,UExc*,UCands*,UIvs*,UCheck,HeavyCoverData,HeavyCover}.lean
  - Proof/LifetimesH28.lean

Every certificate is verified in exact rational arithmetic (`fractions.Fraction`) mirroring
`Proof/Checkers/Unified.lean` (and `Proof/Checkers/Covers.lean` for the single `b = 20` tail heavy cover)
before emission, and re-checked by the Lean 4 kernel with `decide +kernel`.

Dependencies
------------
Python 3.12 or later (builtin `sum` on floats uses Neumaier summation) and `numpy` (used only by
`scripts/heavy_cover.py` for the single `b = 20` tail heavy cover; the unified Bellman generator itself uses
only the Python standard library).

Determinism
-----------
Floats choose certificate parameters (Chernoff exponents, cell thresholds, interval subdivisions, and heavy-cover
options), so all elementary float functions (`fexp`, `fexpm1`, `flog`, `flog1p`, `flog2`, `flgamma`, `fpow2`,
`fpowi`, `nelder_mead`) are implemented in `scripts/heavy_cover.py` using only IEEE-754 `+`, `-`, `*`, `/`,
`floor`, `frexp`, and `ldexp` (plus `math.sqrt`, `math.ceil`, `math.comb`, `math.isqrt`), avoiding platform-
dependent `libm` calls. Parallel workers execute pure tasks and write only the files in the generated manifest
(never deleting whole directories).

Usage
-----
    python3 scripts/certificates.py regen [ROOT] [--jobs N]
    python3 scripts/certificates.py probe <b> <N> [qCut] [d_exc] [d_del] [min_pcell]

`regen` rewrites every generated certificate file under `ROOT` (default: `formal/`), byte for byte identical
to the committed tree, overwriting only the files it emits. Then run `lake build` to have the kernel check
every certificate.

How the limits are searched (and what fails just above them)
------------------------------------------------------------
The limits are searched per kept subtree `b` (`subtreeHeight`, 28 for automated users and 20 for standard
users) by sweeping `N` with `probe` at fixed Poissonization margins `(d_exc, d_del)` and cell cutoff
`min_pcell = 5e-8`, keeping the largest round `N` whose intervals all satisfy the Bellman / linear-survival
inequality (`margin <= 0`, i.e., `loss - delta_lb + exc + cov + h + gNew + p2 <= 1`):

  * `b = 28` (`automated`, 10,000-signature grid, `qCut = 2^143 - 1`, `d_exc = 2.9`, `d_del = 3.3`):
      - `N = 32,610,000` passes all 89 intervals (`worst_margin = -0.000002` at
        `x in [2.309e41, 2.359e41] ≈ 2^137.4`), covering `1 .. 2^143 - 1` with no heavy cover needed
        (`det_bitsUnifiedFull`).
      - Just above at `N = 32,620,000`, 8 Bellman intervals fail (`worst_margin = +0.00001` at
        `x in [2.518e41, 2.545e41] ≈ 2^137.53`), where the FORS excess and survival-weight loss exceed the
        Bellman free-roll credit `delta_lb`.

  * `b = 20` (`standard`, 100-signature grid, `qCut = 5553492967727470354312102768816222653927344 ≈ 2^141.994`,
    `d_exc = 2.8`, `d_del = 3.2`):
      - `N = 340,000` passes all 92 unified intervals (`worst_margin = -0.000019` at
        `x in [5.860e41, 5.989e41] ≈ 2^138.7`) and the single tail heavy cover on `[qCut + 1, 2^143]`
        (`det_bitsUnified`). For `x > qCut`, the Bellman survival factor decays past half of `2^143`, so the
        single heavy cover (`HeavyCoverData` / `HeavyCover`, two `.J` options) closes the top half-octave.
      - Just above at `N = 340,100`, 15 Bellman intervals fail (`worst_margin = +0.00008` at
        `x in [5.551e41, 5.612e41] ≈ 2^138.68`); at `N = 341,000`, 52 intervals fail (`worst_margin = +0.00091`).
"""

import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

assert sys.version_info >= (3, 12)      # builtin sum on floats uses Neumaier summation

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from heavy_cover import (
    fexp,
    fexpm1,
    flog,
    flog1p,
    flog2,
    flgamma,
    emit_heavy_cover,
)

# Pinned parameters for both profiles at 143 bits:
#   (b, N, qCut, d_exc, d_del, min_pcell, has_heavy_cover)
# Peak memory of the certificate modules: cells of a hinge table per declaration, intervals per declaration,
# interval declarations per module (`emit_unified_lean`).
HINGE_PARTS_CELLS = 21
IV_PER_DECL = 4
IV_DECLS_PER_MODULE = 2

PROFILES = (
    (28, 32610000, (1 << 143) - 1, 2.9, 3.3, 5e-8, False),
    (20, 340000, 5553492967727470354312102768816222653927344, 2.8, 3.2, 5e-8, True),
)

# ---- Scheme constants (leanSPHINCS H=28) ----
D = 144
V = 36
H = 28
K = 16
A = 10
TWO_A = 1 << A
S_INT = 1 << D
S_Q = Fraction(S_INT)
S_FLT = float(S_INT)
SCALE_INT = 1 << (D - H)
SCALE_Q = Fraction(SCALE_INT)
SCALE_FLT = float(SCALE_INT)
E_LOW_Q = Fraction(27182818283, 10 ** 10)


# ---- Exact bit-for-bit mirror of Proof/Checkers/Basic.lean + Options.lean + Unified.lean ----

def rdown(x: Fraction, P: int) -> Fraction:
    s = 1 << P
    return Fraction((x.numerator * s) // x.denominator, s)

def rup(x: Fraction, P: int) -> Fraction:
    s = 1 << P
    return Fraction(-((-x.numerator * s) // x.denominator), s)

def sq_up(P: int, s: int, x: Fraction) -> Fraction:
    for _ in range(s):
        x = rup(x * x, P)
    return x

def exp_up(u: Fraction, s: int, P: int = 64) -> Fraction:
    return sq_up(P, s, rup(Fraction(1, 1) / (Fraction(1, 1) - u / Fraction(1 << s)), P))

def exp_low(u: Fraction, J: int, P: int = 64) -> Fraction:
    t = Fraction(1, 1)
    acc = Fraction(0, 1)
    for j in range(J):
        acc += t
        t = rdown(t * u / Fraction(j + 1), P)
    return acc + t

def pow_up_go(P: int, bits: int, x: Fraction, e: int) -> Fraction:
    if bits == 0:
        return Fraction(1, 1)
    if e == 0:
        return Fraction(1, 1)
    h = pow_up_go(P, bits - 1, rup(x * x, P), e >> 1)
    return h if (e & 1) == 0 else rup(x * h, P)

def pow_lo_go(P: int, bits: int, x: Fraction, e: int) -> Fraction:
    if bits == 0:
        return Fraction(0, 1)
    if e == 0:
        return Fraction(1, 1)
    h = pow_lo_go(P, bits - 1, rdown(x * x, P), e >> 1)
    return h if (e & 1) == 0 else rdown(x * h, P)

def pow_up_q(P: int, x: Fraction, e: int) -> Fraction:
    return pow_up_go(P, 32, x, e)

def pow_lo_q(P: int, x: Fraction, e: int) -> Fraction:
    return pow_lo_go(P, 32, x, e)

def cdiv(a: int, b: int) -> int:
    return (a + b - 1) // b

def cdiv_z(x: int, y: int) -> int:
    return -((-x) // y)

def p1_n(a: int, n: int) -> int:
    A_ = 1 << a
    num = (1 << 128) * (A_ ** n - (A_ - 1) ** n)
    return cdiv(num, A_ ** n)

def z2_n(a: int, n: int) -> int:
    A_ = 1 << a
    return (A_ ** (n + 1) - 2 * A_ * ((A_ - 1) ** n) + ((A_ - 1) ** n) +
            (A_ - 1) * ((A_ - 2) ** n))

def p2_n(a: int, n: int) -> int:
    A_ = 1 << a
    return max(0, cdiv_z((1 << 128) * z2_n(a, n), A_ ** (n + 1)))

def p1_lo_q(a: int, n: int) -> Fraction:
    A_ = 1 << a
    num = ((1 << 64) * (A_ ** n - (A_ - 1) ** n)) // (A_ ** n)
    return Fraction(num, 1 << 64)

# Precompute exact rational moment tables for n = 0..45
P1_TAB = [Fraction(p1_n(A, n), 1 << 128) for n in range(46)]
P2_TAB = [Fraction(p2_n(A, n), 1 << 128) for n in range(46)]
P1_LO = [p1_lo_q(A, n) for n in range(46)]

YM1_HI = [rup((P1_TAB[n] ** K) * SCALE_Q, 64) for n in range(46)]
YM1_LO = [rdown((P1_LO[n] ** K) * SCALE_Q, 64) for n in range(46)]
YM2_HI = [rup((P2_TAB[n] ** K) * (SCALE_Q ** 2), 64) for n in range(46)]
YM_MAX = [rup((Fraction(n, TWO_A) ** K) * SCALE_Q, 64) for n in range(46)]

YN1_HI = [rup(Fraction(K) * (P1_TAB[n] ** (K - 1)) * SCALE_Q, 64) for n in range(46)]
YN1_LO = [rdown(Fraction(K) * (P1_LO[n] ** (K - 1)) * SCALE_Q, 64) for n in range(46)]
YN2_HI = [rup((Fraction(K) * (P2_TAB[n] ** (K - 1)) +
               Fraction(K * (K - 1)) * (P1_TAB[n] ** 2) * (P2_TAB[n] ** (K - 2))) * (SCALE_Q ** 2), 64)
          for n in range(46)]
YN_MAX = [rup(Fraction(K) * (Fraction(n, TWO_A) ** (K - 1)) * SCALE_Q, 64) for n in range(46)]

YZ1_HI = [YM1_HI[n] + YN1_HI[n] for n in range(46)]
YZ1_LO = [YM1_LO[n] + YN1_LO[n] for n in range(46)]
YZ2_HI = [rup(YM2_HI[n] + 2 * Fraction(K) * P1_TAB[n] * (P2_TAB[n] ** (K - 1)) * (SCALE_Q ** 2) + YN2_HI[n], 64)
          for n in range(46)]
YZ_MAX = [YM_MAX[n] + YN_MAX[n] for n in range(46)]

VAR_M1_HI = [YM1_HI, YN1_HI, YZ1_HI]
VAR_M1_LO = [YM1_LO, YN1_LO, YZ1_LO]
VAR_M2_HI = [YM2_HI, YN2_HI, YZ2_HI]
VAR_MAX_Q = [YM_MAX, YN_MAX, YZ_MAX]

VAR_M1_FLT = [[float(x) for x in t] for t in VAR_M1_HI]
VAR_M1_LO_FLT = [[float(x) for x in t] for t in VAR_M1_LO]
VAR_M2_FLT = [[float(x) for x in t] for t in VAR_M2_HI]
VAR_MAX_FLT = [[float(x) for x in t] for t in VAR_MAX_Q]

# Exact ClassLaw (T = 4) tables
def desc_fac(a: int, n: int) -> int:
    r = 1
    for i in range(n):
        r *= (a - i)
    return r

def law_wt(n: int, w: int, v: int) -> int:
    w0 = desc_fac(TWO_A, n)
    w1 = (n * (n - 1) // 2) * desc_fac(TWO_A, n - 1)
    w2 = (TWO_A ** n) - w0 - w1
    return math.comb(K, w) * math.comb(w, v) * (w2 ** v) * (w1 ** (w - v)) * (w0 ** (K - w))

def law_y(n: int, w: int, v: int) -> int:
    return (n ** (K - w)) * ((n - 1) ** (w - v)) * ((n - 2) ** v)

LAW_STATES_4 = [(w, v) for w in range(4) for v in range(w + 1)]
SC_LAW_Q = Fraction(SCALE_INT, TWO_A ** K)
SC_LAW_FLT = float(SC_LAW_Q)

LAW_POS_DATA = {}
LAW_NEG_DATA = {}
for _n in [6, 7, 8, 9]:
    den_int = TWO_A ** (_n * K)
    wt_list = [(law_wt(_n, w, v), law_y(_n, w, v)) for w, v in LAW_STATES_4]
    mass = sum(wt for wt, _ in wt_list)
    rem = den_int - mass
    yT = law_y(_n, 4, 0)
    LAW_POS_DATA[_n] = (den_int, wt_list, rem, yT,
                        [(float(Fraction(wt, den_int)), y * SC_LAW_FLT) for wt, y in wt_list],
                        float(Fraction(rem, den_int)), yT * SC_LAW_FLT)
    wt0_list = [(law_wt(_n, w, 0), law_y(_n, w, 0)) for w in range(4)]
    mass0 = sum(wt for wt, _ in wt0_list)
    rem0 = den_int - mass0
    LAW_NEG_DATA[_n] = (den_int, wt0_list, rem0,
                        [(float(Fraction(wt, den_int)), y * SC_LAW_FLT) for wt, y in wt0_list],
                        float(Fraction(rem0, den_int)))


def cell_sum(c):
    return c[0] + c[1] + c[2] + c[3]

def cell_count(M, c):
    return (math.comb(M, c[0]) * math.comb(M - c[0], c[1]) *
            math.comb(M - c[0] - c[1], c[2]) * math.comb(M - c[0] - c[1] - c[2], c[3]))

def scan_mb(b):
    return 1 << (H - b)

def lmax_b(b, q):
    Msc = scan_mb(b)
    return 65 * ((q + 64 * Msc - 1) // (64 * Msc)) + (1 << 15)


# ---- Exact rational checker functions ----

def cell_mean_hi_q(b, var, env, c):
    sm = sum((env['pW'][n] / env['pSmLo']) * VAR_M1_HI[var][n] for n in range(6))
    return (c[0] * VAR_M1_HI[var][6] + c[1] * VAR_M1_HI[var][7] +
            c[2] * VAR_M1_HI[var][8] + c[3] * VAR_M1_HI[var][9] +
            ((1 << b) - cell_sum(c)) * sm)

def cell_mean_lo_q(b, var, env, c):
    sm = sum((env['pWLo'][n] / env['pSmHi']) * VAR_M1_LO[var][n] for n in range(6))
    return (c[0] * VAR_M1_LO[var][6] + c[1] * VAR_M1_LO[var][7] +
            c[2] * VAR_M1_LO[var][8] + c[3] * VAR_M1_LO[var][9] +
            ((1 << b) - cell_sum(c)) * sm)

def check_pois_env_q(b, N, env):
    M = 1 << b
    S = N + env['kMax']
    m = S - 1
    mu = env['mu']
    lam = Fraction(M) * mu
    delta = lam - Fraction(m)
    eLo = delta * delta / Fraction(2 * m) - delta * delta * delta / Fraction(3 * m * m)
    if not (mu > 0 and mu < 45 and mu < (1 << env['sExp']) and M < (1 << 32) and S >= 2 and
            delta > 0 and eLo >= 0 and env['tail'] > 0 and env['tail'] < 1):
        return False, "basic"
    if not (lam * lam <= env['tail'] * env['tail'] * delta * delta * Fraction(628, 100) * Fraction(m) *
            (exp_low(eLo, env['jTail'], 64) ** 2)):
        return False, "stirling"
    pW = env['pW']; pWLo = env['pWLo']
    if len(pW) != 45 or any(x < 0 for x in pW):
        return False, "pW len/neg"
    if not (1 <= pW[0] * exp_low(mu, env['jExp'], 64)):
        return False, "pW0"
    for n in range(44):
        if not (pW[n] * mu <= (n + 1) * pW[n + 1]):
            return False, f"pW[{n}]"
    if len(pWLo) != 10 or any(x < 0 for x in pWLo):
        return False, "pWLo len/neg"
    if not (pWLo[0] * exp_up(mu, env['sExp'], 128) <= 1):
        return False, "pWLo0"
    for n in range(9):
        if not ((n + 1) * pWLo[n + 1] <= pWLo[n] * mu):
            return False, f"pWLo[{n}]"
    if not (sum(pW[:6]) <= env['pSmHi'] and env['pSmLo'] <= sum(pWLo[:6]) and
            env['pSmLo'] > 0 and env['pSmHi'] <= 1):
        return False, "pSm"
    cells = env['cells']; cellP = env['cellP']; cellPLo = env['cellPLo']
    if len(set(cells)) != len(cells) or len(cellP) != len(cells) or len(cellPLo) != len(cells):
        return False, "cells len/dup"
    for i, c in enumerate(cells):
        cs = cell_sum(c)
        if cs > M or cellPLo[i] < 0:
            return False, f"cell[{i}] basic"
        cnt = Fraction(cell_count(M, c))
        pHi = cnt * (pW[6] ** c[0]) * (pW[7] ** c[1]) * (pW[8] ** c[2]) * (pW[9] ** c[3]) * pow_up_q(128, env['pSmHi'], M - cs)
        pLo = cnt * (pWLo[6] ** c[0]) * (pWLo[7] ** c[1]) * (pWLo[8] ** c[2]) * (pWLo[9] ** c[3]) * pow_lo_q(128, env['pSmLo'], M - cs)
        if not (cellPLo[i] <= pLo and pHi <= cellP[i]):
            return False, f"cell[{i}] pLo/pHi"
    if not (env['restProb'] >= 0 and 1 - sum(cellPLo) <= env['restProb']):
        return False, "restProb"
    sumP = sum(pW[n] * YM1_HI[n] for n in range(44))
    sumC = sum(pW[n] * YN1_HI[n] for n in range(44))
    tail44 = pW[44] / (1 - mu / 45)
    if not (M * (sumP + tail44 * SCALE_Q) <= env['meanPTot']):
        return False, "meanPTot"
    if not (M * (sumC + tail44 * K * SCALE_Q) <= env['meanCTot']):
        return False, "meanCTot"
    cPLo = sum(cellPLo[i] * cell_mean_lo_q(b, 0, env, cells[i]) for i in range(len(cells)))
    cCLo = sum(cellPLo[i] * cell_mean_lo_q(b, 1, env, cells[i]) for i in range(len(cells)))
    if not (env['restP'] >= 0 and env['meanPTot'] - cPLo <= env['restP']):
        return False, "restP"
    if not (env['restC'] >= 0 and env['meanCTot'] - cCLo <= env['restC']):
        return False, "restC"
    return True, "ok"

def quad_pos_excess_q(var, n, sM, t):
    if n == 0:
        return Fraction(0)
    ym = VAR_MAX_Q[var][n]
    e = exp_up(t * ym, sM, 64)
    a2 = (e - 1 - t * ym) / (ym * ym)
    return rup(t * VAR_M1_HI[var][n] + a2 * VAR_M2_HI[var][n], 64)

def classlaw_pos_mgf_q(n, sM, t):
    den_int, wt_list, rem, yT, _, _, _ = LAW_POS_DATA[n]
    s1 = sum(Fraction(wt) * exp_up(t * Fraction(y) * SC_LAW_Q, sM, 64) for wt, y in wt_list)
    eT = exp_up(t * Fraction(yT) * SC_LAW_Q, sM, 64)
    return rup((s1 + Fraction(rem) * eT) / Fraction(den_int), 64)

def quad_neg_deficit_q(var, n, t):
    if n == 0:
        return Fraction(0)
    d = t * VAR_M1_LO[var][n] - (t * t / 2) * VAR_M2_HI[var][n]
    return Fraction(0) if d <= 0 else rdown(d, 64)

def classlaw_neg_mgf_q(n, jE, t):
    den_int, wt0_list, rem0, _, _ = LAW_NEG_DATA[n]
    s1 = sum(Fraction(wt) / exp_low(t * Fraction(y) * SC_LAW_Q, jE, 64) for wt, y in wt0_list)
    return rup((s1 + Fraction(rem0)) / Fraction(den_int), 64)

def check_chernoff_q(b, var, env, c, thr, is_hinge, ch):
    M = 1 << b
    if ch['val'] < 0:
        return False
    mode = ch['mode']
    if mode == 0:
        return (cell_mean_hi_q(b, var, env, c) <= ch['val']) if is_hinge else (1 <= ch['val'])
    if mode == 1:
        t = ch['t']; sM = ch['sM']; jE = ch['jE']
        lim = Fraction(1 << sM)
        if not (t > 0 and thr >= 0):
            return False
        if any(t * VAR_MAX_Q[var][n] >= lim for n in range(6)):
            return False
        for n, cnt in [(6, c[0]), (7, c[1]), (8, c[2]), (9, c[3])]:
            if cnt > 0:
                if var == 0:
                    if t * Fraction(law_y(n, 0, 0)) * SC_LAW_Q >= lim:
                        return False
                else:
                    if t * VAR_MAX_Q[var][n] >= lim:
                        return False
        smEx = sum((env['pW'][n] / env['pSmLo']) * quad_pos_excess_q(var, n, sM, t) for n in range(6))
        if not (ch['mSm'] >= 0 and 1 + smEx <= ch['mSm']):
            return False
        ms = [ch['m6'], ch['m7'], ch['m8'], ch['m9']]
        for idx, (n, cnt) in enumerate([(6, c[0]), (7, c[1]), (8, c[2]), (9, c[3])]):
            if cnt > 0:
                bn = classlaw_pos_mgf_q(n, sM, t) if var == 0 else (1 + quad_pos_excess_q(var, n, sM, t))
                if not (ms[idx] >= 0 and bn <= ms[idx]):
                    return False
        mgf = ((1 if c[0] == 0 else ms[0] ** c[0]) *
               (1 if c[1] == 0 else ms[1] ** c[1]) *
               (1 if c[2] == 0 else ms[2] ** c[2]) *
               (1 if c[3] == 0 else ms[3] ** c[3]) *
               pow_up_q(64, ch['mSm'], M - cell_sum(c)))
        if is_hinge:
            return mgf <= ch['val'] * t * exp_low(t * thr + 1, jE, 64)
        else:
            return mgf <= ch['val'] * exp_low(t * thr, jE, 64)
    if mode == 2 and is_hinge:
        t = ch['t']; sM = ch['sM']; jE = ch['jE']
        if not (t > 0 and thr >= 0):
            return False
        smDef = sum((env['pWLo'][n] / env['pSmHi']) * quad_neg_deficit_q(var, n, t) for n in range(6))
        if not (ch['mSm'] >= 0 and 1 - smDef <= ch['mSm']):
            return False
        ms = [ch['m6'], ch['m7'], ch['m8'], ch['m9']]
        for idx, (n, cnt) in enumerate([(6, c[0]), (7, c[1]), (8, c[2]), (9, c[3])]):
            if cnt > 0:
                bn = classlaw_neg_mgf_q(n, jE, t) if var == 0 else (1 - quad_neg_deficit_q(var, n, t))
                if not (ms[idx] >= 0 and bn <= ms[idx]):
                    return False
        mgf = ((1 if c[0] == 0 else ms[0] ** c[0]) *
               (1 if c[1] == 0 else ms[1] ** c[1]) *
               (1 if c[2] == 0 else ms[2] ** c[2]) *
               (1 if c[3] == 0 else ms[3] ** c[3]) *
               pow_up_q(64, ch['mSm'], M - cell_sum(c)))
        meanHi = cell_mean_hi_q(b, var, env, c)
        if not (ch['negVal'] >= 0 and t * thr < Fraction(1 << sM)):
            return False
        if not (exp_up(t * thr, sM, 64) * mgf <= ch['negVal'] * t * E_LOW_Q):
            return False
        diff = Fraction(0) if meanHi <= thr else meanHi - thr
        return diff + ch['negVal'] <= ch['val']
    return False

def check_delta_cand_q(b, envD, dc):
    if dc['cellIdx'] >= len(envD['cells']):
        return False
    c = envD['cells'][dc['cellIdx']]
    wLo = 2 - dc['pLo']
    pZ1 = cell_mean_hi_q(b, 2, envD, c) / S_Q
    if not (dc['pLo'] >= 0 and wLo > 0 and 1261 * wLo <= dc['z0'] and dc['z0'] > 0 and
            Fraction(1, 1 << 100) <= dc['rEff'] <= 1 and dc['m0'] > 0 and
            dc['m0'] == wLo / dc['z0'] and dc['rEff'] / dc['m0'] <= S_Q and dc['mNet'] >= 0):
        return False
    if not check_chernoff_q(b, 0, envD, c, dc['pLo'], True, dc['eP']):
        return False
    if not check_chernoff_q(b, 2, envD, c, dc['z0'], True, dc['eZ']):
        return False
    if not check_chernoff_q(b, 0, envD, c, 2 - dc['rEff'], False, dc['pCut']):
        return False
    rhs = ((wLo - dc['eP']['val']) / dc['z0'] -
           (wLo / (dc['z0'] * dc['z0'])) * dc['eZ']['val'] -
           dc['m0'] * (dc['pCut']['val'] + pZ1))
    return dc['mNet'] <= rhs

def check_interval_q(b, N, envE, envD, excTabs, nearTabs, p1Tabs, deltaCands, iv):
    uLo = Fraction(iv['xLo'], S_INT)
    uHi = Fraction(iv['xHi'], S_INT)
    Msc = scan_mb(b)
    lmaxHi = lmax_b(b, iv['xHi'])
    denHi = S_Q - Fraction(iv['xHi'] + (1 << 32) + (Msc - 1) * lmaxHi)
    lwHi = Fraction(2 * Msc - 1) / (Fraction(Msc) * denHi)
    xlw = Fraction(iv['xHi']) * lwHi
    binE = exp_up(xlw, 4, 64) / Fraction(1 << (envE['kMax'] + 1))
    binD = exp_up(xlw, 4, 64) / Fraction(1 << (envD['kMax'] + 1))
    excTab = excTabs[iv['excIdx']]
    bStar = excTab['thr']
    cStar = bStar / (1 - bStar / S_Q) - 1
    bLoUb = (1 - uLo) / exp_low(uLo, 16, 64)
    excCells = Fraction(0)
    for i in range(len(envE['cells'])):
        p = envE['cellP'][i]
        h = excTab['certs'][i]['val']
        if not (h < S_Q - bStar):
            return False, Fraction(999)
        a0 = h / (S_Q - bStar)
        lin = Fraction(iv['xLo']) * a0
        arg = Fraction(iv['xLo']) * a0 / (1 - a0)
        expB = (1 - Fraction(1) / exp_up(arg, 4, 64)) if arg < 16 else Fraction(1)
        excCells += p * (lin if lin <= expB else expB)
    excRest = min(bLoUb * envE['restProb'], uLo * envE['restP'])
    excRat = ((bLoUb * excCells + excRest) / (1 - envE['tail']) + binE) / (2 * uLo)
    lossRat = (1 - iv['bLo']) / (2 * uLo)
    meanP_mul = envE['meanPTot'] / (1 - envE['tail']) + S_Q * binE
    meanC_mul = envE['meanCTot'] / (1 - envE['tail']) + K * S_Q * binE
    gNewRat = (lwHi / 2) * (meanP_mul + meanC_mul * (iv['bHi'] / 1261 if iv['useBellman'] else 0))
    price2Rat = (uHi * lwHi / 2) * meanP_mul
    pfLo = 1 - Fraction(1) / (S_Q - Fraction(iv['xHi']))
    wMinArg = Fraction(2 * iv['xHi']) / (S_Q - Fraction(iv['xHi']) - 1)
    wMinLo = Fraction(1) / exp_up(wMinArg, 4, 64)
    l0 = Fraction(N, 1 << b) + Fraction(2 * iv['xHi'] + (Msc - 1) * lmaxHi, S_INT) + uHi
    bLo_ok = (iv['bLo'] <= (1 - uLo) * (1 - uLo)) or (
        Fraction(iv['xLo']) / (S_Q - 1) < 16 and iv['bLo'] * exp_up(Fraction(iv['xLo']) / (S_Q - 1), 10, 64) <= 1 - uLo)
    bHi_ok = (iv['bHi'] <= (1 - Fraction(1, S_INT)) * (1 - uHi) * (1 - uHi)) or (
        Fraction(iv['xHi']) / (S_Q - 1) < 16 and iv['bHi'] * exp_up(Fraction(iv['xHi']) / (S_Q - 1), 10, 64) <= (1 - Fraction(1, S_INT)) * (1 - uHi))
    okCommon = (1 <= iv['xLo'] <= iv['xHi'] and 2 * iv['xHi'] < S_INT and
                iv['xHi'] + (1 << 32) + (Msc - 1) * lmaxHi + (2 * Msc - 1) <= S_INT and
                xlw < 16 and wMinArg < 16 and iv['excIdx'] < len(excTabs) and
                0 <= bStar < S_Q and cStar >= 0 and uLo * cStar < 16 and
                (cStar <= 1 or (1 - uLo) * exp_up(uLo * cStar, 4, 64) <= 1) and
                iv['bLo'] >= 0 and bLo_ok and
                iv['bHi'] >= 0 and bHi_ok and
                0 <= iv['covCap'] <= 1)
    targetRat = (1 - Fraction(1, 1 << 40)) * (1 + Fraction(1, iv['xHi']))
    useTabs = iv['nearIdx'] < len(nearTabs) and iv['p1Idx'] < len(p1Tabs)
    c0Thr = nearTabs[iv['nearIdx']]['thr'] if useTabs else Fraction(0)
    p1Thr = p1Tabs[iv['p1Idx']]['thr'] if useTabs else Fraction(0)
    if useTabs:
        nt = nearTabs[iv['nearIdx']]
        nearCells = sum(envE['cellP'][i] * nt['certs'][i]['val'] for i in range(len(envE['cells'])))
        nearHinge = (nearCells + envE['restC']) / (1 - envE['tail']) + K * S_Q * binE
        pt = p1Tabs[iv['p1Idx']]
        p1Cells = sum(envE['cellP'][i] * pt['certs'][i]['val'] for i in range(len(envE['cells'])))
        p1Hinge = (p1Cells + envE['restP']) / (1 - envE['tail']) + S_Q * binE
    else:
        nearHinge = meanC_mul
        p1Hinge = meanP_mul
    hRat = ((uHi / Fraction(1 << A)) * nearHinge + uHi * p1Hinge) / 2
    covRat = (iv['covCap'] / 2) * (uHi * meanP_mul)
    if not iv['useBellman']:
        tot = lossRat + excRat + gNewRat
        return (okCommon and tot <= targetRat), tot - targetRat
    ccArg = Fraction(iv['xHi'] * (V + 1)) / (S_Q - Fraction(V + 1))
    ccLo = Fraction(1) / exp_up(ccArg, 4, 64)
    dcap = iv['bHi'] / 1261
    sCap = iv['rCap'] * iv['bHi']
    if len(iv['candChoices']) != len(envD['cells']):
        return False, Fraction(999)
    dlbPois = Fraction(0)
    for i, ch in enumerate(iv['candChoices']):
        if ch is not None:
            dc = deltaCands[ch]
            if not (dc['cellIdx'] == i and dc['rEff'] <= iv['rCap']):
                return False, Fraction(999)
            arg = Fraction(iv['xHi'] - 1, S_INT) * (dc['rEff'] / dc['m0'])
            expF = 1 - Fraction(1) / exp_low(arg, iv['jDel'], 64)
            dlbPois += envD['cellPLo'][i] * iv['bHi'] * dc['mNet'] * expF
    dcapRatHi = min(dcap / (2 * uLo), sCap / 2)
    dlbPosRat = Fraction(iv['xLo'] - 1, iv['xLo']) * (dlbPois / (2 * Fraction(iv['xHi'] - 1, S_INT)))
    if iv['useMulDelta']:
        dlbRat = dlbPosRat / (1 - envD['tail']) - dcapRatHi * (envD['tail'] / (1 - envD['tail']) + binD)
    else:
        dlbRat = dlbPosRat - dcapRatHi * (envD['tail'] + binD)
    nearDropRat = (Fraction(1 << 32, S_INT) * (sCap + 3 * dcap)) / 2
    okB = (okCommon and iv['xLo'] >= 2 and iv['bHi'] > 0 and 0 <= iv['rCap'] <= 1 and ccArg < 16 and
           sCap + 3 * dcap <= Fraction(1, 2) * (1 - Fraction(1, S_INT)) * pfLo * iv['bHi'] and
           sCap + 3 * dcap <= pfLo * ccLo * iv['bHi'] and
           l0 + (uHi / Fraction(1 << A)) * c0Thr <= iv['covCap'] and
           iv['covCap'] + sCap + 2 * dcap <= wMinLo * pfLo * iv['bHi'] and
           iv['covCap'] + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) <= wMinLo * pfLo and
           dlbRat >= 0)
    tot = lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat
    return (okB and tot <= targetRat), tot - targetRat


# ---- Dyadic rational constructors ----

def dyadic_up(x: float, bits: int = 36) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x)))) if x > 0 else bits
    e = min(e, 128)
    s = 1 << e
    return Fraction(int(math.ceil(x * s)), s)

def dyadic_down(x: float, bits: int = 36) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x)))) if x > 0 else bits
    e = min(e, 128)
    s = 1 << e
    return Fraction(int(math.floor(x * s)), s)

def dyadic_near(x: float, bits: int = 24) -> Fraction:
    if x <= 0:
        return Fraction(0)
    e = max(0, bits - int(math.floor(flog2(x))))
    e = min(e, 64)
    s = 1 << e
    return Fraction(max(1, int(round(x * s))), s)


def rup_rel(x: Fraction, bits: int = 44) -> Fraction:
    if x <= 0:
        return Fraction(0)
    bl = x.numerator.bit_length() - x.denominator.bit_length()
    P = max(bits, bits - bl)
    return rup(x, P)

def rdown_rel(x: Fraction, bits: int = 44) -> Fraction:
    if x <= 0:
        return Fraction(0)
    bl = x.numerator.bit_length() - x.denominator.bit_length()
    P = max(bits, bits - bl)
    return rdown(x, P)


# ---- Exact certificate builders ----

def build_pois_env_exact(b: int, N: int, kMax: int, d_sig: float, min_pcell: float = 2e-6):
    M = 1 << b
    S = N + kMax
    m = S - 1
    lam_flt = S + d_sig * math.sqrt(S)
    mu = rup(Fraction(int(math.ceil(lam_flt)), M), 44)
    lam = Fraction(M) * mu
    delta = lam - Fraction(m)
    eLo = delta * delta / Fraction(2 * m) - delta * delta * delta / Fraction(3 * m * m)
    eLo_f = float(eLo)
    jTail = max(16, min(48, int(math.ceil(3.5 * eLo_f + 16))))
    jExp = max(20, min(32, int(math.ceil(3.5 * float(mu) + 18))))
    sExp = 48

    # Tail upper bound: lam / (delta * sqrt(6.28 * m) * expLow(eLo))
    el_tail = exp_low(eLo, jTail, 64)
    rhs_sq = (lam * lam) / (delta * delta * Fraction(628, 100) * Fraction(m) * el_tail * el_tail)
    tail = rup_rel(dyadic_up(math.sqrt(float(rhs_sq)) * (1.0 + 1e-12), 48), 48)
    while lam * lam > tail * tail * delta * delta * Fraction(628, 100) * Fraction(m) * el_tail * el_tail:
        tail = rup_rel(tail * Fraction(1000001, 1000000), 48)

    # Poisson upper weights pW[0..44] (relative precision so pW[44] stays ~10^-90!)
    pW = [rup_rel(Fraction(1, 1) / exp_low(mu, jExp, 64), 60)]
    for n in range(44):
        pW.append(rup_rel(pW[-1] * mu / Fraction(n + 1), 60))
    # Poisson lower weights pWLo[0..9] (128-bit expUp + 84-bit rounding so (1-eps)^(2^28) = 0.9999997!)
    pWLo = [rdown_rel(Fraction(1, 1) / exp_up(mu, sExp, 128), 84)]
    for n in range(9):
        pWLo.append(rdown_rel(pWLo[-1] * mu / Fraction(n + 1), 84))

    pSmHi = min(Fraction(1, 1), rup(sum(pW[:6]), 84))
    pSmLo = rdown(sum(pWLo[:6]), 84)

    # Select cells using float estimate
    mu_f = float(mu)
    pW_f = [float(x) for x in pW[:10]]
    pSm_f = float(pSmHi)
    logM = flgamma(M + 1)
    lpsm = flog(pSm_f)
    lp = [flog(pW_f[n]) for n in [6, 7, 8, 9]]
    cells = []
    for n6 in range(14):
        for n7 in range(6):
            for n8 in range(3):
                for n9 in range(2):
                    nt = n6 + n7 + n8 + n9
                    if nt > M:
                        continue
                    p = fexp(logM - flgamma(n6+1) - flgamma(n7+1) - flgamma(n8+1) - flgamma(n9+1)
                                 - flgamma(M - nt + 1) + n6*lp[0] + n7*lp[1] + n8*lp[2] + n9*lp[3] + (M-nt)*lpsm)
                    if p >= min_pcell:
                        cells.append((n6, n7, n8, n9))

    cellP = []
    cellPLo = []
    for c in cells:
        cs = cell_sum(c)
        cnt = Fraction(cell_count(M, c))
        pHi = cnt * (pW[6] ** c[0]) * (pW[7] ** c[1]) * (pW[8] ** c[2]) * (pW[9] ** c[3]) * pow_up_q(128, pSmHi, M - cs)
        pLo = cnt * (pWLo[6] ** c[0]) * (pWLo[7] ** c[1]) * (pWLo[8] ** c[2]) * (pWLo[9] ** c[3]) * pow_lo_q(128, pSmLo, M - cs)
        cellP.append(rup_rel(pHi, 44))
        cellPLo.append(rdown_rel(pLo, 44))

    restProb = max(Fraction(0), rup_rel(1 - sum(cellPLo), 44))
    sumP = sum(pW[n] * YM1_HI[n] for n in range(44))
    sumC = sum(pW[n] * YN1_HI[n] for n in range(44))
    tail44 = pW[44] / (1 - mu / 45)
    meanPTot = rup_rel(M * (sumP + tail44 * SCALE_Q), 48)
    meanCTot = rup_rel(M * (sumC + tail44 * K * SCALE_Q), 48)

    env = dict(
        kMax=kMax, mu=mu, jExp=jExp, sExp=sExp, jTail=jTail,
        pW=pW, pWLo=pWLo, pSmHi=pSmHi, pSmLo=pSmLo, tail=tail,
        cells=cells, cellP=cellP, cellPLo=cellPLo, restProb=restProb,
        meanPTot=meanPTot, meanCTot=meanCTot, restP=Fraction(0), restC=Fraction(0),
    )
    cPLo = sum(cellPLo[i] * cell_mean_lo_q(b, 0, env, cells[i]) for i in range(len(cells)))
    cCLo = sum(cellPLo[i] * cell_mean_lo_q(b, 1, env, cells[i]) for i in range(len(cells)))
    env['restP'] = max(Fraction(0), rup_rel(meanPTot - cPLo, 44))
    env['restC'] = max(Fraction(0), rup_rel(meanCTot - cCLo, 44))
    ok, msg = check_pois_env_q(b, N, env)
    assert ok, f"build_pois_env_exact failed: {msg}"
    return env


def build_chernoff_exact(b: int, env, c, var: int, thr: Fraction, is_hinge: bool):
    """Find best exact ChernoffCert (mode 0, 1, or 2) verified by check_chernoff_q."""
    M = 1 << b
    n6, n7, n8, n9 = c
    M_sm = M - cell_sum(c)
    thr_f = float(thr)
    pW_f = [float(x) for x in env['pW'][:6]]
    pWLo_f = [float(x) for x in env['pWLo'][:6]]
    pSmHi_f = float(env['pSmHi'])
    pSmLo_f = float(env['pSmLo'])
    mean_hi_q = cell_mean_hi_q(b, var, env, c)
    mean_hi_f = float(mean_hi_q)

    # Candidate mode 0 (trivial)
    best_ch = dict(
        mode=0, t=Fraction(0), sM=0, jE=0,
        mSm=Fraction(0), m6=Fraction(0), m7=Fraction(0), m8=Fraction(0), m9=Fraction(0),
        negVal=Fraction(0), val=rup(mean_hi_q, 40) if is_hinge else Fraction(1)
    )
    best_val = float(best_ch['val'])

    if thr_f <= 0:
        return best_ch

    def eval_mode1_flt(t_f):
        sm_ex = 0.0
        for n in range(1, 6):
            ym = VAR_MAX_FLT[var][n]
            u = t_f * ym
            if u > 400: return float('inf')
            a2 = 0.5 * t_f * t_f * (1.0 + u / 3.0 + u * u / 12.0) if u < 1e-4 else (fexp(u) - 1.0 - u) / (ym * ym)
            sm_ex += (pW_f[n] / pSmLo_f) * (t_f * VAR_M1_FLT[var][n] + a2 * VAR_M2_FLT[var][n])
        lv = M_sm * flog1p(sm_ex) - t_f * thr_f + (-1.0 - flog(t_f) if is_hinge else 0.0)
        for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)]:
            if cnt > 0:
                if var == 0:
                    _, _, _, _, terms, rem, yT = LAW_POS_DATA[n]
                    if t_f * terms[0][1] > 400: return float('inf')
                    mb = sum(w * fexp(t_f * y) for w, y in terms) + rem * fexp(t_f * yT)
                else:
                    ym = VAR_MAX_FLT[var][n]; u = t_f * ym
                    if u > 400: return float('inf')
                    a2 = 0.5 * t_f * t_f * (1.0 + u / 3.0 + u * u / 12.0) if u < 1e-4 else (fexp(u) - 1.0 - u) / (ym * ym)
                    mb = 1.0 + t_f * VAR_M1_FLT[var][n] + a2 * VAR_M2_FLT[var][n]
                lv += cnt * flog(mb)
        return fexp(lv) if lv < 400 else float('inf')

    def eval_mode2_flt(t_f):
        sm_def = 0.0
        for n in range(1, 6):
            d = t_f * VAR_M1_LO_FLT[var][n] - 0.5 * t_f * t_f * VAR_M2_FLT[var][n]
            if d > 0:
                sm_def += (pWLo_f[n] / pSmHi_f) * d
        if sm_def >= 1.0: return float('inf')
        lv = M_sm * flog(1.0 - sm_def) + t_f * thr_f - 1.0 - flog(t_f)
        for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)]:
            if cnt > 0:
                if var == 0:
                    _, _, _, terms, rem0 = LAW_NEG_DATA[n]
                    mb = sum(w * fexp(-t_f * y) for w, y in terms) + rem0
                else:
                    d = max(0.0, t_f * VAR_M1_LO_FLT[var][n] - 0.5 * t_f * t_f * VAR_M2_FLT[var][n])
                    mb = 1.0 - d
                if mb <= 0: return float('inf')
                lv += cnt * flog(mb)
        return (max(0.0, mean_hi_f - thr_f) + fexp(lv)) if lv < 400 else float('inf')

    def make_exact_mode1(t_f):
        t_q = dyadic_near(t_f, 16)
        if t_q <= 0:
            return None
        max_u = max([float(t_q * VAR_MAX_Q[var][n]) for n in range(6)] +
                    [(float(t_q * Fraction(law_y(n, 0, 0)) * SC_LAW_Q) if var == 0 else float(t_q * VAR_MAX_Q[var][n]))
                     for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)] if cnt > 0])
        # Choose sM compactly so Lean kernel checking is fast (8..15 squarings)
        sM = max(6, min(15, int(math.ceil(flog2(max(1.0, max_u)))) + 7))
        if max_u >= (1 << sM):
            sM = int(math.ceil(flog2(max_u + 1.0))) + 4
        # Mode 1 calls expLow only ONCE per cell, so jE <= 72 is fast and exact!
        u_e = float(t_q * thr) + (1.0 if is_hinge else 0.0)
        if u_e > 24.0:
            return None
        jE = max(8, min(72, int(math.ceil(2.6 * u_e + 10))))
        smEx = sum((env['pW'][n] / env['pSmLo']) * quad_pos_excess_q(var, n, sM, t_q) for n in range(6))
        mSm = rup(1 + smEx, 60)
        ms = []
        for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)]:
            if cnt == 0:
                ms.append(Fraction(0))
            else:
                bn = classlaw_pos_mgf_q(n, sM, t_q) if var == 0 else (1 + quad_pos_excess_q(var, n, sM, t_q))
                ms.append(rup(bn, 60))
        mgf = ((1 if n6 == 0 else ms[0] ** n6) * (1 if n7 == 0 else ms[1] ** n7) *
               (1 if n8 == 0 else ms[2] ** n8) * (1 if n9 == 0 else ms[3] ** n9) *
               pow_up_q(64, mSm, M_sm))
        denom = (t_q * exp_low(t_q * thr + 1, jE, 64)) if is_hinge else exp_low(t_q * thr, jE, 64)
        val_raw = mgf / denom
        if val_raw >= best_ch['val']:
            return None
        val = rup_rel(val_raw, 40)
        ch = dict(mode=1, t=t_q, sM=sM, jE=jE, mSm=mSm, m6=ms[0], m7=ms[1], m8=ms[2], m9=ms[3],
                  negVal=Fraction(0), val=val)
        return ch if check_chernoff_q(b, var, env, c, thr, is_hinge, ch) else None

    def make_exact_mode2(t_f):
        t_q = dyadic_near(t_f, 16)
        if t_q <= 0:
            return None
        u_thr = float(t_q * thr)
        if u_thr > 24.0:
            return None
        sM = max(6, min(15, int(math.ceil(flog2(max(1.0, u_thr)))) + 7))
        if u_thr >= (1 << sM):
            sM = int(math.ceil(flog2(u_thr + 1.0))) + 4
        max_neg_u = max([0.0] + [float(t_q * Fraction(law_y(n, 0, 0)) * SC_LAW_Q)
                                 for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)] if cnt > 0 and var == 0])
        if max_neg_u > 16.0:
            return None
        jE = max(8, min(52, int(math.ceil(2.6 * max_neg_u + 10))))
        smDef = sum((env['pWLo'][n] / env['pSmHi']) * quad_neg_deficit_q(var, n, t_q) for n in range(6))
        if 1 - smDef <= 0:
            return None
        mSm = rup(1 - smDef, 60)
        ms = []
        for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)]:
            if cnt == 0:
                ms.append(Fraction(0))
            else:
                bn = classlaw_neg_mgf_q(n, jE, t_q) if var == 0 else (1 - quad_neg_deficit_q(var, n, t_q))
                if bn <= 0:
                    return None
                ms.append(rup(bn, 60))
        mgf = ((1 if n6 == 0 else ms[0] ** n6) * (1 if n7 == 0 else ms[1] ** n7) *
               (1 if n8 == 0 else ms[2] ** n8) * (1 if n9 == 0 else ms[3] ** n9) *
               pow_up_q(64, mSm, M_sm))
        neg_raw = exp_up(t_q * thr, sM, 64) * mgf / (t_q * E_LOW_Q)
        if neg_raw >= best_ch['val']:
            return None
        negVal = rup_rel(neg_raw, 40)
        diff = Fraction(0) if mean_hi_q <= thr else mean_hi_q - thr
        val = rup_rel(diff + negVal, 40)
        if val >= best_ch['val']:
            return None
        ch = dict(mode=2, t=t_q, sM=sM, jE=jE, mSm=mSm, m6=ms[0], m7=ms[1], m8=ms[2], m9=ms[3],
                  negVal=negVal, val=val)
        return ch if check_chernoff_q(b, var, env, c, thr, is_hinge, ch) else None

    # Grid search + local refinement for mode 1 (cap t*thr <= 22 so jE <= 72 in Lean kernel!)
    ym_max = max([VAR_MAX_FLT[var][n] for n in range(1, 6)] +
                 [VAR_MAX_FLT[var][n] for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)] if cnt > 0])
    lo = flog(1e-5 / max(1e-9, ym_max))
    t_cap = min(200.0 / max(1e-9, ym_max), 22.0 / max(1e-6, thr_f), 1e5)
    hi = flog(max(fexp(lo) * 2.0, t_cap))
    b1_lt, b1_v = None, best_val
    for k in range(44):
        lt = lo + (hi - lo) * k / 43.0
        v = eval_mode1_flt(fexp(lt))
        if v < b1_v:
            b1_v = v; b1_lt = lt
    if b1_lt is not None:
        for k in range(17):
            lt = min(hi, b1_lt - 0.3 + 0.6 * k / 16.0)
            v = eval_mode1_flt(fexp(lt))
            if v < b1_v:
                b1_v = v; b1_lt = lt
        ch1 = make_exact_mode1(fexp(b1_lt))
        if ch1 is not None and ch1['val'] < best_ch['val']:
            best_ch = ch1; best_val = float(ch1['val'])

    # Grid search + refinement for mode 2 (cap max_neg_u <= 15.5 so jE <= 52 in Lean kernel!)
    if is_hinge and mean_hi_f > thr_f:
        max_law_y = max([1e-6] + [float(Fraction(law_y(n, 0, 0)) * SC_LAW_Q)
                                  for n, cnt in [(6, n6), (7, n7), (8, n8), (9, n9)] if cnt > 0 and var == 0])
        t_cap2 = min(30.0 / max(1e-9, ym_max), 15.5 / max_law_y, 22.0 / max(1e-6, thr_f), 1e5)
        hi2 = flog(max(fexp(lo) * 2.0, t_cap2))
        b2_lt, b2_v = None, best_val
        for k in range(36):
            lt = lo + (hi2 - lo) * k / 35.0
            v = eval_mode2_flt(fexp(lt))
            if v < b2_v:
                b2_v = v; b2_lt = lt
        if b2_lt is not None:
            for k in range(13):
                lt = min(hi2, b2_lt - 0.25 + 0.5 * k / 12.0)
                v = eval_mode2_flt(fexp(lt))
                if v < b2_v:
                    b2_v = v; b2_lt = lt
            ch2 = make_exact_mode2(fexp(b2_lt))
            if ch2 is not None and ch2['val'] < best_ch['val']:
                best_ch = ch2; best_val = float(ch2['val'])

    return best_ch


def build_hinge_table_exact(b: int, env, var: int, thr: Fraction):
    certs = [build_chernoff_exact(b, env, c, var, thr, True) for c in env['cells']]
    return dict(thr=thr, certs=certs)


def build_delta_cands_exact(b: int, envD):
    """Build exact verified DeltaCandCerts across cells of envD."""
    cands = []
    for idx, c in enumerate(envD['cells']):
        p_nom = float(cell_mean_hi_q(b, 0, envD, c))
        z_nom = float(cell_mean_hi_q(b, 2, envD, c))
        if p_nom >= 1.95:
            continue
        pZ1 = cell_mean_hi_q(b, 2, envD, c) / S_Q
        for s_off in [-0.14, -0.07, 0.0, 0.06, 0.13]:
            pLo_f = max(0.05, min(1.94, p_nom + s_off))
            pLo = dyadic_near(pLo_f, 12)
            wLo = 2 - pLo
            if wLo <= 0:
                continue
            A_cap = 1261 * wLo
            eP = build_chernoff_exact(b, envD, c, 0, pLo, True)
            if wLo - eP['val'] <= 0:
                continue
            for zm in [0.98, 1.06, 1.16, 1.30]:
                z0_f = max(float(A_cap), z_nom * zm)
                z0 = max(A_cap, dyadic_up(z0_f, 12))
                eZ = build_chernoff_exact(b, envD, c, 2, z0, True)
                m_lb = (wLo - eP['val']) / z0 - (wLo / (z0 * z0)) * eZ['val']
                if m_lb <= 0:
                    continue
                m0 = wLo / z0
                for rEff_f in [0.497, 0.48, 0.42, 0.34, 0.26, 0.20, 0.14, 0.09, 0.05]:
                    rEff = dyadic_near(rEff_f, 10)
                    if rEff / m0 > S_Q:
                        continue
                    pCut = build_chernoff_exact(b, envD, c, 0, 2 - rEff, False)
                    mNet_raw = m_lb - m0 * (pCut['val'] + pZ1)
                    if mNet_raw <= 0:
                        continue
                    mNet = rdown(mNet_raw, 40)
                    if mNet <= 0:
                        continue
                    dc = dict(cellIdx=idx, pLo=pLo, z0=z0, rEff=rEff, m0=m0, mNet=mNet,
                              eP=eP, eZ=eZ, pCut=pCut)
                    if check_delta_cand_q(b, envD, dc):
                        cands.append(dc)
    return cands


def build_cert_for(b: int, N: int, qCut: int, d_exc: float = 2.6, d_del: float = 3.1,
                   min_pcell: float = 2e-7, kMax: int = 160, verbose: bool = True):
    t0 = time.time()
    envE = build_pois_env_exact(b, N, kMax, d_exc, min_pcell)
    envD = build_pois_env_exact(b, N, kMax, d_del, min_pcell)
    if verbose:
        print(f"[b={b} N={N}] envs built ({len(envE['cells'])}/{len(envD['cells'])} cells, "
              f"tail={float(envE['tail']):.3e}/{float(envD['tail']):.3e}) in {time.time()-t0:.1f}s", flush=True)

    # Build deltaCands
    deltaCands = build_delta_cands_exact(b, envD)
    cands_by_cell = [[] for _ in envD['cells']]
    for j, dc in enumerate(deltaCands):
        cands_by_cell[dc['cellIdx']].append((j, dc))
    if verbose:
        print(f"[b={b} N={N}] {len(deltaCands)} verified deltaCands in {time.time()-t0:.1f}s", flush=True)

    # Build nearTabs & p1Tabs
    meanC_f = float(envE['meanCTot'])
    nearTabs = [build_hinge_table_exact(b, envE, 1, dyadic_near(mult * meanC_f, 10))
                for mult in [1.2, 1.4, 1.7, 2.2, 3.0, 4.5]]
    p1Tabs = [build_hinge_table_exact(b, envE, 0, Fraction(thr_int))
              for thr_int in [3, 4, 5, 6, 8, 12, 16]]

    # Build excTabs for bStar values needed across uLo ∈ [1/S, qCut/S]
    # Exact cStar = 1 gives bStar = 2*S / (S + 2) which is valid for ALL xLo >= 1 via cStar <= 1!
    # For larger uLo, optimal bStar ≈ 1 + (-ln(1 - uLo)/uLo) ≈ 2 + uLo/2 + uLo^2/3!
    bStar_vals = [Fraction(2 * S_INT, S_INT + 2)]
    for u_pow in range(-14, 0):
        u_test = 2.0 ** u_pow
        if u_test < 0.9:
            c_opt = -flog1p(-u_test) / u_test  # ≈ 1 + u/2 + u^2/3
            # Back off slightly for expUp(s=4) rounding (error ≈ (u*c)^2 / 32)
            c_safe = c_opt - (u_test * c_opt) / 24.0 - 1e-6
            b_safe = 1.0 + c_safe
            q_val = rdown(dyadic_down(b_safe, 16), 16)
            if q_val > 2 and q_val not in bStar_vals:
                bStar_vals.append(q_val)
    for b_f in [2.001, 2.003, 2.007, 2.012, 2.018, 2.025, 2.035, 2.05, 2.075, 2.11, 2.16, 2.23, 2.32, 2.45, 2.65]:
        q_val = dyadic_near(b_f, 12)
        if q_val not in bStar_vals:
            bStar_vals.append(q_val)
    bStar_vals = sorted(set(bStar_vals))
    excTabs = [build_hinge_table_exact(b, envE, 0, bs) for bs in bStar_vals]
    if verbose:
        print(f"[b={b} N={N}] {len(excTabs)} excTabs, {len(nearTabs)} nearTabs, {len(p1Tabs)} p1Tabs in {time.time()-t0:.1f}s", flush=True)

    # Precompute interval endpoints covering [1, qCut] contiguously!
    # Find largest xSmall where pure RouteOnlyA passes on [1, xSmall] (usually xSmall=30..80 with bStar=2!)
    # Then ONE single Bellman interval [xSmall+1, 2^120] (avoids expLow 64-bit underflow!),
    # then geometric grid from 2^120 + 1 up to qCut!
    x_small = 1
    for xs in [2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128]:
        uLo_s = Fraction(1, S_INT); uHi_s = Fraction(xs, S_INT)
        bLo_s = (1 - uLo_s) ** 2; bHi_s = (1 - Fraction(1, S_INT)) * (1 - uHi_s) ** 2
        iv_s = dict(xLo=1, xHi=xs, useBellman=False, useMulDelta=False, excIdx=0,
                    nearIdx=len(nearTabs), p1Idx=len(p1Tabs), bLo=bLo_s, bHi=bHi_s,
                    rCap=Fraction(0), covCap=Fraction(0), jDel=0, candChoices=[])
        ok_s, _ = check_interval_q(b, N, envE, envD, excTabs, nearTabs, p1Tabs, deltaCands, iv_s)
        if ok_s:
            x_small = xs
        else:
            break
    grid_pts = [x_small, 1 << 120, 1 << 126, 1 << 129, 1 << 131]
    x_cur = 1 << 131
    while x_cur < qCut:
        u_cur = x_cur / S_FLT
        if u_cur < 2 ** -10:
            step = 2.0 ** 0.5
        elif u_cur < 2 ** -5:
            step = 2.0 ** 0.125
        elif u_cur < 2 ** -3:
            step = 2.0 ** 0.25
        else:
            step = 2.0 ** 0.5
        x_nxt = min(qCut, int(round(x_cur * step)))
        if x_nxt <= x_cur:
            x_nxt = min(qCut, x_cur + 1)
        grid_pts.append(x_nxt)
        x_cur = x_nxt
    grid_pts = sorted(set(x for x in grid_pts if 1 <= x <= qCut))
    if grid_pts[-1] != qCut:
        grid_pts.append(qCut)

    # Turn into contiguous inclusive intervals [xLo, xHi]
    raw_ivs = []
    cur = 1
    for g in grid_pts:
        if g < cur:
            continue
        raw_ivs.append((cur, g))
        cur = g + 1
    assert raw_ivs[0][0] == 1 and raw_ivs[-1][1] == qCut

    # Precompute float tables for instant pre-scoring!
    cellP_E_f = [float(p) for p in envE['cellP']]
    cellPLo_D_f = [float(p) for p in envD['cellPLo']]
    exc_h_f = [[float(ch['val']) for ch in et['certs']] for et in excTabs]
    exc_bStar_f = [float(et['thr']) for et in excTabs]
    near_h_sum_f = [sum(cellP_E_f[i] * float(nt['certs'][i]['val']) for i in range(len(cellP_E_f))) for nt in nearTabs]
    p1_h_sum_f = [sum(cellP_E_f[i] * float(pt['certs'][i]['val']) for i in range(len(cellP_E_f))) for pt in p1Tabs]
    tailE_f = float(envE['tail']); tailD_f = float(envD['tail'])
    meanP_E_f = float(envE['meanPTot']) / (1.0 - tailE_f)
    meanC_E_f = float(envE['meanCTot']) / (1.0 - tailE_f)
    restProb_E_f = float(envE['restProb']); restP_E_f = float(envE['restP']); restC_E_f = float(envE['restC'])

    def solve_interval(xLo, xHi):
        uLo = Fraction(xLo, S_INT)
        uHi = Fraction(xHi, S_INT)
        uLo_f = xLo / S_FLT; uHi_f = xHi / S_FLT
        Msc = scan_mb(b)
        lmaxHi = lmax_b(b, xHi)
        denHi = S_Q - Fraction(xHi + (1 << 32) + (Msc - 1) * lmaxHi)
        lwHi = Fraction(2 * Msc - 1) / (Fraction(Msc) * denHi)
        pfLo = 1 - Fraction(1) / (S_Q - Fraction(xHi))
        wMinArg = Fraction(2 * xHi) / (S_Q - Fraction(xHi) - 1)
        wMinLo = Fraction(1) / exp_up(wMinArg, 4, 64)
        ccArg = Fraction(xHi * (V + 1)) / (S_Q - Fraction(V + 1))
        ccLo = Fraction(1) / exp_up(ccArg, 4, 64)
        l0 = Fraction(N, 1 << b) + Fraction(2 * xHi + (Msc - 1) * lmaxHi, S_INT) + uHi

        # Exact bLo and bHi: max of Bernoulli (exact for tiny x) and expUp(s=10) (tight for large x)!
        bLo_ber = (1 - uLo) * (1 - uLo)
        bLo_exp = rdown((1 - uLo) / exp_up(Fraction(xLo) / (S_Q - 1), 10, 64), 56)
        bLo = bLo_ber if bLo_ber >= bLo_exp else bLo_exp
        bHi_ber = (1 - Fraction(1, S_INT)) * (1 - uHi) * (1 - uHi)
        bHi_exp = rdown((1 - Fraction(1, S_INT)) * (1 - uHi) / exp_up(Fraction(xHi) / (S_Q - 1), 10, 64), 56)
        bHi = bHi_ber if bHi_ber >= bHi_exp else bHi_exp

        # Pick best valid excIdx (float pre-score all valid excTabs, then check top 2 exactly!)
        valid_exc = []
        for idx, et in enumerate(excTabs):
            bs = et['thr']
            cs = bs / (1 - bs / S_Q) - 1
            if cs >= 0 and uLo * cs < 16 and (cs <= 1 or (1 - uLo) * exp_up(uLo * cs, 4, 64) <= 1):
                valid_exc.append(idx)
        assert valid_exc, f"No valid excTab for xLo={xLo}"

        bLoUb_f = (1.0 - uLo_f) * fexp(-uLo_f)
        exc_scores = []
        for idx in valid_exc:
            bs_f = exc_bStar_f[idx]
            ec = 0.0
            for i, p in enumerate(cellP_E_f):
                a0 = exc_h_f[idx][i] / (S_FLT - bs_f)
                lin = xLo * a0
                expB = -fexpm1(-lin) if lin < 50.0 else 1.0
                ec += p * min(lin, expB)
            er = min(bLoUb_f * restProb_E_f, uLo_f * restP_E_f)
            exc_rat_f = ((bLoUb_f * ec + er) / (1.0 - tailE_f)) / (2.0 * uLo_f)
            exc_scores.append((exc_rat_f, idx))
        exc_scores.sort()
        top_exc = [idx for _, idx in exc_scores[:2]]

        best_iv = None
        best_ok = False
        best_margin = Fraction(999)

        # Try pure RouteOnlyA on top 2 excTabs
        for excIdx in top_exc:
            iv = dict(xLo=xLo, xHi=xHi, useBellman=False, useMulDelta=False,
                      excIdx=excIdx, nearIdx=len(nearTabs), p1Idx=len(p1Tabs),
                      bLo=bLo, bHi=bHi, rCap=Fraction(0), covCap=Fraction(0), jDel=0,
                      candChoices=[])
            ok, margin = check_interval_q(b, N, envE, envD, excTabs, nearTabs, p1Tabs, deltaCands, iv)
            if (ok and not best_ok) or (ok == best_ok and margin < best_margin):
                best_ok = ok; best_margin = margin; best_iv = iv
            if ok and margin < Fraction(-1, 200):
                return True, iv, margin

        if best_ok:
            return True, best_iv, best_margin
        if xLo < 2:
            return False, best_iv, best_margin

        # Float pre-score all Bellman combinations, then verify top 3 in exact Fraction!
        dcap = bHi / 1261
        rCap_bp = min(Fraction(1, 2) * (1 - Fraction(1, S_INT)) * pfLo, pfLo * ccLo) - Fraction(3, 1261)
        rCap_max_global = min(Fraction(1), rCap_bp)
        bLo_f = float(bLo); bHi_f = float(bHi); dcap_f = float(dcap); lwHi_f = float(lwHi)
        loss_f = (1.0 - bLo_f) / (2.0 * uLo_f)
        exc_best_f = exc_scores[0][0]
        excIdx_best = top_exc[0]
        gNew_f = (lwHi_f / 2.0) * (meanP_E_f + meanC_E_f * dcap_f)
        p2_f = (uHi_f * lwHi_f / 2.0) * meanP_E_f

        tab_pairs = [(len(nearTabs), len(p1Tabs))] + [(ni, pi) for ni in range(len(nearTabs)) for pi in range(len(p1Tabs))]
        r_grid = [dyadic_near(r, 10) for r in [0.497, 0.48, 0.42, 0.34, 0.26, 0.20, 0.14, 0.09, 0.05]]

        bell_cands = []
        for ni, pi in tab_pairs:
            useTabs = ni < len(nearTabs) and pi < len(p1Tabs)
            c0Thr = nearTabs[ni]['thr'] if useTabs else Fraction(0)
            p1Thr = p1Tabs[pi]['thr'] if useTabs else Fraction(0)
            covCap = rup(l0 + (uHi / Fraction(1 << A)) * c0Thr, 40)
            if covCap > 1:
                continue
            sCap_max1 = wMinLo * pfLo * bHi - covCap - 2 * dcap
            sCap_max2 = wMinLo * pfLo * (1 - uHi * p1Thr) - covCap - 2 * dcap
            sCap_max = min(sCap_max1, sCap_max2)
            if sCap_max <= 0:
                continue
            rCap_lim = min(rCap_max_global, rdown(sCap_max / bHi, 20))
            if rCap_lim <= 0:
                continue
            nh_f = ((near_h_sum_f[ni] + restC_E_f) / (1.0 - tailE_f)) if useTabs else meanC_E_f
            p1h_f = ((p1_h_sum_f[pi] + restP_E_f) / (1.0 - tailE_f)) if useTabs else meanP_E_f
            hRat_f = ((uHi_f / TWO_A) * nh_f + uHi_f * p1h_f) / 2.0
            covRat_f = (float(covCap) / 2.0) * (uHi_f * meanP_E_f)
            r_tries = sorted(set([rCap_lim] + [r for r in r_grid if r <= rCap_lim]), reverse=True)
            for rCap_try in r_tries:
                dlbPois_f = 0.0
                max_arg = 0.0
                choices_raw = []
                for ci in range(len(envD['cells'])):
                    best_j = None; best_sc = 0.0; best_arg = 0.0
                    for j, dc in cands_by_cell[ci]:
                        if dc['rEff'] <= rCap_try:
                            arg_f = ((xHi - 1) / S_FLT) * float(dc['rEff'] / dc['m0'])
                            sc = float(dc['mNet']) * (-fexpm1(-arg_f))
                            if sc > best_sc:
                                best_sc = sc; best_j = j; best_arg = arg_f
                    choices_raw.append(best_j)
                    if best_j is not None:
                        dlbPois_f += cellPLo_D_f[ci] * bHi_f * best_sc
                        if best_arg > max_arg: max_arg = best_arg
                dcapRat_f = min(dcap_f / (2.0 * uLo_f), float(rCap_try) * bHi_f / 2.0)
                dlbPos_f = ((xLo - 1) / xLo) * (dlbPois_f / (2.0 * ((xHi - 1) / S_FLT)))
                dlb_mul_f = dlbPos_f / (1.0 - tailD_f) - dcapRat_f * (tailD_f / (1.0 - tailD_f))
                dlb_add_f = dlbPos_f - dcapRat_f * tailD_f
                useMul = dlb_mul_f >= dlb_add_f
                dlb_f = max(dlb_mul_f, dlb_add_f)
                if dlb_f <= 0:
                    continue
                tot_f = loss_f - dlb_f + exc_best_f + covRat_f + hRat_f + gNew_f + p2_f
                bell_cands.append((tot_f, ni, pi, covCap, rCap_try, useMul, max_arg, choices_raw))

        bell_cands.sort(key=lambda z: z[0])
        for _, ni, pi, covCap, rCap_try, useMul, max_arg, choices_raw in bell_cands[:3]:
            jDel = max(8, min(40, int(math.ceil(3.2 * max_arg + 10))))
            for excIdx in top_exc[:1]:
                iv = dict(xLo=xLo, xHi=xHi, useBellman=True, useMulDelta=useMul,
                          excIdx=excIdx, nearIdx=ni, p1Idx=pi,
                          bLo=bLo, bHi=bHi, rCap=rCap_try, covCap=covCap, jDel=jDel,
                          candChoices=choices_raw)
                ok, margin = check_interval_q(b, N, envE, envD, excTabs, nearTabs, p1Tabs, deltaCands, iv)
                if (ok and not best_ok) or (ok == best_ok and margin < best_margin):
                    best_ok = ok; best_margin = margin; best_iv = iv
                if ok and margin < Fraction(-1, 500):
                    return True, iv, margin
        return best_ok, best_iv, best_margin

    # Solve all intervals (adaptively subdivide only large-x intervals if needed, max depth 4!)
    final_ivs = []
    worst_margin = Fraction(-999)
    worst_iv = None
    stack = [(xLo, xHi, 0) for xLo, xHi in reversed(raw_ivs)]
    while stack:
        xLo, xHi, depth = stack.pop()
        ok, iv, margin = solve_interval(xLo, xHi)
        if not ok and depth < 4 and xLo >= (1 << 100) and (xHi / max(1, xLo)) > 1.015:
            mid = int(math.isqrt(xLo * xHi))
            if xLo < mid < xHi:
                stack.append((mid + 1, xHi, depth + 1))
                stack.append((xLo, mid, depth + 1))
                continue
        final_ivs.append((ok, iv, margin))
        if margin > worst_margin:
            worst_margin = margin; worst_iv = (xLo, xHi, iv['useBellman'] if iv is not None else None)

    all_ok = all(ok for ok, _, _ in final_ivs)
    if verbose:
        n_fail = sum(1 for ok, _, _ in final_ivs if not ok)
        print(f"[b={b} N={N}] {len(final_ivs)} intervals, all_ok={all_ok} (fails={n_fail}), "
              f"worst_margin={float(worst_margin):+.5f} at {worst_iv} ({time.time()-t0:.1f}s)", flush=True)
    if not all_ok:
        return None, float(worst_margin), worst_iv

    # Prune unused tabs and unused deltaCands so Lean kernel checking is ultra-fast!
    ivs_only = [iv for _, iv, _ in final_ivs]
    used_exc = sorted(set(iv['excIdx'] for iv in ivs_only))
    exc_map = {old: new for new, old in enumerate(used_exc)}
    excTabs_p = [excTabs[i] for i in used_exc]

    used_near = sorted(set(iv['nearIdx'] for iv in ivs_only if iv['useBellman'] and iv['nearIdx'] < len(nearTabs)))
    near_map = {old: new for new, old in enumerate(used_near)}
    nearTabs_p = [nearTabs[i] for i in used_near]

    used_p1 = sorted(set(iv['p1Idx'] for iv in ivs_only if iv['useBellman'] and iv['p1Idx'] < len(p1Tabs)))
    p1_map = {old: new for new, old in enumerate(used_p1)}
    p1Tabs_p = [p1Tabs[i] for i in used_p1]

    used_dc = sorted(set(j for iv in ivs_only if iv['useBellman'] for j in iv['candChoices'] if j is not None))
    dc_map = {old: new for new, old in enumerate(used_dc)}
    deltaCands_p = [deltaCands[i] for i in used_dc]

    ivs_p = []
    for iv in ivs_only:
        iv2 = dict(iv)
        iv2['excIdx'] = exc_map[iv['excIdx']]
        if iv['useBellman'] and iv['nearIdx'] < len(nearTabs) and iv['p1Idx'] < len(p1Tabs):
            iv2['nearIdx'] = near_map[iv['nearIdx']]
            iv2['p1Idx'] = p1_map[iv['p1Idx']]
        else:
            iv2['nearIdx'] = len(nearTabs_p)
            iv2['p1Idx'] = len(p1Tabs_p)
        if iv['useBellman']:
            iv2['candChoices'] = [None if j is None else dc_map[j] for j in iv['candChoices']]
        else:
            iv2['candChoices'] = []
        ivs_p.append(iv2)

    # Full exact re-verification after pruning!
    cur = 1
    for iv in ivs_p:
        assert iv['xLo'] <= cur <= iv['xHi'], f"Cover gap at {cur} vs {iv['xLo']}..{iv['xHi']}"
        cur = iv['xHi'] + 1
        ok, _ = check_interval_q(b, N, envE, envD, excTabs_p, nearTabs_p, p1Tabs_p, deltaCands_p, iv)
        assert ok, f"Pruned interval failed: {iv['xLo']}..{iv['xHi']}"
    assert qCut < cur

    cert = dict(
        b=b, N=N, qCut=qCut,
        envExc=envE, envDelta=envD,
        excTabs=excTabs_p, nearTabs=nearTabs_p, p1Tabs=p1Tabs_p,
        deltaCands=deltaCands_p, intervals=ivs_p,
    )
    if verbose:
        print(f"[b={b} N={N}] PRUNED & VERIFIED: excTabs={len(excTabs_p)}, nearTabs={len(nearTabs_p)}, "
              f"p1Tabs={len(p1Tabs_p)}, deltaCands={len(deltaCands_p)}, intervals={len(ivs_p)}", flush=True)
    return cert, float(worst_margin), worst_iv


# ---- Lean emitter ----

def fmt_q(x: Fraction) -> str:
    x = Fraction(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"(({x.numerator} : ℚ) / {x.denominator})"

def fmt_chernoff(ch) -> str:
    return (f"⟨{ch['mode']}, {fmt_q(ch['t'])}, {ch['sM']}, {ch['jE']}, "
            f"{fmt_q(ch['mSm'])}, {fmt_q(ch['m6'])}, {fmt_q(ch['m7'])}, "
            f"{fmt_q(ch['m8'])}, {fmt_q(ch['m9'])}, {fmt_q(ch['negVal'])}, {fmt_q(ch['val'])}⟩")

def fmt_env(env) -> str:
    cells_s = ", ".join(f"({c[0]}, {c[1]}, {c[2]}, {c[3]})" for c in env['cells'])
    pW_s = ", ".join(fmt_q(x) for x in env['pW'])
    pWLo_s = ", ".join(fmt_q(x) for x in env['pWLo'])
    cP_s = ", ".join(fmt_q(x) for x in env['cellP'])
    cPLo_s = ", ".join(fmt_q(x) for x in env['cellPLo'])
    return (f"{{\n"
            f"  kMax := {env['kMax']}\n"
            f"  mu := {fmt_q(env['mu'])}\n"
            f"  jExp := {env['jExp']}\n"
            f"  sExp := {env['sExp']}\n"
            f"  jTail := {env['jTail']}\n"
            f"  pW := [{pW_s}]\n"
            f"  pWLo := [{pWLo_s}]\n"
            f"  pSmHi := {fmt_q(env['pSmHi'])}\n"
            f"  pSmLo := {fmt_q(env['pSmLo'])}\n"
            f"  tail := {fmt_q(env['tail'])}\n"
            f"  cells := [{cells_s}]\n"
            f"  cellP := [{cP_s}]\n"
            f"  cellPLo := [{cPLo_s}]\n"
            f"  restProb := {fmt_q(env['restProb'])}\n"
            f"  meanPTot := {fmt_q(env['meanPTot'])}\n"
            f"  meanCTot := {fmt_q(env['meanCTot'])}\n"
            f"  restP := {fmt_q(env['restP'])}\n"
            f"  restC := {fmt_q(env['restC'])}\n"
            f"}}")

def fmt_hinge_tab(tab) -> str:
    cs = ",\n    ".join(fmt_chernoff(ch) for ch in tab['certs'])
    return f"{{\n  thr := {fmt_q(tab['thr'])}\n  certs := [\n    {cs}]\n}}"

def fmt_dc(dc) -> str:
    return (f"{{\n"
            f"  cellIdx := {dc['cellIdx']}\n"
            f"  pLo := {fmt_q(dc['pLo'])}\n"
            f"  z0 := {fmt_q(dc['z0'])}\n"
            f"  rEff := {fmt_q(dc['rEff'])}\n"
            f"  m0 := {fmt_q(dc['m0'])}\n"
            f"  mNet := {fmt_q(dc['mNet'])}\n"
            f"  eP := {fmt_chernoff(dc['eP'])}\n"
            f"  eZ := {fmt_chernoff(dc['eZ'])}\n"
            f"  pCut := {fmt_chernoff(dc['pCut'])}\n"
            f"}}")

def fmt_iv(iv) -> str:
    chs = ", ".join("none" if j is None else f"some {j}" for j in iv['candChoices'])
    ub = "true" if iv['useBellman'] else "false"
    um = "true" if iv['useMulDelta'] else "false"
    return (f"{{\n"
            f"  xLo := {iv['xLo']}\n"
            f"  xHi := {iv['xHi']}\n"
            f"  useBellman := {ub}\n"
            f"  useMulDelta := {um}\n"
            f"  excIdx := {iv['excIdx']}\n"
            f"  nearIdx := {iv['nearIdx']}\n"
            f"  p1Idx := {iv['p1Idx']}\n"
            f"  bLo := {fmt_q(iv['bLo'])}\n"
            f"  bHi := {fmt_q(iv['bHi'])}\n"
            f"  rCap := {fmt_q(iv['rCap'])}\n"
            f"  covCap := {fmt_q(iv['covCap'])}\n"
            f"  jDel := {iv['jDel']}\n"
            f"  candChoices := [{chs}]\n"
            f"}}")


def emit_unified_lean(cert, out_dir: str, mod_prefix: str, tag: str, cover_info):
    """Emit parallelizable Lean modules under out_dir and a top-level file."""
    os.makedirs(out_dir, exist_ok=True)
    b = cert['b']; N = cert['N']; qCut = cert['qCut']

    # Helper to split list into chunks
    def chunks(lst, sz):
        return [lst[i:i + sz] for i in range(0, len(lst), sz)] or [[]]

    # One hinge table per module; the kernel checks each table in `HINGE_PARTS_CELLS`-cell ranges, one
    # declaration per range (`checkHingeCells`), and each interval module checks `IV_PER_DECL`-interval chunks
    # in separate declarations: the kernel frees its caches between declarations, so a module holds the
    # terms of fewer cells or intervals at once (peak memory), at no cost in time.
    exc_chunks = chunks(cert['excTabs'], 1)
    near_chunks = chunks(cert['nearTabs'], 1)
    p1_chunks = chunks(cert['p1Tabs'], 1)
    dc_chunks = chunks(cert['deltaCands'], 12)
    iv_chunks = chunks(cert['intervals'], IV_PER_DECL)
    iv_mods = chunks(list(range(len(iv_chunks))), IV_DECLS_PER_MODULE)
    n_cells = len(cert['envExc']['cells'])
    n_parts = max(1, -(-n_cells // HINGE_PARTS_CELLS))
    cell_parts = [(n_cells * i // n_parts, n_cells * (i + 1) // n_parts) for i in range(n_parts)]
    cert_header = [
        "module", "", f"public import {mod_prefix}.UData", "",
        "@[expose] public section", "",
        "namespace leanSphincs.Security.Unified", "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false", "",
    ]

    def hinge_lines(lst: str, var: int, n_tabs: int):
        """The check of the hinge-table list `lst` (`var` 0 or 1) against `envExc`: by cell ranges for one table."""
        stmt = f"{lst}.all (checkHingeTable {D} {H} {b} {K} {A} {var} envExc_{tag}) = true"
        if n_tabs != 1:
            return [f"theorem {lst}_ok : {stmt} := by decide +kernel"]
        tab = f"({lst}.getD 0 ⟨0, []⟩)"
        lines, pf = [], None
        for pi, (lo, hi) in enumerate(cell_parts):
            nm = f"{lst}_c{pi}"
            lines.append(f"theorem {nm} : checkHingeCells {D} {H} {b} {K} {A} {var} envExc_{tag} {tab} {lo} {hi - lo} "
                         f"= true := by decide +kernel")
            pf = nm if pf is None else f"(checkHingeCells_append {pf} {nm})"
        lines += [
            f"theorem {lst}_ok : {stmt} :=",
            f"  hingeTables_one_of_cells {n_cells} (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            f"    {pf}",
        ]
        return lines

    # 1. Data.lean (all data definitions, zero proof checks!)
    data_lines = [
        "module",
        "",
        "public import Proof.Checkers.Unified",
        "",
        "@[expose] public section",
        "",
        "namespace leanSphincs.Security.Unified",
        "",
        "set_option exponentiation.threshold 512",
        "",
        f"def envExc_{tag} : PoisEnvCert :=\n{fmt_env(cert['envExc'])}\n",
        f"def envDelta_{tag} : PoisEnvCert :=\n{fmt_env(cert['envDelta'])}\n",
    ]
    for ci, ch in enumerate(exc_chunks):
        body = ",\n".join(fmt_hinge_tab(t) for t in ch)
        data_lines.append(f"def excTabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
    exc_concat = " ++ ".join(f"excTabs_{tag}_{ci}" for ci in range(len(exc_chunks)))
    data_lines.append(f"def excTabs_{tag} : List HingeTableCert := {exc_concat}\n")

    for ci, ch in enumerate(near_chunks):
        body = ",\n".join(fmt_hinge_tab(t) for t in ch)
        data_lines.append(f"def nearTabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
    near_concat = " ++ ".join(f"nearTabs_{tag}_{ci}" for ci in range(len(near_chunks)))
    data_lines.append(f"def nearTabs_{tag} : List HingeTableCert := {near_concat}\n")
    for ci, ch in enumerate(p1_chunks):
        body = ",\n".join(fmt_hinge_tab(t) for t in ch)
        data_lines.append(f"def p1Tabs_{tag}_{ci} : List HingeTableCert := [\n{body}]\n")
    p1_concat = " ++ ".join(f"p1Tabs_{tag}_{ci}" for ci in range(len(p1_chunks)))
    data_lines.append(f"def p1Tabs_{tag} : List HingeTableCert := {p1_concat}\n")

    for ci, ch in enumerate(dc_chunks):
        body = ",\n".join(fmt_dc(dc) for dc in ch)
        data_lines.append(f"def deltaCands_{tag}_{ci} : List DeltaCandCert := [\n{body}]\n")
    dc_concat = " ++ ".join(f"deltaCands_{tag}_{ci}" for ci in range(len(dc_chunks)))
    data_lines.append(f"def deltaCands_{tag} : List DeltaCandCert := {dc_concat}\n")

    for ci, ch in enumerate(iv_chunks):
        body = ",\n".join(fmt_iv(iv) for iv in ch)
        data_lines.append(f"def intervals_{tag}_{ci} : List IntervalCert := [\n{body}]\n")
    iv_concat = " ++ ".join(f"intervals_{tag}_{ci}" for ci in range(len(iv_chunks)))
    data_lines.append(f"def intervals_{tag} : List IntervalCert := {iv_concat}\n")

    data_lines.append(
        f"def cert_{tag} : UnifiedCert where\n"
        f"  qCut := {qCut}\n"
        f"  envExc := envExc_{tag}\n"
        f"  envDelta := envDelta_{tag}\n"
        f"  excTabs := excTabs_{tag}\n"
        f"  nearTabs := nearTabs_{tag}\n"
        f"  p1Tabs := p1Tabs_{tag}\n"
        f"  deltaCands := deltaCands_{tag}\n"
        f"  intervals := intervals_{tag}\n"
    )
    data_lines.append("end leanSphincs.Security.Unified\n")
    with open(os.path.join(out_dir, "UData.lean"), "w") as f:
        f.write("\n".join(data_lines))

    # 2. UEnv.lean (checkPoisEnv for envExc, envDelta, checkIntervalsCover)
    env_lines = [
        "module",
        "",
        f"public import {mod_prefix}.UData",
        "",
        "@[expose] public section",
        "",
        "namespace leanSphincs.Security.Unified",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        "",
        f"theorem envExc_{tag}_ok : checkPoisEnv {D} {H} {b} {K} {A} {N} envExc_{tag} = true := by decide +kernel",
        f"theorem envDelta_{tag}_ok : checkPoisEnv {D} {H} {b} {K} {A} {N} envDelta_{tag} = true := by decide +kernel",
        f"theorem cover_{tag}_ok : checkIntervalsCover {qCut} 1 intervals_{tag} = true := by decide +kernel",
        "",
        "end leanSphincs.Security.Unified",
    ]
    with open(os.path.join(out_dir, "UEnv.lean"), "w") as f:
        f.write("\n".join(env_lines) + "\n")

    submods = [f"{mod_prefix}.UData", f"{mod_prefix}.UEnv"]

    # 2b. UNear{ci}.lean
    for ci, ch in enumerate(near_chunks):
        mname = f"UNear{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = cert_header + hinge_lines(f"nearTabs_{tag}_{ci}", 1, len(ch)) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 2c. UP1{ci}.lean
    for ci, ch in enumerate(p1_chunks):
        mname = f"UP1_{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = cert_header + hinge_lines(f"p1Tabs_{tag}_{ci}", 0, len(ch)) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 3. UExc{ci}.lean
    for ci, ch in enumerate(exc_chunks):
        mname = f"UExc{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = cert_header + hinge_lines(f"excTabs_{tag}_{ci}", 0, len(ch)) + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 4. UCands{ci}.lean
    for ci in range(len(dc_chunks)):
        mname = f"UCands{ci}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = [
            "module", "", f"public import {mod_prefix}.UData", "",
            "@[expose] public section", "",
            "namespace leanSphincs.Security.Unified", "",
            "set_option maxRecDepth 1000000",
            "set_option maxHeartbeats 0",
            "set_option Elab.async false", "",
            f"theorem deltaCands_{tag}_{ci}_ok : deltaCands_{tag}_{ci}.all (checkDeltaCand {D} {H} {b} {K} {A} envDelta_{tag}) = true := by decide +kernel",
            "", "end leanSphincs.Security.Unified",
        ]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 5. UIvs{ci}.lean
    for mi, cis in enumerate(iv_mods):
        mname = f"UIvs{mi}"
        submods.append(f"{mod_prefix}.{mname}")
        lines = cert_header + [
            f"theorem intervals_{tag}_{ci}_ok : intervals_{tag}_{ci}.all (checkInterval {D} {V} {H} {b} {K} {A} {N} envExc_{tag} envDelta_{tag} excTabs_{tag} nearTabs_{tag} p1Tabs_{tag} deltaCands_{tag}) = true := by decide +kernel"
            for ci in cis] + ["", "end leanSphincs.Security.Unified"]
        with open(os.path.join(out_dir, f"{mname}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # 6. Combine in UCheck.lean (left-associative fold matching Lean's left-assoc `++`)
    def fold_append(names):
        res = names[0]
        for nm in names[1:]:
            res = f"(list_all_append {res} {nm})"
        return res

    exc_all_pf = fold_append([f"excTabs_{tag}_{ci}_ok" for ci in range(len(exc_chunks))])
    near_all_pf = fold_append([f"nearTabs_{tag}_{ci}_ok" for ci in range(len(near_chunks))])
    p1_all_pf = fold_append([f"p1Tabs_{tag}_{ci}_ok" for ci in range(len(p1_chunks))])
    dc_all_pf = fold_append([f"deltaCands_{tag}_{ci}_ok" for ci in range(len(dc_chunks))])
    iv_all_pf = fold_append([f"intervals_{tag}_{ci}_ok" for ci in range(len(iv_chunks))])

    check_lines = ["module", ""] + [f"public import {m}" for m in submods] + [
        "", "@[expose] public section", "",
        "namespace leanSphincs.Security.Unified", "",
        "set_option maxHeartbeats 0", "",
        f"theorem cert_{tag}_ok : checkUnifiedCert {D} {V} {H} {b} {K} {A} {N} cert_{tag} = true :=",
        f"  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)",
        f"    envExc_{tag}_ok envDelta_{tag}_ok",
        f"    {exc_all_pf}",
        f"    {near_all_pf}",
        f"    {p1_all_pf}",
        f"    {dc_all_pf}",
        f"    cover_{tag}_ok",
        f"    {iv_all_pf}",
        "", "end leanSphincs.Security.Unified",
    ]
    with open(os.path.join(out_dir, "UCheck.lean"), "w") as f:
        f.write("\n".join(check_lines) + "\n")
    return submods

# ---- Top-level wrappers (H28.lean, H28/B28.lean, H28/B20.lean, LifetimesH28.lean) ----

H28_TEXT = """module

public import Proof.Certificates.H28.B28
public import Proof.Certificates.H28.B20

/-! Certificates for the FORS lifetimes at 143 bits (generated by `scripts/certificates.py`, checked by the
kernel with `decide +kernel`): total height 28 (layers 18 + 5 + 5, top first; a key keeps the instances
`idx < 2^r`, `2^(r - 10)` leaves of the top layer), FORS with 16 trees of height 10, hash values of
18 bytes, WOTS+C of 36 chains of length 16. The levels of the checks count the adversary's own hash calls
and those of the final verification.

Each kept subtree is proved by the unified Monotone-Poissonization + Cell-Thinning + Bellman checker
(`checkUnifiedCert`, `Checkers/Unified.lean`):
- `H28/B28.lean` (`r = 28`, 32,610,000 signatures) covers the full budget range `1 ≤ x < 2^143` in a
  single unified certificate (`UCheck`, importing `UData`, `UEnv`, `UNear*`, `UP1_*`, `UExc*`, `UCands*`,
  `UIvs*`).
- `H28/B20.lean` (`r = 20`, 340,000 signatures) covers `1 ≤ x ≤ qCut` (`qCut ≈ 2^141.994`) in its unified
  certificate (`UCheck`) and closes `[qCut + 1, 2^143]` with one heavy cover (`HeavyCoverData`,
  `HeavyCover`, checked with cushion `K = 1`). -/
"""

B28_TEXT = """module

public import Proof.Certificates.H28.B28.UCheck
"""

B20_TEXT = """module

public import Proof.Certificates.H28.B20.UCheck
public import Proof.Certificates.H28.B20.HeavyCover
"""

LIFETIMES_H28_TEXT = """module

public import Proof.Own.Closing
public import Proof.Certificates.H28

@[expose] public section

/-! Proofs of the lifetimes at 143 bits of the key of height 28, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 814) / 2^143`, where 814 is the
812 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every
`Params` with the key's fields and applies the unified Monotone-Poissonization + Cell-Thinning + Bellman
closing theorem of `Own/Closing.lean` to the certificates of `Certificates/H28.lean`. -/

namespace leanSphincs.LifetimesH28

open Security ForsPotential

/-- Every instance kept, 32,610,000 signatures. -/
theorem kept28_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 144)
    (hv : numChains ≤ 36) (hnb : EncodingCode.neighborBound + 1 = 1261)
    (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 812) (hN : signatureLimit = 32610000) :
    SecurityBits P 143 814 := by
  have h := @det_bitsUnifiedFull P hb0 144 36 28 28 16 10 32610000 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h28_b28 Unified.cert_h28_b28_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 340,000 signatures. -/
theorem kept20_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 144)
    (hv : numChains ≤ 36) (hnb : EncodingCode.neighborBound + 1 = 1261)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 812) (hN : signatureLimit = 340000) :
    SecurityBits P 143 814 := by
  have h := @det_bitsUnified P hb0 144 36 28 20 16 10 340000 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h28_b20 Unified.cert_h28_b20_ok [] [H0.coverh_h28_b20_0] H0.covers_h28_b20_ok
  rwa [hV] at h

end leanSphincs.LifetimesH28
"""


def _write_file(path: str, text: str) -> str:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    return path


def _run_unified_task(args):
    b, N, qCut, d_exc, d_del, min_pcell, out_dir, mod_prefix, tag = args
    t0 = time.time()
    cert, wm, _ = build_cert_for(b, N, qCut, d_exc=d_exc, d_del=d_del, min_pcell=min_pcell, verbose=True)
    assert cert is not None, f"Failed to build unified cert for b={b} N={N} (wm={wm})"
    submods = emit_unified_lean(cert, out_dir, mod_prefix, tag, None)
    return (f"unified b{b}", len(submods) + 1, time.time() - t0, wm)


def _run_heavy_task(args):
    b, N, qstart, out_dir, mod_prefix, tag = args
    t0 = time.time()
    paths = emit_heavy_cover(b, N, qstart, out_dir, mod_prefix, tag)
    return (f"heavy   b{b}", len(paths), time.time() - t0, 0.0)


def regen(root: str, jobs: int):
    """Regenerate every certificate file used by the build under `root`.

    Writes only the files it generates (never removes whole directories).
    """
    t0 = time.time()
    cert_root = os.path.join(root, "Proof", "Certificates", "H28")
    os.makedirs(cert_root, exist_ok=True)

    unified_tasks = []
    heavy_tasks = []
    for b, N, qCut, d_exc, d_del, min_pcell, has_heavy in PROFILES:
        sub = f"B{b}"
        out_dir = os.path.join(cert_root, sub)
        mod_prefix = f"Proof.Certificates.H28.{sub}"
        tag = f"h28_b{b}"
        unified_tasks.append((b, N, qCut, d_exc, d_del, min_pcell, out_dir, mod_prefix, tag))
        if has_heavy:
            heavy_tasks.append((b, N, qCut + 1, out_dir, mod_prefix, tag))

    n_tasks = len(unified_tasks) + len(heavy_tasks)
    results = []
    if jobs > 1 and n_tasks > 1:
        with ProcessPoolExecutor(max_workers=min(jobs, n_tasks)) as ex:
            futs = [ex.submit(_run_unified_task, t) for t in unified_tasks]
            futs += [ex.submit(_run_heavy_task, t) for t in heavy_tasks]
            for fut in futs:
                results.append(fut.result())
    else:
        for t in unified_tasks:
            results.append(_run_unified_task(t))
        for t in heavy_tasks:
            results.append(_run_heavy_task(t))

    _write_file(os.path.join(root, "Proof", "Certificates", "H28.lean"), H28_TEXT)
    _write_file(os.path.join(cert_root, "B28.lean"), B28_TEXT)
    _write_file(os.path.join(cert_root, "B20.lean"), B20_TEXT)
    _write_file(os.path.join(root, "Proof", "LifetimesH28.lean"), LIFETIMES_H28_TEXT)

    total_files = 4 + sum(n for _, n, _, _ in results)
    for label, n, dt, wm in results:
        extra = f" (wm={wm:+.6f})" if label.startswith("unified") else ""
        print(f"  {label}: {n} files in {dt:.1f}s{extra}", flush=True)
    print(f"written {total_files} files under {root} in {time.time() - t0:.1f}s wall", flush=True)


if __name__ == "__main__":
    argv = sys.argv[1:]
    jobs = os.cpu_count() or 1
    if "--jobs" in argv:
        i = argv.index("--jobs")
        jobs = int(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    if not argv:
        sys.exit(__doc__)
    cmd = argv[0]
    if cmd == "regen" and len(argv) <= 2:
        regen(argv[1] if len(argv) > 1 else ROOT, jobs)
    elif cmd == "probe" and len(argv) >= 3:
        b = int(argv[1])
        N = int(argv[2])
        qCut = int(argv[3]) if len(argv) > 3 else (1 << 140)
        d_exc = float(argv[4]) if len(argv) > 4 else 2.6
        d_del = float(argv[5]) if len(argv) > 5 else 3.1
        min_p = float(argv[6]) if len(argv) > 6 else 2e-7
        build_cert_for(b, N, qCut, d_exc=d_exc, d_del=d_del, min_pcell=min_p, verbose=True)
    else:
        sys.exit(__doc__)
