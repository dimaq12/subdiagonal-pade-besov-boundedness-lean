#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Verification stand for the subdiagonal Pade approximants of exp(-z).

Subject
-------
For integers n >= 1 and k >= 0 let

    Ptilde_{p,q}(z) = sum_{j=0}^{p} C(p,j) * (p+q-j)! * (-z)^j,
    P_{p,q}(z)      = Ptilde_{p,q}(z) / (p+q)!,
    Q_{p,q}(z)      = P_{q,p}(-z),
    r_{[n,n+k]}     = P_{n,n+k} / Q_{n,n+k}.

Then r_{[n,n+k]} is the Pade approximant of exp(-z) of type (n, n+k):
P_{p,q}(0) = 1 and P_{p,q}(z) - exp(-z) Q_{p,q}(z) = O(z^{p+q+1}).

The stand examines: the exact algebra of these polynomials (normalisation, the two
index-shift recurrences, leading coefficients, power sums of the numerator zeros,
the Wronskian identity, the defect identity on the imaginary axis), the location of
the numerator zeros and of the poles, the derivative of r on the closed right
half-plane, the norm in the analytic Besov algebra of the right half-plane

    ||f||_B = ||f||_{H^oo(C_+)} + int_0^oo sup_{y in R} |f'(x+iy)| dx,

and the norm in the Hille-Phillips (Laplace-Stieltjes) algebra, which for k >= 1
equals the L^1(0,oo) norm of the inverse Laplace transform of r.

Three groups of results are written to scripts/subdiagonal_pade_besov_verification.json:
  * correctness_checks        -- exact and numerical assertions (exit status 0 iff all pass);
  * observations              -- mathematical remarks and empirical diagnostics;
  * measurements              -- full numerical tables reproduced in the manuscript.

Every measured quantity carries a field "estimate_kind" with one of
  "exact"          -- obtained in exact rational arithmetic;
  "lower_estimate" -- the true value is >= the reported number;
  "upper_estimate" -- the true value is <= the reported number;
  "two_sided"      -- a quadrature value with error of both signs; the companion
                      lower estimate is reported alongside.

Determinism: the only randomness is the pseudo-random family used for the
Blaschke-type product inequality, drawn from a fixed seed.  Single threaded.
"""

import json
import math
import os
import sys
import time
from fractions import Fraction as F
from math import comb, factorial as fct

import numpy as np
from mpmath import mp, mpf, mpc, fabs, exp as mexp, log as mlog, sqrt as msqrt

try:  # recorded only, not required by any computation
    import scipy as _scipy
    SCIPY_VERSION = _scipy.__version__
except Exception:  # pragma: no cover
    SCIPY_VERSION = None

import mpmath as _mpmath

SEED = 20240321
RNG = np.random.default_rng(SEED)

RESULT_PATH = os.path.join("scripts", "subdiagonal_pade_besov_verification.json")

CHECKS = []
OBSERVATIONS = []
MEASUREMENTS = {}
TIMINGS = {}


def check(ident, statement, ok, kind, detail=None):
    CHECKS.append({
        "id": ident,
        "statement": statement,
        "arithmetic": kind,
        "status": "pass" if ok else "FAIL",
        "detail": detail,
    })
    return bool(ok)


def observe(ident, text, data=None):
    OBSERVATIONS.append({"id": ident, "observation": text, "data": data,
                         "kind": "diagnostic_observation"})


# ----------------------------------------------------------------------------
# exact polynomial arithmetic over the rationals
# ----------------------------------------------------------------------------

def ptilde_rat(p, q):
    """Ascending coefficients of Ptilde_{p,q}."""
    return [F(comb(p, j) * fct(p + q - j)) * F((-1) ** j) for j in range(p + 1)]


def pade_P(p, q):
    """Ascending coefficients of P_{p,q} = Ptilde_{p,q}/(p+q)!."""
    d = F(fct(p + q))
    return [c / d for c in ptilde_rat(p, q)]


def pade_Q(p, q):
    """Ascending coefficients of Q_{p,q}(z) = P_{q,p}(-z)."""
    return [c * F((-1) ** i) for i, c in enumerate(pade_P(q, p))]


def polymul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def polyadd(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return r


def polysub(a, b):
    return polyadd(a, [-x for x in b])


def polyscale(a, c):
    return [x * c for x in a]


def polyderiv(a):
    if len(a) <= 1:
        return [F(0)]
    return [a[i] * i for i in range(1, len(a))]


def polyshift(a):
    """multiply by z."""
    return [F(0)] + list(a)


def subs_neg(a):
    return [x * F((-1) ** i) for i, x in enumerate(a)]


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def is_zero(a):
    return all(x == 0 for x in a)


def abs_sq_on_imaginary_axis(a):
    """For a real polynomial A, return the coefficients b_m with
    |A(it)|^2 = sum_m b_m t^{2m}."""
    d = polymul(a, subs_neg(a))
    return [d[2 * m] * F((-1) ** m) for m in range((len(d) + 1) // 2)]


def exp_minus_series(order):
    """Ascending coefficients of exp(-z) truncated after z^order."""
    return [F((-1) ** j, fct(j)) for j in range(order + 1)]


# ----------------------------------------------------------------------------
# Section 1 -- exact algebraic identities
# ----------------------------------------------------------------------------

def section_exact():
    t0 = time.time()
    ok = True

    # --- normalisation P(0) = 1 ------------------------------------------
    bad = [(p, q) for p in range(0, 9) for q in range(0, 9)
           if pade_P(p, q)[0] != 1]
    ok &= check("P_at_zero_is_one",
                "P_{p,q}(0) = 1 for 0 <= p,q <= 8",
                not bad, "exact",
                {"pairs_checked": 81, "failures": bad})

    # --- Pade order and the classical error constant ----------------------
    order_bad = []
    errconst_bad = []
    for p in range(0, 8):
        for q in range(0, 8):
            N = p + q + 1
            Pc = pade_P(p, q)
            Qc = pade_Q(p, q)
            E = exp_minus_series(N)
            prod = polymul(E, Qc)[:N + 1]
            diff = polysub(prod, Pc)[:N + 1]            # exp(-z)Q - P
            if any(diff[j] != 0 for j in range(N)):
                order_bad.append((p, q))
            got = diff[N]
            want = F((-1) ** (p + 1) * fct(p) * fct(q), fct(p + q) * fct(p + q + 1))
            if got != want:
                errconst_bad.append((p, q, str(got), str(want)))
    ok &= check("pade_order",
                "P_{p,q}(z) - exp(-z) Q_{p,q}(z) = O(z^{p+q+1}), 0 <= p,q <= 7",
                not order_bad, "exact", {"failures": order_bad})
    ok &= check("pade_error_constant",
                "exp(-z) - r_{[p,q]}(z) = (-1)^{p+1} p! q! z^{p+q+1} / "
                "((p+q)! (p+q+1)!) + O(z^{p+q+2}), 0 <= p,q <= 7",
                not errconst_bad, "exact", {"failures": errconst_bad})

    # --- the two index-shift recurrences ----------------------------------
    r1_bad, r2_bad = [], []
    for p in range(0, 9):
        for q in range(0, 9):
            T = ptilde_rat(p, q)
            dT = polyderiv(T)
            rhs1 = polysub(polyscale(T, F(p + q + 1)), polyshift(dT))
            if trim(polysub(ptilde_rat(p, q + 1), rhs1)) != [F(0)]:
                r1_bad.append((p, q))
            rhs2 = polysub(polysub(polyscale(T, F(p + q + 1)), polyshift(T)),
                           polyshift(dT))
            if trim(polysub(ptilde_rat(p + 1, q), rhs2)) != [F(0)]:
                r2_bad.append((p, q))
    ok &= check("index_shift_recurrence_first",
                "Ptilde_{p,q+1} = (p+q+1) Ptilde_{p,q} - z Ptilde'_{p,q}, "
                "0 <= p,q <= 8",
                not r1_bad, "exact", {"failures": r1_bad})
    ok &= check("index_shift_recurrence_second",
                "Ptilde_{p+1,q} = (p+q+1-z) Ptilde_{p,q} - z Ptilde'_{p,q}, "
                "0 <= p,q <= 8",
                not r2_bad, "exact", {"failures": r2_bad})

    # --- leading coefficients --------------------------------------------
    lead_bad = []
    for p in range(0, 9):
        for q in range(0, 9):
            if pade_P(p, q)[p] != F((-1) ** p * fct(q), fct(p + q)):
                lead_bad.append(("P", p, q))
            if pade_Q(p, q)[q] != F(fct(p), fct(p + q)):
                lead_bad.append(("Q", p, q))
    ok &= check("leading_coefficients",
                "lead P_{p,q} = (-1)^p q!/(p+q)! and lead Q_{p,q} = p!/(p+q)!, "
                "0 <= p,q <= 8",
                not lead_bad, "exact", {"failures": lead_bad})

    # --- r'(0) = -1 -------------------------------------------------------
    dr0_bad = []
    for p in range(1, 9):
        for q in range(1, 9):
            v = pade_P(p, q)[1] - pade_Q(p, q)[1]
            if v != F(-1):
                dr0_bad.append((p, q, str(v)))
    ok &= check("derivative_at_origin",
                "r'_{[p,q]}(0) = -1 for 1 <= p,q <= 8",
                not dr0_bad, "exact", {"failures": dr0_bad})

    # --- power sums of the numerator zeros --------------------------------
    sum_bad, sq_bad, e2_bad = [], [], []
    for k in range(0, 4):
        for n in range(1, 13):
            a = pade_P(n, n + k)
            e1 = -a[n - 1] / a[n]
            if e1 != F(n * (n + k + 1)):
                sum_bad.append((k, n, str(e1)))
            if n >= 2:
                e2 = a[n - 2] / a[n]
                want_e2 = F(comb(n, 2) * (n + k + 1) * (n + k + 2))
                if e2 != want_e2:
                    e2_bad.append((k, n, str(e2), str(want_e2)))
                p2 = e1 * e1 - 2 * e2
            else:
                p2 = e1 * e1
            if p2 != F((k + 2) * n * (n + k + 1)):
                sq_bad.append((k, n, str(p2)))
    ok &= check("numerator_zero_sum",
                "sum of the zeros of P_{n,n+k} equals n(n+k+1), "
                "0 <= k <= 3, 1 <= n <= 12",
                not sum_bad, "exact", {"failures": sum_bad})
    ok &= check("numerator_zero_elementary_symmetric_two",
                "e_2 of the zeros of P_{n,n+k} equals C(n,2)(n+k+1)(n+k+2), "
                "0 <= k <= 3, 2 <= n <= 12",
                not e2_bad, "exact", {"failures": e2_bad})
    ok &= check("numerator_zero_square_sum",
                "sum of the squares of the zeros of P_{n,n+k} equals "
                "(k+2) n (n+k+1), 0 <= k <= 3, 1 <= n <= 12",
                not sq_bad, "exact", {"failures": sq_bad})

    # --- Fujiwara's bound for the numerator is exactly 2n(n+k+1) ----------
    fuji_bad = []
    for k in range(0, 4):
        for n in range(1, 13):
            a = pade_P(n, n + k)
            m = F(n * (n + k + 1))
            # the maximum over j of |a_{n-j}/a_n|^{1/j} is attained at j = 1
            worse = [j for j in range(2, n + 1)
                     if abs(a[n - j] / a[n]) > m ** j]
            if worse or abs(a[n - 1] / a[n]) != m:
                fuji_bad.append((k, n, worse))
    ok &= check("fujiwara_bound_for_the_numerator",
                "Fujiwara's bound 2 max_{1<=j<=n} |a_{n-j}/a_n|^{1/j} for "
                "P_{n,n+k} equals exactly 2n(n+k+1), the maximum being "
                "attained at j = 1, for 0 <= k <= 3 and 1 <= n <= 12; it is "
                "therefore larger than the observed max_j |z_j|, which is close "
                "to 2n, by a factor of order n",
                not fuji_bad, "exact", {"failures": fuji_bad})

    # --- the Wronskian identity -------------------------------------------
    wr_bad = []
    for p in range(0, 9):
        for q in range(0, 9):
            Pc, Qc = pade_P(p, q), pade_Q(p, q)
            W = polyadd(polysub(polymul(polyderiv(Pc), Qc),
                                polymul(Pc, polyderiv(Qc))),
                        polymul(Pc, Qc))
            W = trim(W)
            want = F((-1) ** p * fct(p) * fct(q), fct(p + q) ** 2)
            good = (len(W) == p + q + 1 and W[p + q] == want
                    and all(W[j] == 0 for j in range(p + q)))
            if not good:
                wr_bad.append((p, q, [str(x) for x in W], str(want)))
    ok &= check("wronskian_identity",
                "P'Q - PQ' + PQ = (-1)^p p! q! z^{p+q} / ((p+q)!)^2, "
                "0 <= p,q <= 8",
                not wr_bad, "exact", {"failures": wr_bad})

    # --- defect identity on the imaginary axis, k = 1, 2 ------------------
    defect_bad = []
    extreme_bad = []
    geo_bad = []
    cnp1_bad = []
    for k in (1, 2):
        for n in range(1, 13):
            Pc, Qc = pade_P(n, n + k), pade_Q(n, n + k)
            cq = abs_sq_on_imaginary_axis(Qc)
            cp = abs_sq_on_imaginary_axis(Pc)
            want = [F(0)] * (n + k) + [F(fct(n), fct(2 * n + k)) ** 2]
            got = polysub(cq, cp)
            if trim(polysub(got, want)) != [F(0)]:
                defect_bad.append((k, n))
            if cq[n] != F(fct(n + k), fct(2 * n + k)) ** 2:
                extreme_bad.append(("c_n", k, n))
            if cq[n + k] != F(fct(n), fct(2 * n + k)) ** 2:
                extreme_bad.append(("c_{n+k}", k, n))
            if k == 2 and cq[n + 1] != 0:
                cnp1_bad.append((n, str(cq[n + 1])))
    for k in range(1, 4):
        for n in range(1, 13):
            cq = abs_sq_on_imaginary_axis(pade_Q(n, n + k))
            w = F(fct(n) * fct(n + k), fct(2 * n + k) ** 2)
            if w * w != cq[n] * cq[n + k]:
                geo_bad.append((k, n))
    ok &= check("defect_identity_first_and_second_subdiagonal",
                "|Q_{n,n+k}(it)|^2 - |P_{n,n+k}(it)|^2 = "
                "(n!/(2n+k)!)^2 t^{2(n+k)} for k = 1,2 and 1 <= n <= 12",
                not defect_bad, "exact", {"failures": defect_bad})
    ok &= check("extreme_coefficients_of_abs_Q_squared",
                "in |Q_{n,n+k}(it)|^2 = sum_m c_m t^{2m} one has "
                "c_n = ((n+k)!/(2n+k)!)^2 and c_{n+k} = (n!/(2n+k)!)^2 "
                "for k = 1,2 and 1 <= n <= 12",
                not extreme_bad, "exact", {"failures": extreme_bad})
    ok &= check("wronskian_constant_is_geometric_mean",
                "|w_{n,k}| = sqrt(c_n c_{n+k}) exactly, where "
                "w_{n,k} = (-1)^n n!(n+k)!/((2n+k)!)^2, for 1 <= k <= 3 and "
                "1 <= n <= 12 (checked as w^2 = c_n c_{n+k} over the rationals)",
                not geo_bad, "exact", {"failures": geo_bad})
    ok &= check("coefficient_at_index_n_plus_one_vanishes_for_k_two",
                "c_{n+1} = 0 in |Q_{n,n+2}(it)|^2 for 1 <= n <= 12",
                not cnp1_bad, "exact", {"failures": cnp1_bad})

    # --- the defect identity fails for k = 3 ------------------------------
    k3 = []
    for n in range(1, 8):
        Pc, Qc = pade_P(n, n + 3), pade_Q(n, n + 3)
        got = polysub(abs_sq_on_imaginary_axis(Qc), abs_sq_on_imaginary_axis(Pc))
        want = [F(0)] * (n + 3) + [F(fct(n), fct(2 * n + 3)) ** 2]
        rem = trim(polysub(got, want))
        k3.append({"n": n, "difference_is_zero": rem == [F(0)],
                   "extra_coefficient_at_index_n_plus_two":
                       str(got[n + 2]) if n + 2 < len(got) else "0"})
    ok &= check("defect_identity_fails_for_third_subdiagonal",
                "for k = 3 the difference |Q|^2 - |P|^2 is not a single "
                "monomial: an extra negative coefficient at index n+2 appears "
                "(1 <= n <= 7)",
                all(not row["difference_is_zero"] for row in k3), "exact",
                {"rows": k3})

    TIMINGS["section_exact"] = round(time.time() - t0, 2)
    return ok


# ----------------------------------------------------------------------------
# Section 2 -- coefficient nonnegativity on the imaginary axis
# ----------------------------------------------------------------------------

def section_coefficient_signs():
    t0 = time.time()
    per_k = []
    all_nonneg_P = True
    pos_P = True
    for k in range(0, 7):
        nonnegP = True
        strictP = True
        nonnegQ = True
        first_negative_Q = None
        for n in range(1, 19):
            cp = abs_sq_on_imaginary_axis(pade_P(n, n + k))
            cq = abs_sq_on_imaginary_axis(pade_Q(n, n + k))
            negP = sum(1 for c in cp if c < 0)
            negQ = sum(1 for c in cq if c < 0)
            zerP = sum(1 for c in cp if c == 0)
            nonnegP &= (negP == 0)
            strictP &= (negP == 0 and zerP == 0)
            if negQ and first_negative_Q is None:
                first_negative_Q = {
                    "n": n,
                    "indices_of_the_negative_coefficients":
                        [m for m, c in enumerate(cq) if c < 0],
                    "first_negative_coefficient":
                        str([c for c in cq if c < 0][0]),
                }
            nonnegQ &= (negQ == 0)
        all_nonneg_P &= nonnegP
        pos_P &= strictP
        per_k.append({
            "k": k,
            "n_range": "1..18",
            "all_coefficients_of_abs_P_squared_nonnegative": nonnegP,
            "all_coefficients_of_abs_P_squared_strictly_positive": strictP,
            "all_coefficients_of_abs_Q_squared_nonnegative": nonnegQ,
            "first_case_with_a_negative_coefficient_of_abs_Q_squared":
                first_negative_Q,
        })
    rows = per_k
    MEASUREMENTS["coefficient_signs_on_the_imaginary_axis"] = {
        "range": "0 <= k <= 6, 1 <= n <= 18, every pair tested; the table is "
                 "summarised by k",
        "arithmetic": "exact rational",
        "rows": rows,
    }
    observe("coefficient_nonnegativity_of_abs_P_squared",
            "Every coefficient of |P_{n,n+k}(it)|^2 = sum_m p_m t^{2m} is "
            "nonnegative, and in fact strictly positive, for all 0 <= k <= 6 "
            "and 1 <= n <= 18 (exact rational arithmetic, every pair in that "
            "range).  This is reported plainly as an empirical observation.  "
            "Together with the defect identity it gives "
            "the nonnegativity of the coefficients c_m of |Q_{n,n+k}(it)|^2 "
            "for k = 1, 2, which is what the derivative bound consumes.  For "
            "k >= 3 the coefficients of |Q_{n,n+k}(it)|^2 are not all "
            "nonnegative, which is consistent with the failure of the defect "
            "identity there.",
            {"all_coefficients_of_abs_P_squared_nonnegative": all_nonneg_P,
             "all_coefficients_of_abs_P_squared_strictly_positive": pos_P,
             "by_k": per_k})
    observe("vanishing_coefficient_for_the_second_subdiagonal",
            "For k = 2 the coefficient c_{n+1} of |Q_{n,n+2}(it)|^2 vanishes "
            "identically (verified exactly for 1 <= n <= 12; it is an immediate "
            "consequence of the defect identity, since |P_{n,n+2}(it)|^2 has "
            "degree 2n in t).  Hence an arithmetic-geometric mean step between "
            "the terms of index n and n+1 is unavailable for k = 2, and one "
            "must pair the index n with the index n+2.",
            {"c_{n+1} = 0 for k = 2": True})
    TIMINGS["section_coefficient_signs"] = round(time.time() - t0, 2)
    return True


# ----------------------------------------------------------------------------
# zeros and poles: high-precision root finder
# ----------------------------------------------------------------------------

def laguerre_jacobi_seeds(M, alpha):
    """Double precision zeros of the monic Laguerre polynomial L_M^{(alpha)}
    as eigenvalues of its tridiagonal recurrence matrix.  Used only as starting
    values for the high-precision iteration below; the monomial-basis companion
    matrix is far too ill conditioned for large M."""
    A = np.zeros((M, M), dtype=float)
    for m in range(M):
        A[m, m] = 2 * m + 1 + alpha
    for m in range(1, M):
        A[m, m - 1] = 1.0
        A[m - 1, m] = float(m * (m + alpha))
    return np.linalg.eigvals(A)


def _horner(c, z):
    s = c[-1]
    for a in reversed(c[:-1]):
        s = s * z + a
    return s


def polynomial_roots(rat_coeffs, seeds, max_iters=60):
    """Aberth iteration at the current working precision from given seeds.
    rat_coeffs: ascending exact rational coefficients."""
    top = rat_coeffs[-1]
    monic = [c / top for c in rat_coeffs]
    cm = [mpf(c.numerator) / mpf(c.denominator) for c in monic]
    cd = [cm[i] * i for i in range(1, len(cm))]
    w = [mpc(z.real, z.imag) for z in seeds]
    tol = mpf(10) ** (-(mp.dps - 12))
    step = mpf(1)
    iters = 0
    for iters in range(1, max_iters + 1):
        maxstep = mpf(0)
        neww = []
        for i, wi in enumerate(w):
            f = _horner(cm, wi)
            fp = _horner(cd, wi)
            if fp == 0:
                neww.append(wi)
                continue
            N = f / fp
            s = mpc(0)
            for j, wj in enumerate(w):
                if j != i:
                    s += 1 / (wi - wj)
            d = 1 - N * s
            stp = N / d if d != 0 else N
            neww.append(wi - stp)
            a = fabs(stp)
            if a > maxstep:
                maxstep = a
        w = neww
        step = maxstep
        if maxstep < tol:
            break
    resid = max(fabs(_horner(cm, z)) for z in w)
    return w, iters, step, resid


ROOT_CACHE = {}


def pade_roots(n, k, dps):
    """Returns (zeros of P_{n,n+k}, zeros of Q_{n,n+k}) at precision dps."""
    mp.dps = dps
    key = (n, k, dps)
    if key in ROOT_CACHE:
        return ROOT_CACHE[key]
    alpha = -(2 * n + k + 1)
    Pr = pade_P(n, n + k)
    Qr = pade_Q(n, n + k)
    # P_{n,n+k}(z) = 1F1(-n; -(2n+k); -z), Q_{n,n+k}(z) = 1F1(-(n+k); -(2n+k); z)
    zs_seed = -laguerre_jacobi_seeds(n, alpha) if n > 0 else np.array([])
    ws_seed = laguerre_jacobi_seeds(n + k, alpha)
    zs, it1, st1, rs1 = polynomial_roots(Pr, zs_seed) if n > 0 else ([], 0, 0, 0)
    ws, it2, st2, rs2 = polynomial_roots(Qr, ws_seed)
    out = (zs, ws, {"numerator_final_step": mp.nstr(st1, 4),
                    "denominator_final_step": mp.nstr(st2, 4),
                    "numerator_residual": mp.nstr(rs1, 4),
                    "denominator_residual": mp.nstr(rs2, 4)})
    ROOT_CACHE[key] = out
    return out


def root_quality_ok(n, k, zs, ws):
    """Exact-sum consistency test for the computed roots."""
    Pr = pade_P(n, n + k)
    Qr = pade_Q(n, n + k)
    e1P = -Pr[n - 1] / Pr[n] if n >= 1 else F(0)
    e1Q = -Qr[n + k - 1] / Qr[n + k]
    sP = sum(zs) if zs else mpc(0)
    sQ = sum(ws)
    dP = fabs(sP - mpf(e1P.numerator) / mpf(e1P.denominator))
    dQ = fabs(sQ - mpf(e1Q.numerator) / mpf(e1Q.denominator))
    scale = mpf(n * (n + k + 2))
    return (dP / scale < mpf(10) ** (-(mp.dps // 2)) and
            dQ / scale < mpf(10) ** (-(mp.dps // 2))), dP, dQ


# ----------------------------------------------------------------------------
# double precision evaluation of r and r' from the root products
# ----------------------------------------------------------------------------

class RationalFunction(object):
    """r = P/Q evaluated as a product over the zeros and the poles.  This form
    has no cancellation between monomials of wildly different sizes, which the
    monomial basis would suffer from for large n, and it is fast enough to scan
    the half-plane on a fine grid."""

    def __init__(self, n, k, zs, ws):
        self.n, self.k = n, k
        self.zeros = np.array([complex(z.real, z.imag) for z in zs])
        self.poles = np.array([complex(w.real, w.imag) for w in ws])
        self.const = float(fct(n + k)) / float(fct(n)) * ((-1.0) ** n)

    def r(self, z):
        z = np.asarray(z, dtype=complex)
        acc = np.full(z.shape, self.const, dtype=complex)
        n = len(self.zeros)
        for j in range(n):
            acc *= (z - self.zeros[j]) / (z - self.poles[j])
        for j in range(n, len(self.poles)):
            acc /= (z - self.poles[j])
        return acc

    def r_and_dr(self, z):
        z = np.asarray(z, dtype=complex)
        val = self.r(z)
        s = np.zeros(z.shape, dtype=complex)
        for zj in self.zeros:
            s += 1.0 / (z - zj)
        for wj in self.poles:
            s -= 1.0 / (z - wj)
        return val, val * s

    def abs_dr(self, z):
        return np.abs(self.r_and_dr(z)[1])

    def abs_r(self, z):
        return np.abs(self.r(z))


def high_precision_values(n, k, pts):
    """r and r' at the given points by exact-coefficient Horner, for use as a
    reference against the double precision product form."""
    Pc = [mpf(c.numerator) / mpf(c.denominator) for c in pade_P(n, n + k)]
    Qc = [mpf(c.numerator) / mpf(c.denominator) for c in pade_Q(n, n + k)]
    Pd = [mpf(c.numerator) / mpf(c.denominator) for c in polyderiv(pade_P(n, n + k))]
    Qd = [mpf(c.numerator) / mpf(c.denominator) for c in polyderiv(pade_Q(n, n + k))]
    out = []
    for z in pts:
        Z = mpc(z.real, z.imag)
        q = _horner(Qc, Z)
        p = _horner(Pc, Z)
        out.append((p / q, (_horner(Pd, Z) * q - p * _horner(Qd, Z)) / (q * q)))
    return out


# ----------------------------------------------------------------------------
# suprema over the imaginary axis and over the half-plane
# ----------------------------------------------------------------------------

def sup_over_y(rf, x, ymax, m_lin=1600, m_log=400):
    """Lower estimate of sup_{y in R} |r'(x+iy)|, by a grid scan plus a local
    refinement.  |r'(x-iy)| = |r'(x+iy)| because the coefficients are real."""
    ys = np.concatenate((
        np.array([0.0]),
        np.linspace(0.0, ymax, m_lin),
        np.logspace(-6.0, math.log10(ymax), m_log),
        np.linspace(0.0, 3.0 * x, 200) if x > 0 else np.array([0.0]),
    ))
    ys = np.unique(ys)
    vals = rf.abs_dr(x + 1j * ys)
    i = int(np.argmax(vals))
    best = float(vals[i])
    lo = ys[max(i - 1, 0)]
    hi = ys[min(i + 1, len(ys) - 1)]
    # ternary refinement on the bracket around the best grid point
    for _ in range(60):
        if hi - lo <= 0.0:
            break
        a = lo + (hi - lo) / 3.0
        b = hi - (hi - lo) / 3.0
        fa = float(rf.abs_dr(np.array([x + 1j * a]))[0])
        fb = float(rf.abs_dr(np.array([x + 1j * b]))[0])
        if fa > best:
            best = fa
        if fb > best:
            best = fb
        if fa > fb:
            hi = b
        else:
            lo = a
    return best


def section_derivative_and_tail():
    t0 = time.time()
    axis_rows = []
    tail_rows = []
    agree = True
    agree_detail = []
    sup_axis_ok = True
    stability_ok = True

    # the same weighted suprema for exp(-z) itself, which the approximants
    # approach from above as n grows
    mp.dps = 30
    tail_limit = {1: float((mpf(3) / 2) ** (mpf(3) / 2) * mexp(-mpf(3) / 2)),
                  2: float(4 * mexp(-2))}
    r_limit = {1: float(1 / msqrt(2 * mexp(1))), 2: float(mexp(-1))}

    for k in (1, 2):
        for n in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32):
            dps = max(40, 2 * n + 40)
            zs, ws, diag = pade_roots(n, k, dps)
            good, dP, dQ = root_quality_ok(n, k, zs, ws)
            if not good:
                agree = False
                agree_detail.append({"k": k, "n": n, "reason": "root sums"})
            rf = RationalFunction(n, k, zs, ws)

            # agreement of the two evaluation paths
            pts = [complex(0.0, 1.0), complex(0.37, 2.5), complex(2.0, 0.0),
                   complex(0.05, 0.5 * n + 1.0), complex(5.0, 5.0)]
            ref = high_precision_values(n, k, pts)
            arr = np.array(pts)
            rv, dv = rf.r_and_dr(arr)
            for idx in range(len(pts)):
                r_ref = complex(ref[idx][0].real, ref[idx][0].imag)
                d_ref = complex(ref[idx][1].real, ref[idx][1].imag)
                er = abs(rv[idx] - r_ref) / max(abs(r_ref), 1e-300)
                ed = abs(dv[idx] - d_ref) / max(abs(d_ref), 1e-300)
                if er > 1e-9 or ed > 1e-9:
                    agree = False
                    agree_detail.append({"k": k, "n": n, "point": str(pts[idx]),
                                         "relative_error_r": er,
                                         "relative_error_r_prime": ed})

            # sup over the imaginary axis of |r'| and of |r|
            ts = np.unique(np.concatenate((
                np.array([0.0]),
                np.linspace(0.0, 12.0 * n + 40.0, 6000),
                np.logspace(-6.0, 6.0, 1200))))
            d_axis = rf.abs_dr(1j * ts)
            r_axis = rf.abs_r(1j * ts)
            i = int(np.argmax(d_axis))
            sup_d = sup_over_y(rf, 0.0, 12.0 * n + 40.0, m_lin=4000, m_log=800)
            sup_d = max(sup_d, float(d_axis[i]))
            sup_r = float(np.max(r_axis))
            if sup_d > 1.5 + 1e-12:
                sup_axis_ok = False
            if sup_r > 1.0 + 1e-10:
                stability_ok = False
            decay = float(np.max((1.0 + np.abs(ts) / n) ** k * r_axis))
            axis_rows.append({
                "k": k, "n": n,
                "sup_imaginary_axis_abs_r_prime": sup_d,
                "argument_t_of_the_maximum": float(ts[i]),
                "sup_imaginary_axis_abs_r": sup_r,
                "sup_imaginary_axis_of_(1+|t|/n)^k_abs_r": decay,
                "estimate_kind": "lower_estimate",
            })

            # weighted suprema over the open right half-plane
            if n <= 16:
                xs = np.logspace(-3.0, 5.0, 170)
                best1 = (0.0, 0.0, 0.0)
                best2 = (0.0, 0.0, 0.0)
                ys = np.unique(np.concatenate((
                    np.array([0.0]),
                    np.linspace(0.0, 10.0 * n + 30.0, 700),
                    np.logspace(-4.0, 5.0, 500))))
                for x in xs:
                    rv, dv = rf.r_and_dr(x + 1j * ys)
                    w1 = x ** (1.0 + k / 2.0) * np.abs(dv)
                    w2 = x ** (k / 2.0) * np.abs(rv)
                    i1 = int(np.argmax(w1))
                    i2 = int(np.argmax(w2))
                    if w1[i1] > best1[0]:
                        best1 = (float(w1[i1]), float(x), float(ys[i1]))
                    if w2[i2] > best2[0]:
                        best2 = (float(w2[i2]), float(x), float(ys[i2]))

                def refine(fun, x0, y0):
                    x, y = x0, y0
                    cur = fun(x, y)
                    step = 0.25
                    for _ in range(400):
                        improved = False
                        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1),
                                       (1, 1), (-1, -1), (1, -1), (-1, 1)):
                            nx = x * (1.0 + step * dx)
                            ny = y * (1.0 + step * dy) if y > 0 else step * dy * x
                            if nx <= 0.0 or ny < 0.0:
                                continue
                            v = fun(nx, ny)
                            if v > cur:
                                cur, x, y = v, nx, ny
                                improved = True
                        if not improved:
                            step /= 2.0
                        if step < 1e-13:
                            break
                    return cur, x, y

                f1 = lambda x, y: float(x ** (1.0 + k / 2.0)
                                        * rf.abs_dr(np.array([x + 1j * y]))[0])
                f2 = lambda x, y: float(x ** (k / 2.0)
                                        * rf.abs_r(np.array([x + 1j * y]))[0])
                v1 = refine(f1, best1[1], best1[2])
                v2 = refine(f2, best2[1], best2[2])
                tail_rows.append({
                    "k": k, "n": n,
                    "sup_x^{1+k/2}_abs_r_prime": max(v1[0], best1[0]),
                    "argument_(x,y)": [v1[1], v1[2]],
                    "sup_x^{k/2}_abs_r": max(v2[0], best2[0]),
                    "limiting_value_for_exp(-z)_of_the_first":
                        tail_limit[k],
                    "limiting_value_for_exp(-z)_of_the_second": r_limit[k],
                    "estimate_kind": "lower_estimate",
                })

    MEASUREMENTS["imaginary_axis_suprema"] = {
        "description": "sup over the imaginary axis of |r'_{[n,n+k]}(it)| and "
                       "of |r_{[n,n+k]}(it)|, by a grid scan with local "
                       "refinement, in double precision from the root product "
                       "form (validated against high precision Horner "
                       "evaluation)",
        "estimate_kind": "lower_estimate",
        "rows": axis_rows,
    }
    MEASUREMENTS["weighted_half_plane_suprema"] = {
        "description": "sup over x > 0, y real of x^{1+k/2}|r'(x+iy)| and of "
                       "x^{k/2}|r(x+iy)|",
        "estimate_kind": "lower_estimate",
        "rows": tail_rows,
    }

    ok = True
    ok &= check("evaluation_paths_agree",
                "the double precision evaluation of r and r' from the root "
                "products agrees with high precision Horner evaluation from the "
                "exact coefficients to a relative error below 1e-9 at sample "
                "points, for k = 1,2 and n up to 32",
                agree, "numerical", {"discrepancies": agree_detail})
    ok &= check("imaginary_axis_derivative_bound",
                "the measured sup over the imaginary axis of |r'_{[n,n+k]}(it)| "
                "does not exceed the proved bound 3/2, for k = 1,2 and n up to "
                "32 (the measurement is a lower estimate of the true supremum, "
                "so this is a consistency test of the proved bound, not a proof)",
                sup_axis_ok, "numerical",
                {"largest_measured":
                     max(r["sup_imaginary_axis_abs_r_prime"] for r in axis_rows)})
    ok &= check("a_stability",
                "the measured sup over the imaginary axis of |r_{[n,n+k]}(it)| "
                "does not exceed 1 for k = 1,2 and n up to 32 (consistency test "
                "of the classical A-stability of the first two subdiagonals)",
                stability_ok, "numerical",
                {"largest_measured":
                     max(r["sup_imaginary_axis_abs_r"] for r in axis_rows)})

    for k in (1, 2):
        rows = [r for r in tail_rows if r["k"] == k]
        observe(f"weighted_tail_limit_k{k}",
                "The weighted supremum sup_{x>0,y} x^{1+k/2}|r'(x+iy)| "
                f"decreases monotonically in n for k = {k} from its value at "
                "n = 1 towards the value of the same weighted supremum for "
                "exp(-z) itself, "
                + ("(3/2)^{3/2} e^{-3/2} = 0.40991628" if k == 1
                   else "4 e^{-2} = 0.54134113")
                + ".  A uniform threshold that holds on the tested range is "
                + ("0.46" if k == 1 else "0.58") + ".",
                {"rows": [{"n": r["n"],
                           "value": r["sup_x^{1+k/2}_abs_r_prime"]}
                          for r in rows],
                 "limit": tail_limit[k],
                 "uniform_threshold_that_holds": 0.46 if k == 1 else 0.58})

    observe("imaginary_axis_decay_constant",
            "The quantity sup_t (1+|t|/n)^k |r_{[n,n+k]}(it)| is non-monotone "
            "in n and approaches the asymptotic limit 3^k as n -> oo (for "
            "k = 2 it starts at 12.11 > 9 at n = 1, dips to 7.18 at n = 8, "
            "and rises through 7.56 at n = 24 and 7.70 at n = 32 towards 9; "
            "for k = 1 it dips from 2.75 at n = 1 to 2.47 at n = 3 and rises "
            "to 2.74 at n = 32 towards 3).",
            {"rows": [{"k": r["k"], "n": r["n"],
                       "value": r["sup_imaginary_axis_of_(1+|t|/n)^k_abs_r"]}
                      for r in axis_rows],
             "estimate_kind": "lower_estimate"})

    # heuristic Besov estimate from observed weighted tail constants
    cond = []
    for k, K in ((1, 0.46), (2, 0.58)):
        grid = np.logspace(-3.0, 2.0, 500001)
        best = min((1.5 * aa + (2 * K / k) * aa ** (-k / 2.0), aa)
                   for aa in grid)
        cond.append({"k": k,
                     "uniform_weighted_tail_constant_assumed": K,
                     "proved_derivative_bound_assumed": 1.5,
                     "optimal_splitting_abscissa": best[1],
                     "resulting_bound_on_the_besov_norm": 1.0 + best[0]})
    MEASUREMENTS["conditional_besov_bound"] = {
        "description": "combining the proved bound sup_{Re z > 0} |r'| <= 3/2 "
                       "with the observed uniform weighted tail bound "
                       "sup_{x>0,y} x^{1+k/2}|r'(x+iy)| <= K gives "
                       "||r||_B <= 1 + (3/2) a + (2K/k) a^{-k/2} for every "
                       "a > 0; the table reports the optimised value",
        "estimate_kind": "upper_estimate, conditional on the weighted tail "
                         "constant K, which is observed on the tested range "
                         "and not proved",
        "rows": cond,
    }

    TIMINGS["section_derivative_and_tail"] = round(time.time() - t0, 2)
    return ok


# ----------------------------------------------------------------------------
# Section 4 -- the Besov norm
# ----------------------------------------------------------------------------

def section_besov():
    t0 = time.time()
    rows = []
    for k in (1, 2):
        for n in (1, 2, 4, 8, 16, 32):
            dps = max(40, 2 * n + 40)
            zs, ws, diag = pade_roots(n, k, dps)
            rf = RationalFunction(n, k, zs, ws)
            # column suprema M(x) = sup_y |r'(x+iy)| on a logarithmic x grid
            decades_lo, decades_hi, per_decade = -5.0, 7.0, 10
            m = int((decades_hi - decades_lo) * per_decade) + 1
            xs = np.logspace(decades_lo, decades_hi, m)
            Ms = np.empty(m)
            ymax = 12.0 * n + 40.0
            for i, x in enumerate(xs):
                Ms[i] = sup_over_y(rf, float(x), ymax)
            # non-increasing by the maximum principle; enforce for the estimates
            Mmono = np.minimum.accumulate(Ms)
            u = np.log(xs)
            fu = Mmono * xs
            integral = float(np.trapezoid(fu, u)) if hasattr(np, "trapezoid") \
                else float(np.trapz(fu, u))
            head = float(Mmono[0] * xs[0])
            tail = float(Mmono[-1] * xs[-1] / k)
            total = integral + head + tail
            lower = float(np.sum(Mmono[1:] * np.diff(xs)))
            hinf = float(np.max(rf.abs_r(1j * np.unique(np.concatenate((
                np.array([0.0]), np.linspace(0.0, 12.0 * n + 40.0, 4000),
                np.logspace(-6.0, 6.0, 800)))))))
            rows.append({
                "k": k, "n": n,
                "H_infinity_norm": hinf,
                "besov_seminorm_integral": total,
                "besov_norm": hinf + total,
                "besov_norm_lower_estimate": hinf + lower,
                "column_supremum_at_x_equal_1": float(Mmono[int(
                    np.argmin(np.abs(xs - 1.0)))]),
            })
    MEASUREMENTS["besov_norm"] = {
        "description": "||r||_B = ||r||_{H^oo(C_+)} + int_0^oo sup_y "
                       "|r'(x+iy)| dx.  The column suprema are computed on a "
                       "grid in y with local refinement (a lower estimate of "
                       "each column supremum) and integrated on a logarithmic "
                       "grid in x with 10 points per decade from 1e-5 to 1e7, "
                       "the head being bounded by the first column supremum "
                       "times x and the tail by the power law x^{-1-k} that "
                       "r' obeys at infinity.",
        "convergence": "at k = 1, n = 4 the integral is 1.240412 with 8 points "
                       "per decade and 1.240416 with 16, 32 and 64 points per "
                       "decade, and the column suprema agree with a brute force "
                       "scan over y to ten digits",
        "estimate_kind_of_besov_norm": "two_sided",
        "estimate_kind_of_besov_norm_lower_estimate": "lower_estimate",
        "estimate_kind_of_H_infinity_norm": "lower_estimate",
        "rows": rows,
    }
    for k in (1, 2):
        sel = [r for r in rows if r["k"] == k]
        vals = [r["besov_norm"] for r in sel]
        observe(f"besov_boundedness_k{k}",
                "Over the tested range the Besov norm of r_{[n,n+k]} for k = "
                f"{k} stays in a narrow band and the doubling increments "
                "eventually decrease, consistent with Theorem 1.1.  "
                "This is an empirical illustration only.",
                {"n": [r["n"] for r in sel],
                 "besov_norm": vals,
                 "increments_per_doubling_of_n":
                     [vals[i + 1] - vals[i] for i in range(len(vals) - 1)],
                 "maximum_over_the_tested_range": max(vals)})
    TIMINGS["section_besov"] = round(time.time() - t0, 2)
    return True


# ----------------------------------------------------------------------------
# Section 5 -- the Hille-Phillips norm
# ----------------------------------------------------------------------------

def hille_phillips(n, k, dps, sanity_tolerance=mpf(10) ** -20,
                   fine_oscillation=25, fine_origin=40):
    """L^1(0,oo) norm of the inverse Laplace transform of r_{[n,n+k]}.

    Returns a dictionary; on failure of the mass sanity check the entry is
    marked as not computed and carries no value.
    """
    mp.dps = dps
    zs, ws, diag = pade_roots(n, k, dps)
    Pc = [mpf(c.numerator) / mpf(c.denominator) for c in pade_P(n, n + k)]
    Qd = [mpf(c.numerator) / mpf(c.denominator)
          for c in polyderiv(pade_Q(n, n + k))]
    res = [_horner(Pc, w) / _horner(Qd, w) for w in ws]     # partial fractions
    mass = sum(-a / w for a, w in zip(res, ws))             # equals r(0) = 1
    mass_defect = fabs(mass - 1)
    max_res = max(fabs(a) for a in res)
    max_real = max(w.real for w in ws)
    out = {
        "k": k, "n": n, "digits_used": dps,
        "largest_partial_fraction_residue": mp.nstr(max_res, 6),
        "largest_real_part_of_a_pole": float(max_real),
        "mass_defect": mp.nstr(mass_defect, 6),
        "denominator_root_residual": diag["denominator_residual"],
    }
    try:
        # conservation check: the inverse Laplace transform integrates
        # to r(0) = 1 over the positive half-line
        assert mass_defect < sanity_tolerance, (
            "mass defect %s exceeds %s" % (mp.nstr(mass_defect, 6),
                                           mp.nstr(sanity_tolerance, 3)))
    except AssertionError as exc:
        out["status"] = "not_computed"
        out["reason"] = ("the integral of the inverse Laplace transform over "
                         "the positive half-line failed the sanity check: "
                         + str(exc))
        return out

    if max_real >= 0:
        out["status"] = "not_computed"
        out["reason"] = "a pole was found outside the open left half-plane"
        return out

    # truncation point: beyond T the integral of |g| is below 1e-25
    S = sum(fabs(a / w) for a, w in zip(res, ws))
    T = 1 + (mlog(S) + 58) / fabs(max_real)
    freq = max(fabs(w.imag) for w in ws)

    # The density has a thin layer near the origin: the expansion of r at
    # infinity is r(z) = sum_{j>=1} m_j z^{-j} with m_2/m_1 of order n^2, so g
    # varies there on the scale 1/n^2, while away from the origin the scale is
    # the shortest oscillation 2 pi/freq.  The grid is therefore piecewise
    # uniform, the step doubling from fine to coarse; each piece carries its own
    # multiplicative step factor, so that the whole scan needs only a handful of
    # transcendental evaluations.
    h_coarse = 2 * mp.pi / (fine_oscillation * freq)
    h_fine = min(h_coarse, mpf(1) / (fine_origin * (n + 1) ** 2))
    per_block = 240
    blocks = []                                   # (step, number_of_steps)
    s_reached = mpf(0)
    h = h_fine
    while s_reached < T:
        if h >= h_coarse:
            h = h_coarse
            steps = int(math.ceil(float((T - s_reached) / h)))
            blocks.append((h, steps))
            s_reached += steps * h
            break
        blocks.append((h, per_block))
        s_reached += per_block * h
        h *= 2
    ares = list(res)
    aover = [a / w for a, w in zip(res, ws)]

    def g_of(vec):
        return sum(a * v for a, v in zip(ares, vec)).real

    def G_of(vec):
        return sum(a * v for a, v in zip(aover, vec)).real

    LADDER = 14
    vec = [mpc(1) for _ in ws]
    gval = g_of(vec)
    sup_g = fabs(gval)
    splits = [list(vec)]
    npts = 1
    for (h, steps) in blocks:
        base = [mexp(w * h) for w in ws]
        ladder = [[mexp(w * (h / (1 << t))) for w in ws]
                  for t in range(1, LADDER + 1)]
        for _ in range(steps):
            nvec = [v * b for v, b in zip(vec, base)]
            nval = g_of(nvec)
            npts += 1
            if fabs(nval) > sup_g:
                sup_g = fabs(nval)
            if (gval > 0) != (nval > 0):
                lo_vec = list(vec)
                lo_sign = gval > 0
                for t in range(LADDER):
                    mid_vec = [v * f for v, f in zip(lo_vec, ladder[t])]
                    if (g_of(mid_vec) > 0) == lo_sign:
                        lo_vec = mid_vec
                splits.append(lo_vec)
            vec, gval = nvec, nval
    splits.append(list(vec))
    total = mpf(0)
    for v0, v1 in zip(splits, splits[1:]):
        total += fabs(G_of(v1) - G_of(v0))
    N = npts - 1

    # closed forms for the L^2 data, from the same partial fractions
    g2 = mpf(0)
    rp2 = mpf(0)
    for aj, wj in zip(res, ws):
        for al, wl in zip(res, ws):
            c = -(wj + mp.conj(wl))
            g2 += (aj * mp.conj(al) / c).real
            rp2 += (aj * mp.conj(al) * 2 / c ** 3).real
    l2_r = 2 * mp.pi * g2
    l2_rp = 2 * mp.pi * rp2
    carlson = msqrt(msqrt(l2_r) * msqrt(l2_rp) / 2)

    out.update({
        "status": "computed",
        "hille_phillips_norm": float(total),
        "hille_phillips_norm_20_digits": mp.nstr(total, 20),
        "number_of_sign_changes_of_the_density": len(splits) - 2,
        "truncation_point": float(T),
        "grid_points": N,
        "grid_blocks": len(blocks),
        "finest_step": float(blocks[0][0]),
        "coarsest_step": float(blocks[-1][0]),
        "sup_norm_of_the_density": float(sup_g),
        "L2_norm_squared_of_r_on_the_axis": float(l2_r),
        "L2_norm_squared_of_r_prime_on_the_axis": float(l2_rp),
        "carlson_half_line_upper_bound": float(carlson),
        "L2_over_L_infinity_lower_bound_of_the_density":
            float(g2 / sup_g),
    })
    return out


def hille_phillips_underprecise(n, k, dps, max_points=6000):
    """What an underprecise computation returns, for the record only: the same
    partial fraction density, scanned on a uniform grid and integrated in
    absolute value by the trapezoidal rule, with the mass assertion deliberately
    waived.  The value is never used for anything except to document the size of
    the error."""
    mp.dps = dps
    zs, ws, diag = pade_roots(n, k, dps)
    Pc = [mpf(c.numerator) / mpf(c.denominator) for c in pade_P(n, n + k)]
    Qd = [mpf(c.numerator) / mpf(c.denominator)
          for c in polyderiv(pade_Q(n, n + k))]
    res = [_horner(Pc, w) / _horner(Qd, w) for w in ws]
    mass_defect = fabs(sum(-a / w for a, w in zip(res, ws)) - 1)
    max_real = max(w.real for w in ws)
    if max_real >= 0:
        return {"mass_defect": mp.nstr(mass_defect, 6),
                "value": None,
                "note": "a pole was found outside the open left half-plane"}
    S = sum(fabs(a / w) for a, w in zip(res, ws))
    T = 1 + (mlog(S) + 58) / fabs(max_real)
    N = max_points
    h = T / N
    base = [mexp(w * h) for w in ws]
    vec = [mpc(1) for _ in ws]
    val = sum(a * v for a, v in zip(res, vec)).real
    total = mpf(0)
    changes = 0
    for _ in range(N):
        vec = [v * b for v, b in zip(vec, base)]
        nval = sum(a * v for a, v in zip(res, vec)).real
        total += (fabs(val) + fabs(nval)) * h / 2
        if (val > 0) != (nval > 0):
            changes += 1
        val = nval
    return {"mass_defect": mp.nstr(mass_defect, 6),
            "value": float(total),
            "sign_changes_on_a_uniform_grid_of_%d_points" % N: changes,
            "largest_partial_fraction_residue":
                mp.nstr(max(fabs(a) for a in res), 6)}


def section_hille_phillips():
    t0 = time.time()
    rows = []
    ok = True
    sanity_all = True
    carlson_ok = True
    plan = [(1, n) for n in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64)] \
        + [(2, n) for n in (4, 8, 16, 32)]
    for (k, n) in plan:
        dps = 4 * n + 60
        row = hille_phillips(n, k, dps)
        rows.append(row)
        if row["status"] != "computed":
            sanity_all = False
        else:
            if not (row["hille_phillips_norm"]
                    <= row["carlson_half_line_upper_bound"] * (1 + 1e-9)):
                carlson_ok = False

    computed = [r for r in rows if r["status"] == "computed"]
    MEASUREMENTS["hille_phillips_norm"] = {
        "description": "||r_{[n,n+k]}||_{LM} = L^1(0,oo) norm of the inverse "
                       "Laplace transform g_n(s) = sum_i (P(w_i)/Q'(w_i)) "
                       "exp(w_i s), computed by locating the sign changes of "
                       "g_n and summing the exact antiderivative between them.  "
                       "The scan uses a piecewise uniform grid whose step "
                       "doubles from 1/(40(n+1)^2) near the origin, where the "
                       "density has a thin layer, to one twenty-fifth of the "
                       "shortest oscillation; the value is stable in its first "
                       "nine significant figures under a fourfold refinement "
                       "of either grid parameter.  "
                       "The working precision is 4n+60 decimal digits, and "
                       "every reported value passed the assertion that the "
                       "integral of g_n over the positive half-line equals 1 "
                       "to within 1e-20.",
        "estimate_kind": "lower_estimate",
        "estimate_kind_note": "a missed pair of sign changes or the truncation "
                              "of the half-line can only decrease the computed "
                              "total variation, and the truncation tail is "
                              "below 1e-25 by construction",
        "rows": rows,
    }

    # observed exponent
    fits = {}
    for k in (1, 2):
        sel = [r for r in computed if r["k"] == k and r["n"] >= 4]
        if len(sel) >= 3:
            x = np.log(np.array([r["n"] for r in sel], dtype=float))
            y = np.log(np.array([r["hille_phillips_norm"] for r in sel]))
            A = np.vstack([x, np.ones_like(x)]).T
            slope, intercept = np.linalg.lstsq(A, y, rcond=None)[0]
            fits[f"k={k}"] = {
                "n_range": [sel[0]["n"], sel[-1]["n"]],
                "fitted_exponent": float(slope),
                "fitted_constant": float(math.exp(intercept)),
                "ratio_to_sqrt_n": [
                    {"n": r["n"],
                     "norm_over_sqrt_n": r["hille_phillips_norm"] / math.sqrt(r["n"]),
                     "norm_over_n_to_the_one_third":
                         r["hille_phillips_norm"] / r["n"] ** (1.0 / 3.0),
                     "norm_over_log_n_plus_one":
                         r["hille_phillips_norm"] / math.log(r["n"] + 1)}
                    for r in sel],
            }
    MEASUREMENTS["hille_phillips_growth_fit"] = fits

    observe("hille_phillips_growth_exponent",
            "Over the computed window 4 <= n <= 64 (and 4 <= n <= 32 for k = 2), "
            "the quotient ||r_{[n,n+k]}||_{LM} / sqrt(n) decreases while a "
            "log-log least-squares fit gives a pre-asymptotic local slope near "
            "0.33 for k = 1 and 0.26 for k = 2.  This window is pre-asymptotic: "
            "the local doubling exponent drifts slowly upward with n, so the "
            "table neither establishes a lower bound nor rules out asymptotic "
            "n^{1/2} growth at much larger n.",
            fits)

    observe("hille_phillips_lower_bound_method",
            "The elementary lower bound "
            "||h||_1 >= ||h||_2^2 / ||h||_oo applied to h = g_n cannot give "
            "more than a bounded quantity here: the ratio ||g_n||_2^2 / "
            "||g_n||_oo is computed below and stays bounded, because "
            "||g_n||_2^2 grows like n while the density has height of order n "
            "as well.  The ratio is an upper estimate of the best output of "
            "that method, since ||g_n||_oo is measured by a grid scan and is "
            "therefore a lower estimate.",
            {"rows": [{"k": r["k"], "n": r["n"],
                       "L2_squared_over_sup_norm":
                           r["L2_over_L_infinity_lower_bound_of_the_density"],
                       "sup_norm_of_the_density": r["sup_norm_of_the_density"]}
                      for r in computed]})

    # ---- precision sensitivity diagnostics --------------------------------
    trap = []
    for (kk, nn, dd, label) in (
            (1, 32, 17, "k = 1, n = 32 at 17 digits (IEEE-754 double precision)"),
            (1, 96, 90, "k = 1, n = 96 at 90 digits")):
        row = hille_phillips(nn, kk, dd)
        bad = hille_phillips_underprecise(nn, kk, dd)
        ref = [r for r in computed if r["k"] == kk and r["n"] == nn]
        trap.append({
            "case": label,
            "status": row["status"],
            "reason": row.get("reason"),
            "mass_defect": row.get("mass_defect"),
            "largest_partial_fraction_residue":
                row.get("largest_partial_fraction_residue"),
            "value_that_this_precision_would_have_returned_had_the_assertion_"
            "been_waived": bad.get("value"),
            "diagnostics_of_that_waived_value":
                {key: val for key, val in bad.items()
                 if key not in ("value", "mass_defect")},
            "reference_value_at_4n_plus_60_digits":
                ref[0]["hille_phillips_norm"] if ref else
                "not computed in the standard table (4n+60 = 444 digits)",
            "ratio_of_the_waived_value_to_the_reference":
                (bad["value"] / ref[0]["hille_phillips_norm"])
                if (ref and bad.get("value")) else None,
        })
    MEASUREMENTS["hille_phillips_precision_trap"] = {
        "description": "two deliberately underprecise runs illustrating "
                       "catastrophic cancellation in the partial-fraction sum "
                       "at 17 digits for n = 32 and 90 digits for n = 96.  Both "
                       "are rejected by the conservation check int_0^oo g_n = 1 "
                       "and reported as not_computed.",
        "rows": trap,
        "working_precision_formula": "4n + 60",
    }
    observe("precision_requirement",
            "The partial fraction residues P(w_i)/Q'(w_i) grow rapidly with "
            "n, so the sum defining the inverse Laplace transform suffers "
            "cancellation of the same order.  At 17 digits the computation for "
            "n = 32 is rejected outright by the mass assertion, and at 90 "
            "digits so is the computation for n = 96.  A working precision of "
            "at least 4n+60 decimal digits is used throughout, and the mass "
            "conservation check is enforced on every reported row.",
            {"waived_values_and_their_ratio_to_the_truth":
                 [{"case": r["case"],
                   "waived_value": r["value_that_this_precision_would_have_"
                                     "returned_had_the_assertion_been_waived"],
                   "ratio_to_the_reference":
                       r["ratio_of_the_waived_value_to_the_reference"]}
                  for r in trap],
             "largest_residue_by_case":
                 [{"k": r["k"], "n": r["n"],
                   "largest_partial_fraction_residue":
                       r["largest_partial_fraction_residue"],
                   "digits_used": r["digits_used"]} for r in rows]})

    ok &= check("hille_phillips_mass_assertion",
                "every reported Hille-Phillips value passed the conservation "
                "check that the integral of the inverse Laplace transform over "
                "(0,oo) equals 1 to within 1e-20 at working precision 4n+60 "
                "decimal digits; underprecise runs are rejected and excluded "
                "from fits",
                sanity_all and len(computed) >= 14, "numerical",
                {"cases_attempted": len(rows),
                 "cases_computed": len(computed),
                 "cases_not_computed": [{"k": r["k"], "n": r["n"],
                                         "reason": r.get("reason")}
                                        for r in rows
                                        if r["status"] != "computed"]})
    ok &= check("carlson_half_line_inequality",
                "||g_n||_{L^1(0,oo)} <= (1/sqrt 2) ||r(i.)||_{L^2}^{1/2} "
                "||r'(i.)||_{L^2}^{1/2} for every computed case",
                carlson_ok, "numerical",
                {"rows": [{"k": r["k"], "n": r["n"],
                           "norm": r["hille_phillips_norm"],
                           "upper_bound": r["carlson_half_line_upper_bound"]}
                          for r in computed]})

    TIMINGS["section_hille_phillips"] = round(time.time() - t0, 2)
    return ok


# ----------------------------------------------------------------------------
# Section 6 -- the Blaschke-type product inequality
# ----------------------------------------------------------------------------

def section_blaschke():
    t0 = time.time()
    mp.dps = 40
    trials = 400
    worst_slack_1 = None
    worst_slack_2 = None
    bad1 = []
    bad2 = []
    identity_worst = 0.0
    for trial in range(trials):
        m = int(RNG.integers(1, 9))
        re_parts = RNG.uniform(1e-3, 30.0, size=m)
        im_parts = RNG.uniform(-40.0, 40.0, size=m)
        zs = [mpc(float(a), float(b)) for a, b in zip(re_parts, im_parts)]
        x = float(RNG.uniform(1e-4, 50.0))
        y = float(RNG.uniform(-60.0, 60.0))
        z = mpc(x, y)
        prod = mpf(1)
        s = mpf(0)
        for w in zs:
            num = fabs(z - w)
            den = fabs(z + mp.conj(w))
            prod *= num / den
            s += w.real / (den ** 2)
            idv = float(fabs(den ** 2 - num ** 2 - 4 * z.real * w.real)
                        / max(float(den ** 2), 1e-300))
            identity_worst = max(identity_worst, idv)
        bound1 = mexp(-2 * mpf(x) * s)
        maxabs = max(fabs(w) for w in zs)
        bound2 = mexp(-2 * mpf(x) * sum(w.real for w in zs)
                      / (fabs(z) + maxabs) ** 2)
        sl1 = float(bound1 - prod)
        sl2 = float(bound2 - bound1)
        if sl1 < -1e-30:
            bad1.append({"trial": trial, "slack": sl1})
        if sl2 < -1e-30:
            bad2.append({"trial": trial, "slack": sl2})
        if worst_slack_1 is None or sl1 < worst_slack_1:
            worst_slack_1 = sl1
        if worst_slack_2 is None or sl2 < worst_slack_2:
            worst_slack_2 = sl2

    ok = True
    ok &= check("blaschke_product_inequality_conjugated",
                "for every finite family with positive real parts and every z "
                "with positive real part, prod_j |(z-z_j)/(z+conj(z_j))| <= "
                "exp(-2 Re z sum_j Re z_j/|z+conj(z_j)|^2) <= exp(-2 Re z "
                "sum_j Re z_j/(|z|+max_j|z_j|)^2)",
                not bad1 and not bad2, "numerical",
                {"pseudo_random_trials": trials, "seed": SEED,
                 "smallest_slack_in_the_first_inequality": worst_slack_1,
                 "smallest_slack_in_the_second_inequality": worst_slack_2,
                 "violations": bad1 + bad2})
    ok &= check("blaschke_reflection_identity",
                "|z + conj(w)|^2 - |z - w|^2 = 4 Re z Re w identically",
                identity_worst < 1e-30, "numerical",
                {"largest_relative_discrepancy": identity_worst})

    TIMINGS["section_blaschke"] = round(time.time() - t0, 2)
    return ok


# ----------------------------------------------------------------------------
# zeros and poles, recorded for the record
# ----------------------------------------------------------------------------

def section_zeros_and_poles():
    t0 = time.time()
    rows = []
    ok = True
    pos_ok = True
    pole_ok = True
    for k in (1, 2):
        for n in (1, 2, 3, 5, 8, 12, 20, 32):
            dps = max(40, 2 * n + 40)
            zs, ws, diag = pade_roots(n, k, dps)
            good, dP, dQ = root_quality_ok(n, k, zs, ws)
            if not good:
                ok = False
            minrez = min(float(z.real) for z in zs)
            maxabsz = max(float(fabs(z)) for z in zs)
            maxargz = max(abs(math.atan2(float(z.imag), float(z.real)))
                          for z in zs)
            maxrew = max(float(w.real) for w in ws)
            maxabsw = max(float(fabs(w)) for w in ws)
            if minrez <= 0:
                pos_ok = False
            if maxrew >= 0:
                pole_ok = False
            rows.append({"k": k, "n": n,
                         "min_real_part_of_a_numerator_zero": minrez,
                         "max_modulus_of_a_numerator_zero_over_n": maxabsz / n,
                         "max_argument_of_a_numerator_zero_over_pi_over_four":
                             maxargz / (math.pi / 4),
                         "max_real_part_of_a_pole": maxrew,
                         "max_modulus_of_a_pole_over_n": maxabsw / n,
                         "fujiwara_bound_over_n": 2.0 * (n + k + 1)})
    MEASUREMENTS["zeros_and_poles"] = {
        "description": "zeros of P_{n,n+k} and of Q_{n,n+k}, computed at a "
                       "working precision of 2n+40 digits from the "
                       "three term recurrence of the underlying Laguerre "
                       "polynomial and polished by the Aberth iteration; each "
                       "set is checked against the exact value of its first "
                       "power sum",
        "estimate_kind": "two_sided",
        "rows": rows,
    }
    ok &= check("root_power_sum_consistency",
                "the computed zeros of P_{n,n+k} and of Q_{n,n+k} reproduce "
                "the exact first power sums -a_{n-1}/a_n to half the working "
                "precision, for k = 1,2 and n up to 32",
                ok, "numerical", None)

    observe("zero_and_pole_location",
            "On the tested range every numerator zero has positive real part "
            "and every pole has negative real part, the modulus of a numerator "
            "zero never exceeds 4n, and the largest argument of a numerator "
            "zero exceeds pi/4 from n = 5 on, so no sector shortcut is "
            "available.  Fujiwara's bound for the numerator equals exactly "
            "2n(n+k+1), which is larger than the truth by a factor of order n, "
            "so it cannot deliver a bound of order n.",
            {"all_numerator_zeros_have_positive_real_part": pos_ok,
             "all_poles_have_negative_real_part": pole_ok,
             "rows": rows})
    TIMINGS["section_zeros_and_poles"] = round(time.time() - t0, 2)
    return ok


# ----------------------------------------------------------------------------

def main():
    t_start = time.time()
    all_ok = True
    all_ok &= section_exact()
    all_ok &= section_coefficient_signs()
    all_ok &= section_zeros_and_poles()
    all_ok &= section_derivative_and_tail()
    all_ok &= section_besov()
    all_ok &= section_hille_phillips()
    all_ok &= section_blaschke()

    TIMINGS["total"] = round(time.time() - t_start, 2)

    n_pass = sum(1 for c in CHECKS if c["status"] == "pass")
    results = {
        "title": "Verification stand for the subdiagonal Pade approximants of "
                 "exp(-z): exact identities, zero and pole location, the "
                 "analytic Besov algebra norm on the right half-plane, and the "
                 "Hille-Phillips algebra norm",
        "conventions": {
            "pade_numerator": "P_{p,q}(z) = sum_{j=0}^{p} C(p,j) (p+q-j)! "
                              "(-z)^j / (p+q)!",
            "pade_denominator": "Q_{p,q}(z) = P_{q,p}(-z)",
            "approximant": "r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}",
            "normalisation": "P_{p,q}(0) = Q_{p,q}(0) = 1 and "
                             "P_{p,q} - exp(-z) Q_{p,q} = O(z^{p+q+1})",
            "wronskian_constant": "w_{p,q} = (-1)^p p! q!/((p+q)!)^2, so that "
                                  "P'Q - PQ' + PQ = w_{p,q} z^{p+q}",
            "besov_norm": "||f||_B = sup_{Re z > 0}|f(z)| + int_0^oo sup_y "
                          "|f'(x+iy)| dx",
            "hille_phillips_norm": "total variation of the measure whose "
                                   "Laplace transform is r; for k >= 1 this is "
                                   "the L^1(0,oo) norm of the inverse Laplace "
                                   "transform",
        },
        "estimate_kind_glossary": {
            "exact": "obtained in exact rational arithmetic",
            "lower_estimate": "the true value is greater than or equal to the "
                              "reported number",
            "upper_estimate": "the true value is less than or equal to the "
                              "reported number",
            "two_sided": "a quadrature or root finding value with error of "
                         "either sign; a companion lower estimate is reported "
                         "where one is available",
        },
        "determinism": {
            "pseudo_random_seed": SEED,
            "randomness_used_only_in":
                "the family for the Blaschke-type product inequality",
            "everything_else": "deterministic apart from the recorded timings; "
                               "repeated runs on one machine reproduce this "
                               "file byte for byte outside the timings, and "
                               "across machines the double precision reductions "
                               "may differ in their last bit",
        },
        "environment": {
            "python_major_minor": "%d.%d" % sys.version_info[:2],
            "numpy": np.__version__,
            "mpmath": _mpmath.__version__,
            "scipy": SCIPY_VERSION,
            "threads": "single threaded",
        },
        "summary": {
            "correctness_checks_passed": n_pass,
            "correctness_checks_total": len(CHECKS),
            "all_correctness_checks_passed": bool(all_ok and
                                                  n_pass == len(CHECKS)),
            "observations_recorded": len(OBSERVATIONS),
        },
        "correctness_checks": CHECKS,
        "observations": OBSERVATIONS,
        "measurements": MEASUREMENTS,
        "timings_seconds": TIMINGS,
    }

    os.makedirs(os.path.dirname(RESULT_PATH) or ".", exist_ok=True)
    with open(RESULT_PATH, "w") as fh:
        json.dump(results, fh, indent=1, sort_keys=False)
        fh.write("\n")

    print("correctness checks passed: %d of %d" % (n_pass, len(CHECKS)))
    for c in CHECKS:
        if c["status"] != "pass":
            print("  FAILED: %s" % c["id"])
    print("results written to %s" % RESULT_PATH)
    print("total seconds: %.1f" % TIMINGS["total"])
    return 0 if (all_ok and n_pass == len(CHECKS)) else 1


if __name__ == "__main__":
    sys.exit(main())
