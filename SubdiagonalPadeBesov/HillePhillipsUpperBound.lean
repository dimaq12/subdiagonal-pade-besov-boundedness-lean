/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SubdiagonalPadeBesov.BesovUniformBoundedness

set_option maxSynthPendingDepth 3
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Carlson's inequality on the half-line and the `O(n^{1/2})` Hille–Phillips upper bound

Let `r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}` be the `k`-th subdiagonal Padé approximant of `exp(-z)`
(`padeRatio n (n+k)`), `k ∈ {1,2}`.  Since all its poles lie in the open left half-plane
(`padeQ_root_re_neg`) and `r_{[n,n+k]}` is strictly proper (`n < n + k` for `k ≥ 1`), it is
the Laplace transform of an integrable exponential-sum density `g_{n,k}` on `(0,∞)` (with no
atom at `0`); the Hille–Phillips (Laplace–Stieltjes algebra) norm equals `‖g_{n,k}‖_{L^1(0,∞)}`
for the density `g_{n,k}` satisfying
`r_{[n,n+k]}(z) = ∫_0^∞ e^{-zs} g_{n,k}(s) ds`.

This module contains three things.

## 1. Carlson's inequality on the half-line (unconditional)

`carlson_half_line`: for any `g : ℝ → ℂ` whose square and second moment are integrable on
`(0,∞)`,
```
∫_0^∞ |g(s)| ds ≤ sqrt (π * sqrt ((∫_0^∞ |g|^2) * (∫_0^∞ s^2 |g|^2))).
```
The proof is the pointwise arithmetic–geometric mean estimate
`|g| ≤ λ/2 · (1 + (bs)^2)⁻¹ + (2λ)⁻¹ (1 + (bs)^2)|g|^2` integrated against the Cauchy weight,
followed by the optimisation in the two parameters `b, λ > 0`.  Over the real pairing
`∫_0^∞ |g|^2 = (2π)⁻¹ ‖r(i·)‖_{L^2(ℝ)}^2`, `∫_0^∞ s^2|g|^2 = (2π)⁻¹ ‖r'(i·)‖_{L^2(ℝ)}^2`
this becomes the statement in the form it is used here (`carlson_imagAxis`):
```
‖g‖_{L^1(0,∞)} ≤ 2^{-1/2} ‖r(i·)‖_{L^2(ℝ)}^{1/2} ‖r'(i·)‖_{L^2(ℝ)}^{1/2}.
```

**Note on Fourier normalisation.**  In the whole-line Fourier normalisation
`\hat f(ξ) = ∫_ℝ f(x) e^{-iξx} dx`, the Gaussian `f(x) = e^{-x^2/2}` has
`\hat f(ξ) = sqrt(2π) e^{-ξ^2/2}`, hence
`‖\hat f‖_{L^1} = 2π = 6.28319…`, `‖f‖_{L^2} = π^{1/4} = 1.33133…`,
`‖f'‖_{L^2} = (sqrt π/2)^{1/2} = 0.94140…`, so any constant `C` in
`‖\hat f‖_{L^1} ≤ C ‖f‖_2^{1/2} ‖f'‖_2^{1/2}` must satisfy
`C ≥ 2^{5/4} π^{3/4} = 5.6124…` (in particular neither `sqrt π` nor `sqrt (2π)` is valid in that
normalisation).  The half-line statement proved here uses the Plancherel pairing above: its
constant is `sqrt π` for the pair `(‖g‖_2, ‖s g‖_2)` and `2^{-1/2}` for the pair
`(‖r(i·)‖_2, ‖r'(i·)‖_2)`.

## 2. The quadratic bounds on the imaginary axis (unconditional)

`integral_normSq_padeRatio_imagAxis_le`:
`∫_ℝ |r_{[n,n+k]}(it)|^2 dt ≤ 36 π n`, and
`integral_normSq_deriv_padeRatio_imagAxis_le`:
`∫_ℝ |r'_{[n,n+k]}(it)|^2 dt ≤ 576 π n`, for `k ∈ {1,2}` and every `n ≥ 1`.
Both are proved outright from the material already in the library: the weighted
imaginary-axis bound `(1 + t^2/n^2)|P(it)|^2 ≤ 36 |Q(it)|^2`
(`weighted_normSq_imagAxis_le`, itself a consequence of the exact coefficient recursion and
its positivity), the Wronskian form of the derivative (`deriv_padeRatio_add`), the uniform
derivative bound `|r'(it)| ≤ 3/2` (`abs_deriv_padeRatio_imag_axis_le`), and the one-term lower
bound `|Q(it)|^2 ≥ (n!/(2n+k)!)^2 t^{2(n+k)}` for the high-frequency decay of the Wronskian
term.  Numerical evaluation gives `‖r(i·)‖_2^2/n ≈ 5.34` and
`‖r'(i·)‖_2^2/n ≈ 4.13` for `k = 1`, so the constants `36` and `576` are crude but of the
right order; only the order in `n` matters here.

## 3. The conclusion, and what is carried as a hypothesis

The passage from the imaginary-axis `L^2` data to `‖g‖_{L^1(0,∞)}` is Plancherel's theorem on
the line together with the dictionary between the Laplace transform on the half-line and the
Fourier transform on the line.  Neither is available in the library in a form that applies to
this situation, and this module does **not** prove them.  They are carried, explicitly and
with no other analytic content, in the structure `LaplaceRepresentation f g`, whose five
fields are: integrability of `|g|^2` and of `s^2|g|^2` on `(0,∞)`; the Laplace
representation `f(z) = ∫_0^∞ e^{-zs} g(s) ds` on the right half-plane; and the two Plancherel
identities
```
2π ∫_0^∞ |g|^2 = ∫_ℝ |f(it)|^2 dt,      2π ∫_0^∞ s^2|g|^2 = ∫_ℝ |f'(it)|^2 dt.
```
The second follows from the first applied to `s g(s)`, whose transform is `f'`, since
`d/dt f(it) = i f'(it)`.  Conditionally on `LaplaceRepresentation (padeRatio n (n + k)) g`,
`hillePhillips_upper_bound` gives
```
‖g_{n,k}‖_{L^1(0,∞)} ≤ 16 sqrt n            (k ∈ {1,2}, n ≥ 1),
```
with the explicit constant `sqrt (72 π) = 15.0398…` before rounding
(`hillePhillips_upper_bound_sharp`).

## The matching lower bound is NOT proved here, and the sharp exponent is open

No lower bound on `‖r_{[n,n+k]}‖_{LM}` is stated or proved in this module, and none should be
read into it.  Three honest remarks.

* The elementary inequality `‖h‖_{L^1} ≥ ‖h‖_{L^2}^2/‖h‖_{L^∞}` applied to
  `h = g_{n,k}` **cannot** give a lower bound growing with `n`.  Indeed
  `‖g‖_{L^2}^2 = (2π)^{-1}‖r(i·)‖_{L^2}^2 ≍ n`, while `∫_0^∞ g_{n,k} = r_{[n,n+k]}(0) = 1` and
  `g_{n,k}(0^+) = lim_{z→∞} z r_{[n,n+k]}(z) = (-1)^n (n+1)` for `k = 1`, so
  `‖g_{n,k}‖_{L^∞} ≍ n` as well and the ratio is `Θ(1)`.  The method yields `Ω(1)` and never
  more.
* Numerically, over `4 ≤ n ≤ 64` the log-log least-squares slope of `‖r_{[n,n+k]}‖_{LM}` is
  `0.3315` for `k = 1` and `0.2562` for `k = 2` (over `4 ≤ n ≤ 32`), i.e. pre-asymptotically
  near `1/3`: `‖r_{[n,n+1]}‖_{LM}/n^{1/2}` falls from `0.9867` at `n = 4` to `0.6176` at
  `n = 64`, whereas `‖r_{[n,n+1]}‖_{LM}/n^{1/3}` stays between `1.21` and `1.24` over the same
  window.  At larger degrees (`n = 1024 … 8192`) the local exponent drifts upward and
  `‖r_{[n,n+1]}‖_{LM}/n^{1/2}` decreases much more slowly (`0.462` down to `0.414`), consistent
  with a possible asymptotic `Θ(n^{1/2})` rate masked at small `n` by subleading terms.
* Consequently **the sharp growth exponent of `‖r_{[n,n+k]}‖_{LM}` remains open** in the absence
  of a rigorous growing lower bound.  Note also the elementary algebra embedding: for
  `f(z) = c + ∫_0^∞ e^{-zs} g(s) ds`, one has `‖f‖_{H^∞} ≤ |c| + ‖g‖_{L^1} = ‖f‖_{LM}` and
  `‖f‖_{B_0} ≤ ∫_0^∞ ∫_0^∞ s e^{-sx} |g(s)| ds dx = ‖g‖_{L^1} ≤ ‖f‖_{LM}`, so
  `‖f‖_{B} ≤ 2 ‖f‖_{LM}` (the factor `2` is needed: at `n = 1`, `‖r_{[1,2]}‖_{LM} ≈ 1.374`
  whereas `‖r_{[1,2]}‖_{B} ≈ 2.232`).
-/

namespace SubdiagonalPadeBesov

open Polynomial Complex Finset MeasureTheory Set

/-! ## Elementary square-root arithmetic -/

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- From `x ≤ λ u + v/λ` for every `λ > 0` one gets `x ≤ 2 sqrt (u v)`. -/
theorem le_two_mul_sqrt_of_forall {x u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : ∀ lam : ℝ, 0 < lam → x ≤ lam * u + v / lam) :
    x ≤ 2 * Real.sqrt (u * v) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ u = a ^ 2 :=
    ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, (Real.sq_sqrt hu.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ v = c ^ 2 :=
    ⟨Real.sqrt v, Real.sqrt_pos.mpr hv, (Real.sq_sqrt hv.le).symm⟩
  have h1 := h (c / a) (div_pos hc ha)
  have e : c / a * a ^ 2 + c ^ 2 / (c / a) = 2 * (a * c) := by
    field_simp
    ring
  rw [e] at h1
  have e2 : Real.sqrt (a ^ 2 * c ^ 2) = a * c := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [e2]
  exact h1

/-! ## The Cauchy weight on the half-line -/

/-- The Cauchy weight `(1 + (b s)^2)⁻¹` is integrable on `(0,∞)`. -/
theorem integrableOn_cauchyWeight {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => (1 + (b * s) ^ 2)⁻¹) (Ioi 0) := by
  have hI : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Ioi (b * 0)) := by
    rw [mul_zero]
    exact integrable_inv_one_add_sq.integrableOn
  exact (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => (1 + u ^ 2)⁻¹) 0 hb).mpr hI

/-- `∫_0^∞ (1 + (b s)^2)⁻¹ ds = π/(2b)` for `b > 0`. -/
theorem integral_cauchyWeight {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), (1 + (b * s) ^ 2)⁻¹ = Real.pi / (2 * b) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => (1 + u ^ 2)⁻¹) 0 hb
  simp only [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero,
    sub_zero] at h
  rw [h]
  field_simp

/-! ## Carlson's inequality on the half-line -/

/-- The pointwise arithmetic–geometric mean estimate behind Carlson's inequality. -/
theorem carlson_pointwise {b lam : ℝ} (hlam : 0 < lam) (v : ℝ) (s : ℝ) :
    v ≤ lam / 2 * (1 + (b * s) ^ 2)⁻¹ + 1 / (2 * lam) * ((1 + (b * s) ^ 2) * v ^ 2) := by
  have hW1 : (1 : ℝ) ≤ 1 + (b * s) ^ 2 := by nlinarith [sq_nonneg (b * s)]
  have hW0 : (0 : ℝ) < 1 + (b * s) ^ 2 := by linarith
  have hWne : (1 + (b * s) ^ 2) ≠ 0 := ne_of_gt hW0
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  rw [← sub_nonneg]
  have heq : lam / 2 * (1 + (b * s) ^ 2)⁻¹ + 1 / (2 * lam) * ((1 + (b * s) ^ 2) * v ^ 2) - v
      = (lam - (1 + (b * s) ^ 2) * v) ^ 2 / (2 * lam * (1 + (b * s) ^ 2)) := by
    field_simp
    ring
  rw [heq]
  positivity

/-- The two-parameter bound: for every `b, λ > 0`. -/
theorem carlson_two_param (g : ℝ → ℂ)
    (hg2 : IntegrableOn (fun s : ℝ => ‖g s‖ ^ 2) (Ioi 0))
    (hsg2 : IntegrableOn (fun s : ℝ => s ^ 2 * ‖g s‖ ^ 2) (Ioi 0))
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) :
    ∫ s in Ioi (0 : ℝ), ‖g s‖
      ≤ lam * (Real.pi / (4 * b))
        + ((∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2)
            + b ^ 2 * ∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2) / (2 * lam) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  have hw := integrableOn_cauchyWeight hb
  have hMint : IntegrableOn (fun s : ℝ => lam / 2 * (1 + (b * s) ^ 2)⁻¹
      + (1 / (2 * lam) * ‖g s‖ ^ 2 + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2))) (Ioi 0) :=
    (hw.const_mul _).add ((hg2.const_mul _).add (hsg2.const_mul _))
  have hmono : (∫ s in Ioi (0 : ℝ), ‖g s‖)
      ≤ ∫ s in Ioi (0 : ℝ), (lam / 2 * (1 + (b * s) ^ 2)⁻¹
          + (1 / (2 * lam) * ‖g s‖ ^ 2 + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => norm_nonneg _) hMint
      (Filter.Eventually.of_forall fun s => ?_)
    calc ‖g s‖ ≤ lam / 2 * (1 + (b * s) ^ 2)⁻¹
          + 1 / (2 * lam) * ((1 + (b * s) ^ 2) * ‖g s‖ ^ 2) := carlson_pointwise hlam _ s
      _ = lam / 2 * (1 + (b * s) ^ 2)⁻¹
          + (1 / (2 * lam) * ‖g s‖ ^ 2 + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2)) := by ring
  have e2 : (∫ s in Ioi (0 : ℝ), (1 / (2 * lam) * ‖g s‖ ^ 2
          + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2)))
      = (∫ s in Ioi (0 : ℝ), 1 / (2 * lam) * ‖g s‖ ^ 2)
        + ∫ s in Ioi (0 : ℝ), b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2) :=
    integral_add (hg2.const_mul _) (hsg2.const_mul _)
  have e1 : (∫ s in Ioi (0 : ℝ), (lam / 2 * (1 + (b * s) ^ 2)⁻¹
          + (1 / (2 * lam) * ‖g s‖ ^ 2 + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2))))
      = (∫ s in Ioi (0 : ℝ), lam / 2 * (1 + (b * s) ^ 2)⁻¹)
        + ∫ s in Ioi (0 : ℝ), (1 / (2 * lam) * ‖g s‖ ^ 2
          + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2)) :=
    integral_add (hw.const_mul _) ((hg2.const_mul _).add (hsg2.const_mul _))
  have hsplit : (∫ s in Ioi (0 : ℝ), (lam / 2 * (1 + (b * s) ^ 2)⁻¹
          + (1 / (2 * lam) * ‖g s‖ ^ 2 + b ^ 2 / (2 * lam) * (s ^ 2 * ‖g s‖ ^ 2))))
      = lam / 2 * (Real.pi / (2 * b))
        + (1 / (2 * lam) * (∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2)
          + b ^ 2 / (2 * lam) * ∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2) := by
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cauchyWeight hb]
  rw [hsplit] at hmono
  refine hmono.trans (le_of_eq ?_)
  field_simp
  ring

/-- The two-parameter optimisation behind Carlson's inequality. -/
theorem carlson_optimise {X A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ b : ℝ, 0 < b → ∀ lam : ℝ, 0 < lam →
      X ≤ lam * (Real.pi / (4 * b)) + (A + b ^ 2 * B) / (2 * lam)) :
    X ≤ Real.sqrt (Real.pi * Real.sqrt (A * B)) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ, 0 < p ∧ A = p ^ 2 :=
    ⟨Real.sqrt A, Real.sqrt_pos.mpr hA, (Real.sq_sqrt hA.le).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ B = q ^ 2 :=
    ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, (Real.sq_sqrt hB.le).symm⟩
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hsqrt : Real.sqrt (p ^ 2 * q ^ 2) = p * q := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hkey : ∀ lam : ℝ, 0 < lam → X ≤ lam * (Real.pi * q / (4 * p)) + p ^ 2 / lam := by
    intro lam hlam
    have hth := h (p / q) (div_pos hp hq) lam hlam
    have e1 : Real.pi / (4 * (p / q)) = Real.pi * q / (4 * p) := by field_simp
    have e2 : (p ^ 2 + (p / q) ^ 2 * q ^ 2) / (2 * lam) = p ^ 2 / lam := by
      field_simp
      ring
    rw [e1, e2] at hth
    exact hth
  have h2 := le_two_mul_sqrt_of_forall (x := X) (u := Real.pi * q / (4 * p)) (v := p ^ 2)
    (by positivity) (by positivity) hkey
  refine h2.trans (le_of_eq ?_)
  have h4 : Real.pi * q / (4 * p) * p ^ 2 = Real.pi * (p * q) / 4 := by
    field_simp
  rw [h4, Real.sqrt_div (by positivity) 4, sqrt_four]
  ring

/-- **Carlson's inequality on the half-line.**  For `g : ℝ → ℂ` with `|g|^2` and `s^2|g|^2`
integrable on `(0,∞)`,
`∫_0^∞ |g| ≤ sqrt (π sqrt ((∫_0^∞ |g|^2)(∫_0^∞ s^2|g|^2)))`, i.e.
`‖g‖_{L^1} ≤ sqrt π ‖g‖_{L^2}^{1/2} ‖s g‖_{L^2}^{1/2}`. -/
theorem carlson_half_line (g : ℝ → ℂ)
    (hg2 : IntegrableOn (fun s : ℝ => ‖g s‖ ^ 2) (Ioi 0))
    (hsg2 : IntegrableOn (fun s : ℝ => s ^ 2 * ‖g s‖ ^ 2) (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), ‖g s‖
      ≤ Real.sqrt (Real.pi * Real.sqrt ((∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2)
          * ∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2)) := by
  have hA0 : (0 : ℝ) ≤ ∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2 :=
    integral_nonneg fun s => sq_nonneg _
  have hB0 : (0 : ℝ) ≤ ∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2 :=
    integral_nonneg fun s => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with hA | hApos
  · have hae : (fun s : ℝ => ‖g s‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _) hg2).mp hA.symm
    have h0 : ∫ s in Ioi (0 : ℝ), ‖g s‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with s hs
      have hs' : ‖g s‖ ^ 2 = 0 := hs
      have : ‖g s‖ = 0 := by nlinarith [norm_nonneg (g s)]
      exact this
    rw [h0]
    positivity
  rcases eq_or_lt_of_le hB0 with hB | hBpos
  · have hae : (fun s : ℝ => s ^ 2 * ‖g s‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsg2).mp
        hB.symm
    have h0 : ∫ s in Ioi (0 : ℝ), ‖g s‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with s hs hmem
      have hspos : (0 : ℝ) < s := hmem
      have hs' : s ^ 2 * ‖g s‖ ^ 2 = 0 := hs
      have hs2 : (0 : ℝ) < s ^ 2 := by positivity
      have hgz : ‖g s‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hs' with h1 | h1
        · exact absurd h1 (ne_of_gt hs2)
        · exact h1
      have : ‖g s‖ = 0 := by nlinarith [norm_nonneg (g s)]
      exact this
    rw [h0]
    positivity
  · exact carlson_optimise hApos hBpos
      (fun b hb lam hlam => carlson_two_param g hg2 hsg2 hb hlam)

/-! ## The scaled Cauchy majorant on the line -/

/-- The majorant `(1 + (t/n)^2)⁻¹` used for the imaginary-axis `L^2` bounds. -/
noncomputable def cauchyMaj (n : ℕ) (t : ℝ) : ℝ := (1 + ((n : ℝ)⁻¹ * t) ^ 2)⁻¹

theorem cauchyMaj_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    cauchyMaj n t = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + t ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : 1 + ((n : ℝ)⁻¹ * t) ^ 2 = ((n : ℝ) ^ 2 + t ^ 2) / (n : ℝ) ^ 2 := by
    field_simp
  unfold cauchyMaj
  rw [h1, inv_div]

theorem cauchyMaj_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cauchyMaj n t := by
  unfold cauchyMaj
  positivity

theorem integrable_cauchyMaj (n : ℕ) (hn : 1 ≤ n) : Integrable (cauchyMaj n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : ((n : ℝ)) ≠ 0 := by linarith
  unfold cauchyMaj
  exact integrable_inv_one_add_mul_sq (inv_ne_zero hn0)

theorem integral_cauchyMaj (n : ℕ) (hn : 1 ≤ n) :
    ∫ t : ℝ, cauchyMaj n t = Real.pi * n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  unfold cauchyMaj
  rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hn0)]
  field_simp

/-! ## The quadratic bound for the approximant on the imaginary axis -/

/-- `|r_{[n,n+k]}(it)|^2 ≤ 36 (1 + (t/n)^2)⁻¹` for `k ∈ {1,2}` and `n ≥ 1`. -/
theorem normSq_padeRatio_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) (t : ℝ) :
    ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2 ≤ 36 * cauchyMaj n t := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hQ : aeval (I * (t : ℂ)) (padeQ n (n + k)) ≠ 0 := by
    rcases hk with rfl | rfl
    · exact padeQ_first_ne_zero n t
    · exact padeQ_second_ne_zero n t
  have hQn : (0 : ℝ) < ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ := norm_pos_iff.mpr hQ
  have hden : (0 : ℝ) < (n : ℝ) ^ 2 + t ^ 2 := by positivity
  have hw := weighted_normSq_imagAxis_le n k hk hn t
  have hid : (n : ℝ) ^ 2 * ((1 + t ^ 2 / (n : ℝ) ^ 2)
      * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2)
      = ((n : ℝ) ^ 2 + t ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 := by
    field_simp
  have hw' : ((n : ℝ) ^ 2 + t ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      ≤ 36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hw (le_of_lt (by positivity : (0 : ℝ) < (n : ℝ) ^ 2))
    rw [hid] at h
    linarith
  rw [cauchyMaj_eq n hn t]
  unfold padeRatio
  rw [norm_div, div_pow, div_le_iff₀ (pow_pos hQn 2),
    show (36 : ℝ) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + t ^ 2))
        * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2
      = (36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2)
          / ((n : ℝ) ^ 2 + t ^ 2) by field_simp,
    le_div_iff₀ hden]
  calc ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 * ((n : ℝ) ^ 2 + t ^ 2)
      = ((n : ℝ) ^ 2 + t ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 := by ring
    _ ≤ 36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := hw'

/-- **The quadratic bound on the imaginary axis**: `∫_ℝ |r_{[n,n+k]}(it)|^2 dt ≤ 36 π n`. -/
theorem integral_normSq_padeRatio_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) :
    ∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2 ≤ 36 * Real.pi * n := by
  have hmaj : Integrable (fun t : ℝ => 36 * cauchyMaj n t) :=
    (integrable_cauchyMaj n hn).const_mul _
  have h := integral_mono_of_nonneg
    (f := fun t : ℝ => ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2)
    (Filter.Eventually.of_forall fun t => sq_nonneg _) hmaj
    (Filter.Eventually.of_forall fun t => normSq_padeRatio_imagAxis_le n k hk hn t)
  rw [integral_const_mul, integral_cauchyMaj n hn] at h
  linarith

/-! ## The high-frequency decay of the approximant and of its derivative -/

/-- `|r_{[n,n+k]}(it)| ≤ 6n/|t|`. -/
theorem norm_padeRatio_imagAxis_decay (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < |t|) :
    ‖padeRatio n (n + k) (I * (t : ℂ))‖ ≤ 6 * (n : ℝ) / |t| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hQ : aeval (I * (t : ℂ)) (padeQ n (n + k)) ≠ 0 := by
    rcases hk with rfl | rfl
    · exact padeQ_first_ne_zero n t
    · exact padeQ_second_ne_zero n t
  have hQn : (0 : ℝ) < ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ := norm_pos_iff.mpr hQ
  have hw := weighted_normSq_imagAxis_le n k hk hn t
  have hid : (n : ℝ) ^ 2 * ((1 + t ^ 2 / (n : ℝ) ^ 2)
      * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2)
      = ((n : ℝ) ^ 2 + t ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 := by
    field_simp
  have hw' : ((n : ℝ) ^ 2 + t ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      ≤ 36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hw (le_of_lt (by positivity : (0 : ℝ) < (n : ℝ) ^ 2))
    rw [hid] at h
    linarith
  have hsq : (‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ * |t|) ^ 2
      ≤ (6 * (n : ℝ) * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖) ^ 2 := by
    have hmid : ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 * t ^ 2
        ≤ 36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
      nlinarith [hw', mul_nonneg (sq_nonneg ((n : ℝ)))
        (sq_nonneg ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖)]
    calc (‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ * |t|) ^ 2
        = ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ 36 * (n : ℝ) ^ 2 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := hmid
      _ = (6 * (n : ℝ) * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖) ^ 2 := by ring
  have hle : ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ * |t|
      ≤ 6 * (n : ℝ) * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  unfold padeRatio
  rw [norm_div, div_le_div_iff₀ hQn ht]
  exact hle

/-- The factorial/power inequality behind the decay of the Wronskian term. -/
theorem wronskNumer_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {t : ℝ} (ht : (n : ℝ) < |t|) :
    (Nat.factorial n : ℝ) * Nat.factorial (n + k) * (|t| ^ (n + (n + k)) * |t|)
      ≤ 6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * (n + k)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have ht0 : (0 : ℝ) < |t| := lt_trans hn0 ht
  have hfp : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  rcases hk with rfl | rfl
  · have he : |t| ^ (n + (n + 1)) * |t| = |t| ^ (2 * (n + 1)) := by
      rw [← pow_succ]
      congr 1
      omega
    have hfs : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * Nat.factorial n := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hX : (0 : ℝ) ≤ |t| ^ (2 * (n + 1)) := by positivity
    have hmain : (Nat.factorial n : ℝ) * (((n : ℝ) + 1) * Nat.factorial n)
        ≤ 6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 := by
      nlinarith [mul_pos hfp hfp, hn1]
    calc (Nat.factorial n : ℝ) * Nat.factorial (n + 1) * (|t| ^ (n + (n + 1)) * |t|)
        = ((Nat.factorial n : ℝ) * (((n : ℝ) + 1) * Nat.factorial n)) * |t| ^ (2 * (n + 1)) := by
          rw [he, hfs]
      _ ≤ (6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2) * |t| ^ (2 * (n + 1)) :=
          mul_le_mul_of_nonneg_right hmain hX
      _ = 6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * (n + 1)) := by ring
  · have he : |t| ^ (n + (n + 2)) * |t| = |t| ^ (2 * n + 3) := by
      rw [← pow_succ]
      congr 1
      omega
    have he2 : |t| ^ (2 * (n + 2)) = |t| ^ (2 * n + 3) * |t| := by
      rw [← pow_succ]
      congr 1
    have hfs : (Nat.factorial (n + 2) : ℝ) = ((n : ℝ) + 2) * (((n : ℝ) + 1) * Nat.factorial n) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hmain : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) * |t| := by
      nlinarith [ht, hn1, hn0]
    calc (Nat.factorial n : ℝ) * Nat.factorial (n + 2) * (|t| ^ (n + (n + 2)) * |t|)
        = (((n : ℝ) + 2) * ((n : ℝ) + 1))
            * ((Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * n + 3)) := by
          rw [he, hfs]
          ring
      _ ≤ (6 * (n : ℝ) * |t|) * ((Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * n + 3)) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = 6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 * (|t| ^ (2 * n + 3) * |t|) := by ring
      _ = 6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * (n + 2)) := by rw [he2]

/-- The Wronskian term in `r' + r = w z^{2n+k}/Q(z)^2` decays like `n/|t|` on the imaginary
axis beyond `|t| = n`. -/
theorem norm_wronskTerm_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n)
    {t : ℝ} (ht : (n : ℝ) < |t|) :
    ‖(algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
        / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2‖ ≤ 6 * (n : ℝ) / |t| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have ht0 : (0 : ℝ) < |t| := lt_trans hn0 ht
  have hQ : aeval (I * (t : ℂ)) (padeQ n (n + k)) ≠ 0 := by
    rcases hk with rfl | rfl
    · exact padeQ_first_ne_zero n t
    · exact padeQ_second_ne_zero n t
  have hQ2 : (0 : ℝ) < ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hQ) 2
  have hIt : ‖I * (t : ℂ)‖ = |t| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hev : ∀ j : ℕ, t ^ (2 * j) = |t| ^ (2 * j) := by
    intro j
    rw [← abs_pow]
    exact (abs_of_nonneg (by rw [pow_mul]; positivity)).symm
  have hlow : ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * |t| ^ (2 * (n + k))
      ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
    have h := qCoeff_two_term_le n k hk t
    rw [hev n, hev (n + k), qCoeff_at_top n k] at h
    have h0 : 0 ≤ qCoeff n k n * |t| ^ (2 * n) :=
      mul_nonneg (qCoeff_nonneg n k hk n (by omega)) (by positivity)
    linarith
  have hwv : |wronskConst n (n + k)|
      = (Nat.factorial n : ℝ) * Nat.factorial (n + k)
          / ((Nat.factorial (2 * n + k) : ℝ)) ^ 2 := by
    have hfac : Nat.factorial (n + (n + k)) = Nat.factorial (2 * n + k) := by
      congr 1
      omega
    unfold wronskConst
    rw [show ((-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ)
          / ((Nat.factorial (n + (n + k)) : ℝ)) ^ 2)
        = (-1 : ℝ) ^ n * ((Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ)
          / ((Nat.factorial (2 * n + k) : ℝ)) ^ 2) by rw [hfac]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * (Nat.factorial (n + k) : ℝ)
          / ((Nat.factorial (2 * n + k) : ℝ)) ^ 2)]
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.coe_algebraMap, Complex.norm_real,
    Real.norm_eq_abs, hIt, div_le_div_iff₀ hQ2 ht0]
  calc |wronskConst n (n + k)| * |t| ^ (n + (n + k)) * |t|
      = ((Nat.factorial n : ℝ) * Nat.factorial (n + k) * (|t| ^ (n + (n + k)) * |t|))
          / ((Nat.factorial (2 * n + k) : ℝ)) ^ 2 := by rw [hwv]; ring
    _ ≤ (6 * (n : ℝ) * (Nat.factorial n : ℝ) ^ 2 * |t| ^ (2 * (n + k)))
          / ((Nat.factorial (2 * n + k) : ℝ)) ^ 2 :=
        (div_le_div_iff_of_pos_right (by positivity)).mpr (wronskNumer_le n k hk hn ht)
    _ = 6 * (n : ℝ) * (((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2
          * |t| ^ (2 * (n + k))) := by rw [div_pow]; ring
    _ ≤ 6 * (n : ℝ) * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- `|r'_{[n,n+k]}(it)| ≤ 12n/|t|` for `|t| > n`. -/
theorem norm_deriv_padeRatio_imagAxis_decay (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n)
    {t : ℝ} (ht : (n : ℝ) < |t|) :
    ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ≤ 12 * (n : ℝ) / |t| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have ht0 : (0 : ℝ) < |t| := lt_trans hn0 ht
  have hQ : aeval (I * (t : ℂ)) (padeQ n (n + k)) ≠ 0 := by
    rcases hk with rfl | rfl
    · exact padeQ_first_ne_zero n t
    · exact padeQ_second_ne_zero n t
  have hsplit : deriv (padeRatio n (n + k)) (I * (t : ℂ))
      = (algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
          / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2
        - padeRatio n (n + k) (I * (t : ℂ)) := by
    linear_combination deriv_padeRatio_add n (n + k) (I * (t : ℂ)) hQ
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  have h1 := norm_wronskTerm_imagAxis_le n k hk hn ht
  have h2 := norm_padeRatio_imagAxis_decay n k hk hn ht0
  have he : 6 * (n : ℝ) / |t| + 6 * (n : ℝ) / |t| = 12 * (n : ℝ) / |t| := by ring
  linarith

/-- `|r'_{[n,n+k]}(it)|^2 ≤ 576 (1 + (t/n)^2)⁻¹` for `k ∈ {1,2}` and `n ≥ 1`. -/
theorem normSq_deriv_padeRatio_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) (t : ℝ) :
    ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 ≤ 576 * cauchyMaj n t := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hden : (0 : ℝ) < (n : ℝ) ^ 2 + t ^ 2 := by positivity
  have hnn := norm_nonneg (deriv (padeRatio n (n + k)) (I * (t : ℂ)))
  rw [cauchyMaj_eq n hn t,
    show (576 : ℝ) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + t ^ 2))
      = (576 * (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 + t ^ 2) by ring,
    le_div_iff₀ hden]
  rcases le_or_gt (|t|) ((n : ℝ)) with ht | ht
  · have hb := abs_deriv_padeRatio_imag_axis_le n k hk t
    have ht2 : t ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hXnn : (0 : ℝ) ≤ ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 := sq_nonneg _
    have hX : ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 ≤ 9 / 4 := by
      nlinarith [hb, hnn]
    have h1 : ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 * ((n : ℝ) ^ 2 + t ^ 2)
        ≤ ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hXnn
    have h2 : ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 * (2 * (n : ℝ) ^ 2)
        ≤ 9 / 4 * (2 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hX (by positivity)
    nlinarith [h1, h2, sq_nonneg ((n : ℝ))]
  · have ht0 : (0 : ℝ) < |t| := lt_trans hn0 ht
    have hd := norm_deriv_padeRatio_imagAxis_decay n k hk hn ht
    have ht2 : (n : ℝ) ^ 2 < t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t, hn0, ht]
    have hsq : ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 ≤ 144 * (n : ℝ) ^ 2 / t ^ 2 := by
      have h0 : ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2
          ≤ (12 * (n : ℝ) / |t|) ^ 2 := by nlinarith [hd, hnn]
      have hid : (12 * (n : ℝ) / |t|) ^ 2 = 144 * (n : ℝ) ^ 2 / t ^ 2 := by
        rw [div_pow, sq_abs]
        ring
      rwa [hid] at h0
    have ht2pos : (0 : ℝ) < t ^ 2 := lt_trans (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) ht2
    rw [le_div_iff₀ ht2pos] at hsq
    have hXnn : (0 : ℝ) ≤ ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 := sq_nonneg _
    have hprod : (0 : ℝ) ≤ ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2
        * (t ^ 2 - (n : ℝ) ^ 2) := mul_nonneg hXnn (by linarith)
    nlinarith [hsq, hprod, sq_nonneg ((n : ℝ))]

/-- **The quadratic bound for the derivative on the imaginary axis**:
`∫_ℝ |r'_{[n,n+k]}(it)|^2 dt ≤ 576 π n`. -/
theorem integral_normSq_deriv_padeRatio_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2)
    (hn : 1 ≤ n) :
    ∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 ≤ 576 * Real.pi * n := by
  have hmaj : Integrable (fun t : ℝ => 576 * cauchyMaj n t) :=
    (integrable_cauchyMaj n hn).const_mul _
  have h := integral_mono_of_nonneg
    (f := fun t : ℝ => ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2)
    (Filter.Eventually.of_forall fun t => sq_nonneg _) hmaj
    (Filter.Eventually.of_forall fun t => normSq_deriv_padeRatio_imagAxis_le n k hk hn t)
  rw [integral_const_mul, integral_cauchyMaj n hn] at h
  linarith

/-! ## The Hille–Phillips norm -/

/-- The `L^1(0,∞)` norm of a density `g`.  When `g` is the inverse Laplace transform of a
function `f` holomorphic and bounded on the right half-plane, this is the Hille–Phillips
(Laplace–Stieltjes algebra) norm `‖f‖_{LM}` of its absolutely continuous part. -/
noncomputable def laplaceL1Norm (g : ℝ → ℂ) : ℝ := ∫ s in Ioi (0 : ℝ), ‖g s‖

/-- **The analytic input carried as a hypothesis.**  `LaplaceRepresentation f g` says that `g`
is a density of `f` on the half-line whose square and second moment are integrable, and that
the two Plancherel identities relating `g` to the imaginary-axis traces of `f` and `f'` hold.

The last two fields are the only ones used in the proofs below.  They are *not* proved in this
library: they require Plancherel's theorem on the line together with the dictionary between
the Laplace transform on `(0,∞)` and the Fourier transform on `ℝ`, and neither is available
here in a usable form.  The field `laplace` is recorded so that the statement is genuinely
about the inverse Laplace transform of `f`; it is not used. -/
structure LaplaceRepresentation (f : ℂ → ℂ) (g : ℝ → ℂ) : Prop where
  /-- `|g|^2` is integrable on `(0,∞)`. -/
  memL2 : IntegrableOn (fun s : ℝ => ‖g s‖ ^ 2) (Ioi 0)
  /-- `s^2 |g|^2` is integrable on `(0,∞)`. -/
  memL2_mul : IntegrableOn (fun s : ℝ => s ^ 2 * ‖g s‖ ^ 2) (Ioi 0)
  /-- `f` is the Laplace transform of `g` on the right half-plane. -/
  laplace : ∀ z : ℂ, 0 < z.re →
    f z = ∫ s in Ioi (0 : ℝ), Complex.exp (-(z * (s : ℂ))) * g s
  /-- Plancherel for `g`. -/
  plancherel : 2 * Real.pi * (∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2)
    = ∫ t : ℝ, ‖f (I * (t : ℂ))‖ ^ 2
  /-- Plancherel for `s g(s)`, whose Laplace transform is `-f'`. -/
  plancherel_deriv : 2 * Real.pi * (∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2)
    = ∫ t : ℝ, ‖deriv f (I * (t : ℂ))‖ ^ 2

/-- Rescaling the two Plancherel pairings turns the constant `sqrt π` of `carlson_half_line`
into `1/sqrt 2`. -/
theorem carlson_rescale {L R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (h : L ≤ Real.sqrt (Real.pi * Real.sqrt (R / (2 * Real.pi) * (D / (2 * Real.pi))))) :
    L ≤ 1 / Real.sqrt 2 * Real.sqrt (Real.sqrt R * Real.sqrt D) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine h.trans (le_of_eq ?_)
  have h1 : R / (2 * Real.pi) * (D / (2 * Real.pi)) = R * D / (2 * Real.pi) ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity) _, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.sqrt_mul hR D,
    show Real.pi * (Real.sqrt R * Real.sqrt D / (2 * Real.pi))
      = Real.sqrt R * Real.sqrt D / 2 by field_simp,
    Real.sqrt_div (by positivity) 2]
  ring

/-- **Carlson's inequality in the form used here.**  For a function `f` on the right
half-plane with inverse Laplace transform `g`,
`‖g‖_{L^1(0,∞)} ≤ 2^{-1/2} ‖f(i·)‖_{L^2(ℝ)}^{1/2} ‖f'(i·)‖_{L^2(ℝ)}^{1/2}`. -/
theorem carlson_imagAxis {f : ℂ → ℂ} {g : ℝ → ℂ} (h : LaplaceRepresentation f g) :
    laplaceL1Norm g
      ≤ 1 / Real.sqrt 2 * Real.sqrt (Real.sqrt (∫ t : ℝ, ‖f (I * (t : ℂ))‖ ^ 2)
          * Real.sqrt (∫ t : ℝ, ‖deriv f (I * (t : ℂ))‖ ^ 2)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hR : (0 : ℝ) ≤ ∫ t : ℝ, ‖f (I * (t : ℂ))‖ ^ 2 := integral_nonneg fun t => sq_nonneg _
  have hD : (0 : ℝ) ≤ ∫ t : ℝ, ‖deriv f (I * (t : ℂ))‖ ^ 2 := integral_nonneg fun t => sq_nonneg _
  have hA : (∫ s in Ioi (0 : ℝ), ‖g s‖ ^ 2)
      = (∫ t : ℝ, ‖f (I * (t : ℂ))‖ ^ 2) / (2 * Real.pi) := by
    rw [eq_div_iff (by positivity)]
    linarith [h.plancherel]
  have hB : (∫ s in Ioi (0 : ℝ), s ^ 2 * ‖g s‖ ^ 2)
      = (∫ t : ℝ, ‖deriv f (I * (t : ℂ))‖ ^ 2) / (2 * Real.pi) := by
    rw [eq_div_iff (by positivity)]
    linarith [h.plancherel_deriv]
  have hcar := carlson_half_line g h.memL2 h.memL2_mul
  rw [hA, hB] at hcar
  exact carlson_rescale hR hD hcar

/-- **The `O(n^{1/2})` upper bound on the Hille–Phillips norm, sharp constant form.**  For
`k ∈ {1,2}`, every `n ≥ 1` and every inverse Laplace transform `g` of `r_{[n,n+k]}` in the
sense of `LaplaceRepresentation`,
`‖g‖_{L^1(0,∞)} ≤ sqrt (72 π) sqrt n = 15.0398… sqrt n`. -/
theorem hillePhillips_upper_bound_sharp (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n)
    (g : ℝ → ℂ) (h : LaplaceRepresentation (padeRatio n (n + k)) g) :
    laplaceL1Norm g ≤ Real.sqrt (72 * Real.pi) * Real.sqrt n := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hR : (0 : ℝ) ≤ ∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  have hD : (0 : ℝ) ≤ ∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  have hRle := integral_normSq_padeRatio_imagAxis_le n k hk hn
  have hDle := integral_normSq_deriv_padeRatio_imagAxis_le n k hk hn
  have hprod : Real.sqrt (∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2)
      * Real.sqrt (∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2)
      ≤ 144 * Real.pi * (n : ℝ) := by
    have h2 : (Real.sqrt (∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2)
        * Real.sqrt (∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2)) ^ 2
        ≤ (144 * Real.pi * (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hD]
      nlinarith [mul_le_mul hRle hDle hD (by positivity : (0 : ℝ) ≤ 36 * Real.pi * (n : ℝ))]
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h3
  refine (carlson_imagAxis h).trans ?_
  have hmono : Real.sqrt (Real.sqrt (∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2)
      * Real.sqrt (∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2))
      ≤ Real.sqrt (144 * Real.pi * (n : ℝ)) := Real.sqrt_le_sqrt hprod
  have hfin : 1 / Real.sqrt 2 * Real.sqrt (144 * Real.pi * (n : ℝ))
      = Real.sqrt (72 * Real.pi) * Real.sqrt (n : ℝ) := by
    rw [show (144 : ℝ) * Real.pi * (n : ℝ) = 2 * (72 * Real.pi * (n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 72 * Real.pi)]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  calc 1 / Real.sqrt 2
        * Real.sqrt (Real.sqrt (∫ t : ℝ, ‖padeRatio n (n + k) (I * (t : ℂ))‖ ^ 2)
          * Real.sqrt (∫ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ^ 2))
      ≤ 1 / Real.sqrt 2 * Real.sqrt (144 * Real.pi * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hmono
        positivity
    _ = Real.sqrt (72 * Real.pi) * Real.sqrt (n : ℝ) := hfin

/-- **The conditional `O(n^{1/2})` upper bound on the Hille–Phillips norm.**  For `k ∈ {1,2}`,
every `n ≥ 1`, and any density `g` satisfying `LaplaceRepresentation (padeRatio n (n + k)) g`,
`laplaceL1Norm g ≤ 16 * Real.sqrt n`.

No matching lower bound is claimed, and `LaplaceRepresentation` is carried as an explicit
hypothesis; see the module docstring. -/
theorem hillePhillips_upper_bound (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n)
    (g : ℝ → ℂ) (h : LaplaceRepresentation (padeRatio n (n + k)) g) :
    laplaceL1Norm g ≤ 16 * Real.sqrt n := by
  refine (hillePhillips_upper_bound_sharp n k hk hn g h).trans ?_
  have hc : Real.sqrt (72 * Real.pi) ≤ 16 := by
    rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_lt_d2]
  exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

end SubdiagonalPadeBesov
