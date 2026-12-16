/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SubdiagonalPadeBesov.ZeroPoleEnclosure

set_option maxSynthPendingDepth 3
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Uniform Besov-norm boundedness of the subdiagonal Padé approximants

This module proves, with **no hypothesis of any kind**, that the analytic Besov algebra norm of
the first and second subdiagonal Padé approximants `r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}` of
`exp(-z)` is bounded uniformly in `n`:

```
∃ C, ∀ n ≥ 1, ∀ k ∈ {1,2},   ‖r_{[n,n+k]}‖_B ≤ C      (sup_besovNorm_subdiagonal_bounded)
```

with the explicit value `C = 269/2`.  The norm bounded is

```
‖f‖_B = sup_{Re z > 0} |f(z)| + ∫_0^∞ (sup_{y ∈ ℝ} |f'(x + iy)|) dx
      = besovSupNorm f + besovSeminorm f = besovNorm f,
```

the norm of Batty–Gomilko–Tomilov and of Gomilko–Tomilov, `arXiv:2403.14411` (2.1).  The two
summands are bounded separately: `besovSupNorm_padeRatio_le_one` gives `‖r‖_{H^∞(ℂ_+)} ≤ 1`
and `besovSeminorm_padeRatio_le` gives `‖r‖_{B₀} ≤ 267/2`; the seminorm carries the whole
content of the uniformity, and it is for the seminorm that the boundedness was asked.

## The four steps

1. **The reflected Blaschke bound** (`norm_blaschke_multiset_le`).  For a finite multiset `S`
   of points of the closed right half-plane of modulus at most `R` and for `Re z > 0`,
   ```
   ∏_{w ∈ S} |z - w| ≤ ∏_{w ∈ S} |z + conj w| · exp (-2 (Re z) (∑_{w ∈ S} Re w)/(‖z‖ + R)^2).
   ```
   The factor must be the *reflected* one: the identity used is
   `|z + conj w|^2 - |z - w|^2 = 4 (Re z)(Re w)`
   (`norm_sub_sq_eq_norm_add_conj_sq_sub`), which has no analogue for `(z - w)/(z + w)`; for
   `w = 1 + 10i` and `z = 1/10 - 10i` one has `|z - w| = 20.02… > 1.1 = |z + w|`, so the
   unreflected inequality fails by a factor of about `18.2`.  Applied to the zeros of
   `P_{n,n+k}`, whose real parts sum to `n(n+k+1) ≥ n^2` (`padeP_roots_sum`) and whose moduli
   are at most `4n + 2k + 1 ≤ 9n` (`padeP_root_norm_le`), this gives the exponential decay
   `exp (-c (Re z) n^2/(n + ‖z‖)^2)` with `c = 2/81`
   (`norm_aeval_padeP_le_mul_exp`, `halfPlane_core`).

2. **High-frequency decay on the imaginary axis** (`weighted_normSq_imagAxis_le`).  The exact
   coefficient ratio proved in `StripDerivativeBound` is `c_{n-s} ≤ 16 n^2 c_{n-s+1}`; the
   constant is `16` and not `12` (at `n = 1`, `k = 2`, `s = 1` the two sides of
   `ratio_numer_le` are both `48`).  Geometric summation therefore requires `|t| ≥ 5n`, where
   `16 n^2/t^2 ≤ 16/25`, and the geometric factor is `(1 - 16/25)⁻¹ = 25/9`, giving
   `|P_{n,n+k}(it)|^2 ≤ (25/9) (lead P)^2 t^{2n}` (`normSq_aeval_padeP_imagAxis_high`).  With
   `|r(it)| ≤ 1` on `|t| ≤ 5n` this yields
   `(1 + t^2/n^2) |P_{n,n+k}(it)|^2 ≤ 36 |Q_{n,n+k}(it)|^2`, i.e. the weight `(1 + |t|/n)` may
   be inserted at the cost of the constant `6`, valid for `k = 1` and `k = 2` alike.  Only the
   first-order weight is used: for
   `k = 1` no higher weight is available (`|r(it)| ≍ |t|^{-1}`), so taking the same weight for
   both `k` keeps one uniform argument.

3. **Transfer to the half-plane** (`norm_aeval_div_halfPlane_le`).  The composite of a rational
   function with the Cayley map is undefined at the point `1` of the circle, so the transfer is
   *not* a five-line application of the disc maximum principle.  As in `ZeroPoleEnclosure`, the
   homogenised Möbius pull-back `mobiusP` clears `(1-w)^D` from numerator and denominator; the
   pulled-back quotient `mobiusQuot` is then holomorphic on a neighbourhood of the closed disc —
   the denominator does not vanish there precisely because `Q_{n,n+k}` has no zero in the closed
   right half-plane (`padeQ_ne_zero_of_re_nonneg`) — and at `w = 1` it takes the finite value
   `A_D/B_D`, the value at infinity.  The statement proved is a general transfer for quotients
   of real polynomials, used twice: with `M = 1` for `‖r‖_{H^∞} ≤ 1`, and with `M = 6` for the
   auxiliary function `(1 + z/n) P_{n,n+k}(-z)/Q_{n,n+k}(z)`.  That auxiliary function is
   exactly `r_{[n,n+k]}(z) (1 + z/n) ∏_j (z + conj z_j)/(z - z_j)`: the root multiset cancels
   out of the *definition* and survives only in the Blaschke *estimate*.

4. **The weighted half-plane bound and the assembly.**  Combining 1–3 and optimising
   `σ ↦ σ exp(-(4x/81) σ) ≤ 81/(4 e x)` over `σ = n^2/(n + ‖z‖)^2` — the optimisation over the
   vertical variable — gives `|r_{[n,n+k]}(z)|^2 ≤ 540/Re z` uniformly in `n`
   (`normSq_padeRatio_halfPlane_le`; `1458/e ≤ 540`).  Cauchy's estimate on the circle of radius
   `(Re z)/2` turns this into `‖r'(z)‖ ≤ 66 (Re z)^{-3/2}` (`norm_deriv_padeRatio_tail`;
   `2 sqrt 1080 ≤ 66`).  Together with the unconditional half-plane bound `‖r'‖ ≤ 3/2` of
   `ZeroPoleEnclosure` the column supremum is dominated by the piecewise integrable majorant
   `besovMajorant` (equal to `3/2` on `(0, 1]` and `66 α^{-3/2}` on `(1, ∞)`), whose integral is
   `3/2 + 132 = 267/2` (switching at the crossing point `44^{2/3} ≈ 12.48` of the pointwise minimum
   `min (3/2) (66 α^{-3/2})` would reduce `269/2 = 134.5` to about `57.2`).  Measurability of the column supremum is proved, not assumed
   (`aestronglyMeasurable_besovColSup`: on each vertical line the supremum may be computed over
   rational ordinates), so the seminorm is an honest Lebesgue integral and the bound follows
   from `setIntegral_mono_on`.

The definitions `rightHalfPlane`, `besovSupNorm`, `besovColSup`, `besovSeminorm`, `besovNorm`
and the two measurability lemmas follow the companion development
`semigroup-pade-schauder-lean` (`AnalyticBesovCalculus.lean`), where they appear as `Cplus`,
`supNorm`, `colSup`, `b0Seminorm`, `bNorm`, `colSup_eq_iSup_ratOrdinate` and
`aestronglyMeasurable_colSup_Ioi`.
-/

namespace SubdiagonalPadeBesov

open Polynomial Complex Finset MeasureTheory Set

/-! ## The reflected half-plane Blaschke factor -/

/-- The identity `|z + conj w|^2 - |z - w|^2 = 4 (Re z)(Re w)`, the reason the *reflected*
Blaschke factor `(z - w)/(z + conj w)` is the right one.  The unreflected factor
`(z - w)/(z + w)` does **not** obey the corresponding inequality: for `w = 1 + 10i` and
`z = 1/10 - 10i` one has `|z - w| = 20.02… > 1.1 = |z + w|`. -/
theorem norm_sub_sq_eq_norm_add_conj_sq_sub (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z + (starRingEnd ℂ) w‖ ^ 2 - 4 * z.re * w.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

theorem norm_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < ‖z‖ :=
  lt_of_lt_of_le hz (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))

/-- **One reflected Blaschke factor.**  For `Re z > 0`, `Re w ≥ 0` and `‖w‖ ≤ R`,
`|z - w| ≤ |z + conj w| exp (-2 (Re z)(Re w)/(‖z‖ + R)^2)`. -/
theorem norm_sub_le_mul_exp {z w : ℂ} {R : ℝ} (hz : 0 < z.re) (hw : 0 ≤ w.re)
    (hR : ‖w‖ ≤ R) :
    ‖z - w‖ ≤ ‖z + (starRingEnd ℂ) w‖ * Real.exp (-(2 * z.re * w.re / (‖z‖ + R) ^ 2)) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg w) hR
  have hzn : 0 < ‖z‖ := norm_pos_of_re_pos hz
  have hD : 0 < (‖z‖ + R) ^ 2 := by positivity
  set u : ℝ := 2 * z.re * w.re / (‖z‖ + R) ^ 2 with hu
  have hu0 : 0 ≤ u := by
    refine div_nonneg ?_ hD.le
    have : 0 ≤ z.re := hz.le
    nlinarith
  set A : ℝ := ‖z + (starRingEnd ℂ) w‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hAle : A ≤ ‖z‖ + R := by
    refine le_trans (norm_add_le _ _) ?_
    have : ‖(starRingEnd ℂ) w‖ = ‖w‖ := by simp
    rw [this]
    linarith
  have hAsq : A ^ 2 ≤ (‖z‖ + R) ^ 2 := by nlinarith
  have hkey : 2 * u * A ^ 2 ≤ 4 * z.re * w.re := by
    have h1 : 2 * u * (‖z‖ + R) ^ 2 = 4 * z.re * w.re := by
      rw [hu]; field_simp; ring
    nlinarith [hu0, sq_nonneg A]
  have hsq : ‖z - w‖ ^ 2 ≤ (A * Real.exp (-u)) ^ 2 := by
    have h1 : ‖z - w‖ ^ 2 = A ^ 2 - 4 * z.re * w.re :=
      norm_sub_sq_eq_norm_add_conj_sq_sub z w
    have h2 : (-(2 * u)) + 1 ≤ Real.exp (-(2 * u)) := Real.add_one_le_exp _
    have h3 : (A * Real.exp (-u)) ^ 2 = A ^ 2 * Real.exp (-(2 * u)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    nlinarith [sq_nonneg A, hkey, h2, h3]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Norms of multiset products agree when the factors have equal norms pointwise. -/
theorem norm_multiset_prod_map_congr (S : Multiset ℂ) {f g : ℂ → ℂ}
    (h : ∀ s, ‖f s‖ = ‖g s‖) : ‖(S.map f).prod‖ = ‖(S.map g).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, h a, ih]

/-- **The reflected Blaschke-type bound for a finite multiset of points of the open right
half-plane with bounded modulus.**  No Padé input whatsoever. -/
theorem norm_blaschke_multiset_le (S : Multiset ℂ) (R : ℝ) {z : ℂ} (hz : 0 < z.re)
    (hpos : ∀ w ∈ S, 0 ≤ w.re) (hbd : ∀ w ∈ S, ‖w‖ ≤ R) :
    ‖(S.map (fun w => z - w)).prod‖
      ≤ ‖(S.map (fun w => z + (starRingEnd ℂ) w)).prod‖
          * Real.exp (-(2 * z.re * (S.map Complex.re).sum / (‖z‖ + R) ^ 2)) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ha1 : 0 ≤ a.re := hpos a (Multiset.mem_cons_self a S)
    have ha2 : ‖a‖ ≤ R := hbd a (Multiset.mem_cons_self a S)
    have hS1 : ∀ w ∈ S, 0 ≤ w.re := fun w hw => hpos w (Multiset.mem_cons_of_mem hw)
    have hS2 : ∀ w ∈ S, ‖w‖ ≤ R := fun w hw => hbd w (Multiset.mem_cons_of_mem hw)
    have hrec := ih hS1 hS2
    have hfac := norm_sub_le_mul_exp (z := z) (w := a) (R := R) hz ha1 ha2
    have hsplit : -(2 * z.re * ((Multiset.map Complex.re (a ::ₘ S)).sum) / (‖z‖ + R) ^ 2)
        = -(2 * z.re * a.re / (‖z‖ + R) ^ 2)
          + -(2 * z.re * (Multiset.map Complex.re S).sum / (‖z‖ + R) ^ 2) := by
      simp only [Multiset.map_cons, Multiset.sum_cons]
      field_simp
      ring
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      norm_mul, norm_mul, hsplit, Real.exp_add]
    have e1 : 0 ≤ ‖(Multiset.map (fun w => z - w) S).prod‖ := norm_nonneg _
    have e2 : 0 ≤ Real.exp (-(2 * z.re * a.re / (‖z‖ + R) ^ 2)) := (Real.exp_pos _).le
    have e3 : 0 ≤ ‖z + (starRingEnd ℂ) a‖ := norm_nonneg _
    have e4 : 0 ≤ Real.exp (-(2 * z.re * (Multiset.map Complex.re S).sum / (‖z‖ + R) ^ 2)) :=
      (Real.exp_pos _).le
    calc ‖z - a‖ * ‖(Multiset.map (fun w => z - w) S).prod‖
        ≤ (‖z + (starRingEnd ℂ) a‖ * Real.exp (-(2 * z.re * a.re / (‖z‖ + R) ^ 2)))
            * (‖(Multiset.map (fun w => z + (starRingEnd ℂ) w) S).prod‖
              * Real.exp (-(2 * z.re * (Multiset.map Complex.re S).sum / (‖z‖ + R) ^ 2))) := by
          exact mul_le_mul hfac hrec e1 (by positivity)
      _ = ‖z + (starRingEnd ℂ) a‖ * ‖(Multiset.map (fun w => z + (starRingEnd ℂ) w) S).prod‖
            * (Real.exp (-(2 * z.re * a.re / (‖z‖ + R) ^ 2))
              * Real.exp (-(2 * z.re * (Multiset.map Complex.re S).sum / (‖z‖ + R) ^ 2))) := by
          ring

/-! ## The Blaschke bound for the Padé numerator -/

/-- The multiset of complex zeros of `P_{n,n+k}`, with multiplicity. -/
noncomputable def padePRoots (n k : ℕ) : Multiset ℂ := (padePC n (n + k)).roots

theorem aeval_padeP_eq_prod_roots (n k : ℕ) (w : ℂ) :
    aeval w (padeP n (n + k))
      = (padePC n (n + k)).leadingCoeff * ((padePRoots n k).map (fun s => w - s)).prod := by
  have hsplits : (padePC n (n + k)).Splits := IsAlgClosed.splits _
  have heq : aeval w (padeP n (n + k)) = (padePC n (n + k)).eval w := by
    unfold padePC
    rw [aeval_def, eval₂_eq_eval_map]
  rw [heq, hsplits.eval_eq_prod_roots w]
  rfl

theorem aeval_eq_zero_of_mem_padePRoots (n k : ℕ) {s : ℂ} (hs : s ∈ padePRoots n k) :
    aeval s (padeP n (n + k)) = 0 := by
  have h : (padePC n (n + k)).eval s = 0 := (Polynomial.mem_roots'.mp hs).2
  have heq : aeval s (padeP n (n + k)) = (padePC n (n + k)).eval s := by
    unfold padePC
    rw [aeval_def, eval₂_eq_eval_map]
  rw [heq, h]

theorem multiset_sum_re (S : Multiset ℂ) : (S.map Complex.re).sum = S.sum.re := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

/-- The sum of the real parts of the zeros of `P_{n,n+k}` equals `n (n+k+1)`. -/
theorem padePRoots_sum_re (n k : ℕ) :
    ((padePRoots n k).map Complex.re).sum = (n : ℝ) * ((n : ℝ) + k + 1) := by
  rw [multiset_sum_re]
  have h : (padePRoots n k).sum = (((n : ℝ) * ((n : ℝ) + k + 1) : ℝ) : ℂ) := by
    rw [padePRoots, padeP_roots_sum n k]
    push_cast
    ring
  rw [h, Complex.ofReal_re]

theorem padePRoots_re_nonneg (n k : ℕ) (hn : 1 ≤ n) {s : ℂ} (hs : s ∈ padePRoots n k) :
    0 ≤ s.re := by
  have h := padeP_root_re_ge n k hn (aeval_eq_zero_of_mem_padePRoots n k hs)
  have : (0 : ℝ) ≤ (k : ℝ) := by positivity
  linarith

theorem padePRoots_norm_le (n k : ℕ) (hn : 1 ≤ n) {s : ℂ} (hs : s ∈ padePRoots n k) :
    ‖s‖ ≤ 4 * (n : ℝ) + 2 * k + 1 :=
  padeP_root_norm_le n k hn (aeval_eq_zero_of_mem_padePRoots n k hs)

/-- **The exponential decay of `|P_{n,n+k}(z)|` relative to `|P_{n,n+k}(-z)|` on the right
half-plane.**  This is the reflected Blaschke bound applied to the zeros of `P_{n,n+k}`,
whose real parts sum to `n(n+k+1)` and whose moduli are at most `4n + 2k + 1`. -/
theorem norm_aeval_padeP_le_mul_exp (n k : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    ‖aeval z (padeP n (n + k))‖
      ≤ ‖aeval (-z) (padeP n (n + k))‖
          * Real.exp (-(2 * z.re * ((n : ℝ) * ((n : ℝ) + k + 1))
              / (‖z‖ + (4 * (n : ℝ) + 2 * k + 1)) ^ 2)) := by
  set R : ℝ := 4 * (n : ℝ) + 2 * k + 1 with hR
  set L : ℂ := (padePC n (n + k)).leadingCoeff with hL
  have hbl := norm_blaschke_multiset_le (padePRoots n k) R hz
    (fun w hw => padePRoots_re_nonneg n k hn hw) (fun w hw => padePRoots_norm_le n k hn hw)
  rw [padePRoots_sum_re n k] at hbl
  have hconj : ‖(((padePRoots n k).map (fun w => z + (starRingEnd ℂ) w)).prod)‖
      = ‖(((padePRoots n k).map (fun w => (-(starRingEnd ℂ) z) - w)).prod)‖ := by
    refine norm_multiset_prod_map_congr _ (fun s => ?_)
    have : (-(starRingEnd ℂ) z) - s = -((starRingEnd ℂ) (z + (starRingEnd ℂ) s)) := by
      simp only [map_add, Complex.conj_conj]
      ring
    rw [this, norm_neg, RCLike.norm_conj]
  have h1 : ‖aeval z (padeP n (n + k))‖
      = ‖L‖ * ‖(((padePRoots n k).map (fun s => z - s)).prod)‖ := by
    rw [aeval_padeP_eq_prod_roots n k z, norm_mul]
  have h2 : ‖aeval (-(starRingEnd ℂ) z) (padeP n (n + k))‖
      = ‖L‖ * ‖(((padePRoots n k).map (fun s => (-(starRingEnd ℂ) z) - s)).prod)‖ := by
    rw [aeval_padeP_eq_prod_roots n k (-(starRingEnd ℂ) z), norm_mul]
  have h3 : ‖aeval (-(starRingEnd ℂ) z) (padeP n (n + k))‖
      = ‖aeval (-z) (padeP n (n + k))‖ := by
    have he : (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (-z) := by simp
    rw [he, Polynomial.aeval_conj, RCLike.norm_conj]
  rw [h1]
  calc ‖L‖ * ‖(((padePRoots n k).map (fun s => z - s)).prod)‖
      ≤ ‖L‖ * (‖(((padePRoots n k).map (fun w => z + (starRingEnd ℂ) w)).prod)‖
          * Real.exp (-(2 * z.re * ((n : ℝ) * ((n : ℝ) + k + 1)) / (‖z‖ + R) ^ 2))) :=
        mul_le_mul_of_nonneg_left hbl (norm_nonneg _)
    _ = (‖L‖ * ‖(((padePRoots n k).map (fun w => (-(starRingEnd ℂ) z) - w)).prod)‖)
          * Real.exp (-(2 * z.re * ((n : ℝ) * ((n : ℝ) + k + 1)) / (‖z‖ + R) ^ 2)) := by
        rw [hconj]; ring
    _ = ‖aeval (-z) (padeP n (n + k))‖
          * Real.exp (-(2 * z.re * ((n : ℝ) * ((n : ℝ) + k + 1)) / (‖z‖ + R) ^ 2)) := by
        rw [← h2, h3]

/-! ## High-frequency decay on the imaginary axis

The exact coefficient ratio of `StripDerivativeBound` is `c_{n-s} ≤ 16 n^2 c_{n-s+1}`; the
constant `16` is sharp (at `n = 1`, `k = 2`, `s = 1` the two
sides of `ratio_numer_le` are both `48`).  The geometric summation therefore starts at
`|t| ≥ 5n` (where `16 n^2/t^2 ≤ 16/25`), and the geometric factor is
`(1 - 16/25)⁻¹ = 25/9`. -/

theorem geom_sum_le_inv_one_sub (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, q ^ i ≤ (1 - q)⁻¹ := by
  have hne : q ≠ 1 := ne_of_lt hq1
  have hc : q - 1 < 0 := by linarith
  have hne' : (1 : ℝ) - q ≠ 0 := by linarith
  rw [geom_sum_eq hne, div_le_iff_of_neg hc]
  have h2 : (1 - q)⁻¹ * (q - 1) = -1 := by
    rw [inv_mul_eq_div, div_eq_iff hne']
    ring
  rw [h2]
  nlinarith [pow_nonneg hq0 N]

/-- **Geometric domination of the coefficients of `|P_{n,n+k}(it)|^2`.**  For `t^2 ≥ 25 n^2`
and `s ≤ n`, `c_{n-s} (t^2)^{n-s} ≤ (16/25)^s c_n (t^2)^n`. -/
theorem absSqCoeff_padeP_geom (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {T : ℝ}
    (hT : 25 * (n : ℝ) ^ 2 ≤ T) :
    ∀ s : ℕ, s ≤ n →
      absSqCoeff (padeP n (n + k)) (n - s) * T ^ (n - s)
        ≤ (16 / 25 : ℝ) ^ s * (absSqCoeff (padeP n (n + k)) n * T ^ n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hTpos : 0 < T := by nlinarith
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have hIH := ih (by omega)
    have hidx : n - s = (n - (s + 1)) + 1 := by omega
    have hratio : absSqCoeff (padeP n (n + k)) (n - (s + 1))
        ≤ 16 * (n : ℝ) ^ 2 * absSqCoeff (padeP n (n + k)) (n - (s + 1) + 1) :=
      absSqCoeff_padeP_ratio_le n k (s + 1) hk (by omega) hs
    have hcm1 : 0 ≤ absSqCoeff (padeP n (n + k)) (n - (s + 1) + 1) :=
      absSqCoeff_padeP_nonneg n (n + k) _ (by omega)
    have hTm : (0 : ℝ) < T ^ (n - (s + 1)) := pow_pos hTpos _
    have h16 : 16 * (n : ℝ) ^ 2 ≤ 16 / 25 * T := by linarith
    have hstep : absSqCoeff (padeP n (n + k)) (n - (s + 1)) * T ^ (n - (s + 1))
        ≤ 16 / 25 * (absSqCoeff (padeP n (n + k)) (n - s) * T ^ (n - s)) := by
      rw [hidx, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hratio hTm.le, mul_nonneg hcm1 hTm.le]
    calc absSqCoeff (padeP n (n + k)) (n - (s + 1)) * T ^ (n - (s + 1))
        ≤ 16 / 25 * (absSqCoeff (padeP n (n + k)) (n - s) * T ^ (n - s)) := hstep
      _ ≤ 16 / 25 * ((16 / 25 : ℝ) ^ s * (absSqCoeff (padeP n (n + k)) n * T ^ n)) := by
          exact mul_le_mul_of_nonneg_left hIH (by norm_num)
      _ = (16 / 25 : ℝ) ^ (s + 1) * (absSqCoeff (padeP n (n + k)) n * T ^ n) := by
          rw [pow_succ]; ring

/-- **High-frequency bound for `|P_{n,n+k}(it)|^2`**: for `|t| ≥ 5n`,
`|P_{n,n+k}(it)|^2 ≤ (25/9) ((n+k)!/(2n+k)!)^2 t^{2n}`. -/
theorem normSq_aeval_padeP_imagAxis_high (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {t : ℝ}
    (ht : 5 * (n : ℝ) ≤ |t|) :
    ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      ≤ 25 / 9 * ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2
          * (t ^ 2) ^ n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT : 25 * (n : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hfac : Nat.factorial (n + (n + k)) = Nat.factorial (2 * n + k) := by congr 1; omega
  have hcn : absSqCoeff (padeP n (n + k)) n
      = ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2 := by
    rw [absSqCoeff_padeP_top, hfac]
  have hexp : ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      = ∑ m ∈ Finset.range (n + 1), absSqCoeff (padeP n (n + k)) m * (t ^ 2) ^ m := by
    rw [normSq_aeval_I_mul_eq_sum (padeP n (n + k)) n (padeP_natDegree_le n (n + k)) t]
    exact Finset.sum_congr rfl (fun m _ => by rw [pow_mul])
  have hrefl : ∑ m ∈ Finset.range (n + 1), absSqCoeff (padeP n (n + k)) m * (t ^ 2) ^ m
      = ∑ s ∈ Finset.range (n + 1),
          absSqCoeff (padeP n (n + k)) (n - s) * (t ^ 2) ^ (n - s) := by
    rw [← Finset.sum_range_reflect
      (fun m => absSqCoeff (padeP n (n + k)) m * (t ^ 2) ^ m) (n + 1)]
    exact Finset.sum_congr rfl (fun s _ => by simp only [Nat.add_sub_cancel])
  have hbound : ∑ s ∈ Finset.range (n + 1),
        absSqCoeff (padeP n (n + k)) (n - s) * (t ^ 2) ^ (n - s)
      ≤ ∑ s ∈ Finset.range (n + 1),
        (16 / 25 : ℝ) ^ s * (absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n) := by
    refine Finset.sum_le_sum (fun s hs => ?_)
    exact absSqCoeff_padeP_geom n k hk hn hT s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hnn : 0 ≤ absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n :=
    mul_nonneg (absSqCoeff_padeP_nonneg n (n + k) n (by omega)) (pow_nonneg (sq_nonneg t) n)
  have hgeo : ∑ s ∈ Finset.range (n + 1),
        (16 / 25 : ℝ) ^ s * (absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n)
      ≤ 25 / 9 * (absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n) := by
    rw [← Finset.sum_mul]
    have h2 := geom_sum_le_inv_one_sub (16 / 25) (by norm_num) (by norm_num) (n + 1)
    have h3 : ((1 : ℝ) - 16 / 25)⁻¹ = 25 / 9 := by norm_num
    rw [h3] at h2
    nlinarith
  rw [hexp, hrefl, ← hcn]
  calc ∑ s ∈ Finset.range (n + 1),
        absSqCoeff (padeP n (n + k)) (n - s) * (t ^ 2) ^ (n - s)
      ≤ ∑ s ∈ Finset.range (n + 1),
        (16 / 25 : ℝ) ^ s * (absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n) := hbound
    _ ≤ 25 / 9 * (absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n) := hgeo
    _ = 25 / 9 * absSqCoeff (padeP n (n + k)) n * (t ^ 2) ^ n := by ring

/-- **The weighted imaginary-axis bound.**  For `k ∈ {1,2}` and `n ≥ 1`,
`(1 + t^2/n^2) |P_{n,n+k}(it)|^2 ≤ 36 |Q_{n,n+k}(it)|^2` for every real `t`. -/
theorem weighted_normSq_imagAxis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) (t : ℝ) :
    (1 + t ^ 2 / (n : ℝ) ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      ≤ 36 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hPQ : ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
      ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
    rcases hk with rfl | rfl
    · have h1 := imag_axis_first_subdiag n t
      have h2 : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * t ^ (2 * n + 2) := by
        apply mul_nonneg (by positivity)
        rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
      linarith
    · have h1 := imag_axis_second_subdiag n t
      have h2 : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * t ^ (2 * n + 4) := by
        apply mul_nonneg (by positivity)
        rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
      linarith
  have hQ0 : 0 ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2 := sq_nonneg _
  rcases le_or_gt (|t|) (5 * (n : ℝ)) with ht | ht
  · -- low frequency: the weight is at most `26` and `|r(it)| ≤ 1`
    have hT : t ^ 2 ≤ 25 * (n : ℝ) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hq : t ^ 2 / (n : ℝ) ^ 2 ≤ 25 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 25 - t ^ 2 / (n : ℝ) ^ 2) hP0]
  · -- high frequency: geometric summation
    have htle : 5 * (n : ℝ) ≤ |t| := le_of_lt ht
    have hT : 25 * (n : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hTpos : (0 : ℝ) < t ^ 2 := by nlinarith
    have hTn : (0 : ℝ) < (t ^ 2) ^ n := pow_pos hTpos n
    have hApos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hFpos : (0 : ℝ) < (Nat.factorial (2 * n + k) : ℝ) := by positivity
    have hhigh := normSq_aeval_padeP_imagAxis_high n k hk hn htle
    have hlow : ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ (n + k)
        ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
      have h1 := qCoeff_two_term_le n k hk t
      have h2 : 0 ≤ qCoeff n k n * t ^ (2 * n) := by
        refine mul_nonneg (qCoeff_nonneg n k hk n (by omega)) ?_
        rw [pow_mul]; positivity
      rw [qCoeff_at_top n k] at h1
      rw [show (t ^ 2) ^ (n + k) = t ^ (2 * (n + k)) by rw [pow_mul]]
      linarith
    have hwt : 1 + t ^ 2 / (n : ℝ) ^ 2 ≤ 26 / 25 * (t ^ 2 / (n : ℝ) ^ 2) := by
      have h : (25 : ℝ) ≤ t ^ 2 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hfactor : (1 + t ^ 2 / (n : ℝ) ^ 2) * (25 / 9)
        * ((Nat.factorial (n + k) : ℝ) / Nat.factorial n) ^ 2 ≤ 36 * (t ^ 2) ^ k := by
      rcases hk with rfl | rfl
      · have hr : ((Nat.factorial (n + 1) : ℝ) / Nat.factorial n) = (n : ℝ) + 1 := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        have hq1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have hstep : (1 + t ^ 2 / (n : ℝ) ^ 2) * (25 / 9) * ((n : ℝ) + 1) ^ 2
            ≤ (26 / 25 * (t ^ 2 / (n : ℝ) ^ 2)) * (25 / 9) * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwt (by norm_num))
            (by positivity)
        have hid2 : (26 / 25 * (t ^ 2 / (n : ℝ) ^ 2)) * (25 / 9) * ((n : ℝ) + 1) ^ 2
            = (26 / 9) * ((n : ℝ) + 1) ^ 2 * t ^ 2 / (n : ℝ) ^ 2 := by ring
        have hfin : (26 / 9) * ((n : ℝ) + 1) ^ 2 * t ^ 2 / (n : ℝ) ^ 2 ≤ 36 * t ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hq1 hTpos.le]
        rw [hr, pow_one]
        rw [hid2] at hstep
        linarith
      · have hr : ((Nat.factorial (n + 2) : ℝ) / Nat.factorial n) = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
          rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          field_simp
          ring
        have h6 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
        have hq1 : (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 ≤ 36 * (n : ℝ) ^ 4 := by
          nlinarith [h6, mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
            (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have hstep : (1 + t ^ 2 / (n : ℝ) ^ 2) * (25 / 9) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2
            ≤ (26 / 25 * (t ^ 2 / (n : ℝ) ^ 2)) * (25 / 9)
                * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwt (by norm_num))
            (by positivity)
        have hid2 : (26 / 25 * (t ^ 2 / (n : ℝ) ^ 2)) * (25 / 9)
              * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2
            = (26 / 9) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 * t ^ 2 / (n : ℝ) ^ 2 := by ring
        have hfin : (26 / 9) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 * t ^ 2 / (n : ℝ) ^ 2
            ≤ 36 * (t ^ 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hq1 hTpos.le,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hTpos.le)
              (sq_nonneg (n : ℝ))]
        rw [hr]
        rw [hid2] at hstep
        linarith
    have hid : (1 + t ^ 2 / (n : ℝ) ^ 2)
        * (25 / 9 * ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ n)
        = ((1 + t ^ 2 / (n : ℝ) ^ 2) * (25 / 9)
            * ((Nat.factorial (n + k) : ℝ) / Nat.factorial n) ^ 2)
          * (((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ n) := by
      field_simp
    calc (1 + t ^ 2 / (n : ℝ) ^ 2) * ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ ^ 2
        ≤ (1 + t ^ 2 / (n : ℝ) ^ 2)
            * (25 / 9 * ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2
              * (t ^ 2) ^ n) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = ((1 + t ^ 2 / (n : ℝ) ^ 2) * (25 / 9)
            * ((Nat.factorial (n + k) : ℝ) / Nat.factorial n) ^ 2)
          * (((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ n) := hid
      _ ≤ (36 * (t ^ 2) ^ k)
          * (((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ n) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = 36 * (((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 * (t ^ 2) ^ (n + k)) := by
            rw [pow_add]; ring
      _ ≤ 36 * ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by linarith

/-! ## Transfer from the imaginary axis to the half-plane (Cayley-disc maximum principle)

The composite `F ∘ cayley` is *not* defined at the point `1` of the circle: the Cayley map
sends `1` to the point at infinity.  Following `ZeroPoleEnclosure`, the remedy is the
homogenised Möbius pull-back `mobiusP`, which clears the factor `(1-w)^D` from numerator and
denominator; at `w = 1` the quotient then takes the finite value
`A_D/B_D`, the value of the rational function at infinity. -/

/-- A quotient of two real polynomials of degree at most `D`, pulled back to the closed unit
disc through the Cayley map with the factor `(1-w)^D` cleared from numerator and denominator. -/
noncomputable def mobiusQuot (D : ℕ) (A B : ℝ[X]) : ℂ → ℂ := fun w =>
  (mobiusP D A).eval w / (mobiusP D B).eval w

theorem mobiusQuot_den_ne_zero (D : ℕ) (A B : ℝ[X]) (hB : B.natDegree ≤ D)
    (hBtop : B.coeff D ≠ 0) (hBz : ∀ v : ℂ, 0 ≤ v.re → aeval v B ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (mobiusP D B).eval w ≠ 0 := by
  by_cases h1 : w = 1
  · subst h1
    rw [eval_mobiusP_one]
    exact mul_ne_zero (by exact_mod_cast hBtop) (pow_ne_zero _ (two_ne_zero (α := ℂ)))
  · rw [eval_mobiusP_eq _ _ (by omega) h1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1)))
      (hBz (cayley w) (cayley_re_nonneg w hw))

theorem mobiusQuot_eq (D : ℕ) (A B : ℝ[X]) (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D)
    {w : ℂ} (hw1 : w ≠ 1) :
    mobiusQuot D A B w = aeval (cayley w) A / aeval (cayley w) B := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  unfold mobiusQuot
  rw [eval_mobiusP_eq _ _ (by omega) hw1, eval_mobiusP_eq _ _ (by omega) hw1,
    mul_div_mul_left _ _ (pow_ne_zero _ h1)]

theorem mobiusQuot_differentiableAt (D : ℕ) (A B : ℝ[X]) (hB : B.natDegree ≤ D)
    (hBtop : B.coeff D ≠ 0) (hBz : ∀ v : ℂ, 0 ≤ v.re → aeval v B ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    DifferentiableAt ℂ (mobiusQuot D A B) w := by
  unfold mobiusQuot
  exact DifferentiableAt.div
    (Polynomial.differentiable_aeval _).differentiableAt
    (Polynomial.differentiable_aeval _).differentiableAt
    (mobiusQuot_den_ne_zero D A B hB hBtop hBz hw)

theorem mobiusQuot_diffContOnCl (D : ℕ) (A B : ℝ[X]) (hB : B.natDegree ≤ D)
    (hBtop : B.coeff D ≠ 0) (hBz : ∀ v : ℂ, 0 ≤ v.re → aeval v B ≠ 0) :
    DiffContOnCl ℂ (mobiusQuot D A B) (Metric.ball 0 1) := by
  have hcb : DifferentiableOn ℂ (mobiusQuot D A B) (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    exact (mobiusQuot_differentiableAt D A B hB hBtop hBz
      (by simpa using Metric.mem_closedBall.mp hw)).differentiableWithinAt
  refine DifferentiableOn.diffContOnCl ?_
  rwa [closure_ball (0 : ℂ) (one_ne_zero)]

/-- **The maximum-modulus transfer.**  If `A`, `B` are real polynomials of degree at most `D`,
if `B` has no zero in the closed right half-plane and leading coefficient `B_D ≠ 0`, if the
value at infinity `A_D/B_D` has modulus at most `M` and if `|A(it)/B(it)| ≤ M` for every real
`t`, then `|A(z)/B(z)| ≤ M` throughout the open right half-plane. -/
theorem norm_aeval_div_halfPlane_le (D : ℕ) (A B : ℝ[X]) (M : ℝ)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hBtop : B.coeff D ≠ 0)
    (hBz : ∀ v : ℂ, 0 ≤ v.re → aeval v B ≠ 0)
    (hinf : ‖((A.coeff D : ℝ) : ℂ) / ((B.coeff D : ℝ) : ℂ)‖ ≤ M)
    (hax : ∀ t : ℝ, ‖aeval (I * (t : ℂ)) A / aeval (I * (t : ℂ)) B‖ ≤ M)
    {z : ℂ} (hz : 0 < z.re) :
    ‖aeval z A / aeval z B‖ ≤ M := by
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖mobiusQuot D A B w‖ ≤ M := by
    intro w hwf
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hwf
    have hw1 : ‖w‖ = 1 := by simpa using Metric.mem_sphere.mp hwf
    by_cases hwe : w = 1
    · subst hwe
      unfold mobiusQuot
      rw [eval_mobiusP_one, eval_mobiusP_one,
        mul_div_mul_right _ _ (pow_ne_zero D (two_ne_zero (α := ℂ)))]
      exact hinf
    · rw [mobiusQuot_eq D A B hA hB hwe,
        eq_I_mul_im_of_re_eq_zero (cayley_re_eq_zero w hw1)]
      exact hax (cayley w).im
  have hne1 : cayleyInv z ≠ 1 := by
    intro h
    have hlt := cayleyInv_norm_lt_one hz
    rw [h] at hlt
    simp at hlt
  have hmem : cayleyInv z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using (cayleyInv_norm_lt_one hz).le
  have hval : mobiusQuot D A B (cayleyInv z) = aeval z A / aeval z B := by
    rw [mobiusQuot_eq D A B hA hB hne1, cayley_cayleyInv hz]
  rw [← hval]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (mobiusQuot_diffContOnCl D A B hB hBtop hBz) hfront hmem

theorem padeQ_coeff_top_ne_zero (n k : ℕ) : (padeQ n (n + k)).coeff (n + k) ≠ 0 := by
  rw [padeQ_coeff_top]
  have h1 : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have h2 : (0 : ℝ) < (Nat.factorial (n + (n + k)) : ℝ) := by positivity
  positivity

/-- **The sup-norm of the approximant on the half-plane is at most `1`.**  This is the
`H^∞(ℂ_+)` part of the Besov norm, kept separate from the seminorm. -/
theorem norm_padeRatio_halfPlane_le_one (n k : ℕ) (hk : k = 1 ∨ k = 2) {z : ℂ} (hz : 0 < z.re) :
    ‖padeRatio n (n + k) z‖ ≤ 1 := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  unfold padeRatio
  refine norm_aeval_div_halfPlane_le (n + k) (padeP n (n + k)) (padeQ n (n + k)) 1
    (le_trans (padeP_natDegree_le n (n + k)) (by omega)) (padeQ_natDegree_le n (n + k))
    (padeQ_coeff_top_ne_zero n k)
    (fun v hv => padeQ_ne_zero_of_re_nonneg n k hk2 (by omega) hv) ?_ ?_ hz
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (padeP_natDegree_le n (n + k)) (by omega))]
    simp
  · intro t
    rcases hk with rfl | rfl
    · exact first_subdiag_imag_axis_bound n t
    · exact second_subdiag_imag_axis_bound n t

/-! ## The auxiliary function `F_{n,k}(z) = (1 + z/n) P_{n,n+k}(-z)/Q_{n,n+k}(z)`

Multiplying `r_{[n,n+k]}` by the reflected Blaschke product of the zeros of `P_{n,n+k}` and by
`(1 + z/n)` produces, after the cancellation `∏ (z - z_j) = P_{n,n+k}(z)/\mathrm{lead}`, exactly
the quotient `(1 + z/n) P_{n,n+k}(-z)/Q_{n,n+k}(z)`: the root multiset disappears from the
definition of the auxiliary function and only enters the Blaschke estimate. -/

/-- The numerator `(1 + z/n) P_{n,n+k}(-z)` of the auxiliary function. -/
noncomputable def padeAuxNum (n k : ℕ) : ℝ[X] :=
  (C ((n : ℝ)⁻¹) * X + 1) * (padeP n (n + k)).comp (-X)

theorem padeAuxNum_natDegree_le (n k : ℕ) : (padeAuxNum n k).natDegree ≤ n + 1 := by
  unfold padeAuxNum
  refine natDegree_mul_le.trans ?_
  have h1 : (C ((n : ℝ)⁻¹) * X + 1).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · simp
  have h2 := natDegree_comp_neg_X_le (padeP_natDegree_le n (n + k))
  omega

theorem aeval_padeAuxNum (n k : ℕ) (z : ℂ) :
    aeval z (padeAuxNum n k)
      = ((((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1) * aeval (-z) (padeP n (n + k)) := by
  unfold padeAuxNum
  rw [map_mul, Polynomial.aeval_comp]
  congr 1
  · simp
  · congr 1
    simp

theorem coeff_mul_of_natDegree_le (f g : ℝ[X]) (a b c : ℕ) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) (hc : c = a + b) : (f * g).coeff c = f.coeff a * g.coeff b := by
  subst hc
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le hf hg

theorem padeAuxNum_coeff_first (n : ℕ) :
    (padeAuxNum n 1).coeff (n + 1)
      = (n : ℝ)⁻¹ * ((Nat.factorial (n + 1) : ℝ) / Nat.factorial (2 * n + 1)) := by
  have hfac : Nat.factorial (n + (n + 1)) = Nat.factorial (2 * n + 1) := by congr 1; omega
  have h1 : (C ((n : ℝ)⁻¹) * X + 1).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · simp
  have h2 := natDegree_comp_neg_X_le (padeP_natDegree_le n (n + 1))
  have hc1 : (C ((n : ℝ)⁻¹) * X + 1).coeff 1 = (n : ℝ)⁻¹ := by
    simp [Polynomial.coeff_one]
  have hc2 : ((padeP n (n + 1)).comp (-X)).coeff n
      = (Nat.factorial (n + 1) : ℝ) / Nat.factorial (2 * n + 1) := by
    rw [coeff_comp_neg_X, padeP_coeff_top, hfac]
    have hsgn : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination
      ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * n + 1) : ℝ)) * hsgn
  unfold padeAuxNum
  rw [coeff_mul_of_natDegree_le _ _ 1 n (n + 1) h1 h2 (by omega), hc1, hc2]

theorem padeAuxNum_coeff_second (n : ℕ) : (padeAuxNum n 2).coeff (n + 2) = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (padeAuxNum_natDegree_le n 2) (by omega))

theorem norm_div_le_of_sq_le {v w : ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ‖v‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2) :
    ‖v / w‖ ≤ M := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · have hw : w = 0 := by
      rw [eq_comm, norm_eq_zero] at h0
      exact h0
    simp [hw, hM]
  · rw [norm_div, div_le_iff₀ hpos]
    have h1 : ‖v‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by rw [mul_pow]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

theorem norm_one_add_div_sq (n : ℕ) (t : ℝ) :
    ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * (I * (t : ℂ)) + 1‖ ^ 2 = 1 + t ^ 2 / (n : ℝ) ^ 2 := by
  have hre : ((((n : ℝ)⁻¹ : ℝ) : ℂ) * (I * (t : ℂ)) + 1).re = 1 := by simp
  have him : ((((n : ℝ)⁻¹ : ℝ) : ℂ) * (I * (t : ℂ)) + 1).im = (n : ℝ)⁻¹ * t := by simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  by_cases hn : (n : ℝ) = 0
  · rw [hn]
    simp
  · field_simp

theorem norm_aeval_padeP_neg (n k : ℕ) (t : ℝ) :
    ‖aeval (-(I * (t : ℂ))) (padeP n (n + k))‖ = ‖aeval (I * (t : ℂ)) (padeP n (n + k))‖ := by
  have hc : (starRingEnd ℂ) (I * (t : ℂ)) = -(I * (t : ℂ)) := by
    simp [map_mul, conj_I, conj_ofReal]
  rw [← hc, Polynomial.aeval_conj, RCLike.norm_conj]

/-- **The auxiliary half-plane bound.**  For `k ∈ {1,2}` and `n ≥ 1`,
`|(1 + z/n) P_{n,n+k}(-z)/Q_{n,n+k}(z)| ≤ 6` for every `z` in the open right half-plane. -/
theorem norm_padeAux_halfPlane_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {z : ℂ}
    (hz : 0 < z.re) :
    ‖aeval z (padeAuxNum n k) / aeval z (padeQ n (n + k))‖ ≤ 6 := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  refine norm_aeval_div_halfPlane_le (n + k) (padeAuxNum n k) (padeQ n (n + k)) 6
    (le_trans (padeAuxNum_natDegree_le n k) (by omega)) (padeQ_natDegree_le n (n + k))
    (padeQ_coeff_top_ne_zero n k)
    (fun v hv => padeQ_ne_zero_of_re_nonneg n k hk2 (by omega) hv) ?_ ?_ hz
  · -- the value at infinity
    have hFpos : (0 : ℝ) < (Nat.factorial (n + (n + k)) : ℝ) := by positivity
    have hApos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    rw [padeQ_coeff_top]
    rcases hk with rfl | rfl
    · have hfac : Nat.factorial (n + (n + 1)) = Nat.factorial (2 * n + 1) := by congr 1; omega
      have hf : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * Nat.factorial n := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [padeAuxNum_coeff_first n, hfac, hf, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      have hFpos' : (0 : ℝ) < (Nat.factorial (2 * n + 1) : ℝ) := by positivity
      have hval : (n : ℝ)⁻¹ * (((n : ℝ) + 1) * Nat.factorial n / Nat.factorial (2 * n + 1))
          / ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) = ((n : ℝ) + 1) / (n : ℝ) := by
        field_simp
      rw [hval]
      constructor
      · rw [le_div_iff₀ hn0]; linarith
      · rw [div_le_iff₀ hn0]; linarith
    · rw [padeAuxNum_coeff_second n]
      simp
  · -- the imaginary axis
    intro t
    refine norm_div_le_of_sq_le (by norm_num) ?_
    rw [aeval_padeAuxNum, norm_mul, mul_pow, norm_one_add_div_sq, norm_aeval_padeP_neg,
      show (6 : ℝ) ^ 2 = 36 by norm_num]
    exact weighted_normSq_imagAxis_le n k hk hn t

/-! ## The weighted half-plane bound

Combining the auxiliary bound with the reflected Blaschke estimate and optimising over the
vertical variable through `σ = n^2/(n + ‖z‖)^2` gives a bound of the shape `C x^{-1/2}` for
`|r_{[n,n+k]}(x+iy)|`, uniformly in `n` and `y`. -/

theorem mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  rcases le_or_gt u 0 with h | h
  · nlinarith [Real.exp_pos (-u), Real.exp_pos (-1 : ℝ)]
  · have h1 : u ≤ Real.exp (u - 1) := by
      have := Real.add_one_le_exp (u - 1)
      linarith
    calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

theorem exp_neg_one_le_ten_div_27 : Real.exp (-1) ≤ 10 / 27 := by
  have h2 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ h2 (by norm_num : (0 : ℝ) < 27)]
  linarith

/-- The arithmetic core of the weighted half-plane bound: the optimisation
`σ e^{-aσ} ≤ (e a)^{-1}` with `a = 4x/81`, together with the two input inequalities. -/
theorem halfPlane_core {x σ u aq bq dq e : ℝ} (hx : 0 < x) (hσ : 0 < σ) (hdq : 0 < dq)
    (he : 0 < e) (haq : 0 ≤ aq) (hbq : 0 ≤ bq) (hsig : 1 ≤ 2 * σ * e ^ 2)
    (hEB : e * bq ≤ 6 * dq) (hBl : aq ≤ bq * Real.exp (-u))
    (hu : 4 * x / 81 * σ ≤ 2 * u) :
    (aq / dq) ^ 2 ≤ 540 / x := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos _
  have h1 : e * aq ≤ 6 * dq * Real.exp (-u) := by
    calc e * aq ≤ e * (bq * Real.exp (-u)) := mul_le_mul_of_nonneg_left hBl he.le
      _ = (e * bq) * Real.exp (-u) := by ring
      _ ≤ (6 * dq) * Real.exp (-u) := mul_le_mul_of_nonneg_right hEB hexp.le
      _ = 6 * dq * Real.exp (-u) := by ring
  have h2 : (e * aq) ^ 2 ≤ (6 * dq * Real.exp (-u)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) h1 2
  have hexp2 : Real.exp (-u) ^ 2 = Real.exp (-(2 * u)) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h3 : e ^ 2 * aq ^ 2 ≤ 36 * dq ^ 2 * Real.exp (-(2 * u)) := by
    have : (e * aq) ^ 2 = e ^ 2 * aq ^ 2 := by ring
    rw [this] at h2
    have h2' : (6 * dq * Real.exp (-u)) ^ 2 = 36 * dq ^ 2 * Real.exp (-(2 * u)) := by
      rw [← hexp2]; ring
    linarith [h2, h2'.symm.le, h2'.le]
  -- `aq^2 ≤ 2 σ e^2 aq^2 ≤ 72 σ dq^2 exp(-2u)`
  have haq2 : (0 : ℝ) ≤ aq ^ 2 := sq_nonneg _
  have h4 : aq ^ 2 ≤ 72 * σ * dq ^ 2 * Real.exp (-(2 * u)) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (by positivity : (0 : ℝ) < 2 * σ)),
      mul_le_mul_of_nonneg_right hsig haq2]
  -- the exponential comparison and the optimisation
  have h5 : Real.exp (-(2 * u)) ≤ Real.exp (-(4 * x / 81 * σ)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have h6 : (4 * x / 81 * σ) * Real.exp (-(4 * x / 81 * σ)) ≤ Real.exp (-1) :=
    mul_exp_neg_le _
  have h7 : σ * Real.exp (-(4 * x / 81 * σ)) ≤ 81 / (4 * x) * Real.exp (-1) := by
    have hc : (0 : ℝ) < 81 / (4 * x) := by positivity
    set E : ℝ := Real.exp (-(4 * x / 81 * σ)) with hEdef
    have hid : (81 / (4 * x)) * (4 * x / 81 * σ * E) = σ * E := by
      rw [show (81 / (4 * x)) * (4 * x / 81 * σ * E) = ((81 / (4 * x)) * (4 * x / 81)) * (σ * E)
        from by ring, show (81 : ℝ) / (4 * x) * (4 * x / 81) = 1 from by field_simp, one_mul]
    calc σ * E = (81 / (4 * x)) * (4 * x / 81 * σ * E) := hid.symm
      _ ≤ (81 / (4 * x)) * Real.exp (-1) := mul_le_mul_of_nonneg_left h6 hc.le
  have hdq2 : (0 : ℝ) < dq ^ 2 := by positivity
  have h8 : aq ^ 2 ≤ 72 * dq ^ 2 * (81 / (4 * x) * Real.exp (-1)) := by
    have hstep : 72 * σ * dq ^ 2 * Real.exp (-(2 * u))
        ≤ 72 * dq ^ 2 * (σ * Real.exp (-(4 * x / 81 * σ))) := by
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 72 * σ * dq ^ 2),
        Real.exp_pos (-(2 * u)), Real.exp_pos (-(4 * x / 81 * σ))]
    nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 72 * dq ^ 2)]
  have h9 : 72 * dq ^ 2 * (81 / (4 * x) * Real.exp (-1)) ≤ 540 / x * dq ^ 2 := by
    have hid : 72 * dq ^ 2 * (81 / (4 * x) * Real.exp (-1))
        = 1458 * Real.exp (-1) * dq ^ 2 / x := by
      field_simp
      ring
    rw [hid, div_le_iff₀ hx]
    have : 1458 * Real.exp (-1) ≤ 540 := by
      nlinarith [exp_neg_one_le_ten_div_27]
    have hfin : 540 / x * dq ^ 2 * x = 540 * dq ^ 2 := by field_simp
    rw [hfin]
    nlinarith [hdq2]
  have hfin : aq ^ 2 * x ≤ (540 / x * dq ^ 2) * x :=
    mul_le_mul_of_nonneg_right (h8.trans h9) hx.le
  have hfin2 : (540 / x * dq ^ 2) * x = 540 * dq ^ 2 := by field_simp
  rw [div_pow, div_le_div_iff₀ hdq2 hx]
  linarith

theorem differentiableAt_padeRatio (n k : ℕ) (hk2 : k ≤ 2) (hnk : 1 ≤ n + k) {z : ℂ}
    (hz : 0 ≤ z.re) : DifferentiableAt ℂ (padeRatio n (n + k)) z := by
  unfold padeRatio
  exact DifferentiableAt.div (Polynomial.differentiable_aeval _).differentiableAt
    (Polynomial.differentiable_aeval _).differentiableAt
    (padeQ_ne_zero_of_re_nonneg n k hk2 hnk hz)

/-- **The weighted half-plane bound**: `|r_{[n,n+k]}(z)|^2 ≤ 540 / Re z` for `k ∈ {1,2}`,
`n ≥ 1` and `Re z > 0`. -/
theorem normSq_padeRatio_halfPlane_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {z : ℂ}
    (hz : 0 < z.re) :
    ‖padeRatio n (n + k) z‖ ^ 2 ≤ 540 / z.re := by
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hrho0 : 0 < ‖z‖ := norm_pos_of_re_pos hz
  have hxrho : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have hQ : aeval z (padeQ n (n + k)) ≠ 0 :=
    padeQ_ne_zero_of_re_nonneg n k hk2 (by omega) hz.le
  have hDq0 : 0 < ‖aeval z (padeQ n (n + k))‖ := norm_pos_iff.mpr hQ
  have hEre : 0 < ((((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1).re := by
    have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [mul_pos hinv hz]
  have hE0 : 0 < ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1‖ := norm_pos_of_re_pos hEre
  have hnormz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hEsq : ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1‖ ^ 2
      = ((z.re + (n : ℝ)) ^ 2 + z.im ^ 2) / (n : ℝ) ^ 2 := by
    have hre : ((((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1).re = (n : ℝ)⁻¹ * z.re + 1 := by simp
    have him : ((((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1).im = (n : ℝ)⁻¹ * z.im := by simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    field_simp
  have hsigma : 1 ≤ 2 * ((n : ℝ) ^ 2 / ((n : ℝ) + ‖z‖) ^ 2)
      * ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1‖ ^ 2 := by
    rw [hEsq]
    have hid : 2 * ((n : ℝ) ^ 2 / ((n : ℝ) + ‖z‖) ^ 2)
          * (((z.re + (n : ℝ)) ^ 2 + z.im ^ 2) / (n : ℝ) ^ 2)
        = (2 * ((z.re + (n : ℝ)) ^ 2 + z.im ^ 2)) / (((n : ℝ) + ‖z‖) ^ 2) := by
      field_simp
    rw [hid, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖z‖ - (n : ℝ)), hnormz, mul_nonneg hn0.le hz.le]
  have hEB : ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1‖ * ‖aeval (-z) (padeP n (n + k))‖
      ≤ 6 * ‖aeval z (padeQ n (n + k))‖ := by
    have h := norm_padeAux_halfPlane_le n k hk hn hz
    rw [norm_div, div_le_iff₀ hDq0, aeval_padeAuxNum, norm_mul] at h
    exact h
  have hBl := norm_aeval_padeP_le_mul_exp n k hn hz
  have hR9 : ‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1) ≤ 9 * ((n : ℝ) + ‖z‖) := by nlinarith
  have hRsq : (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2 ≤ 81 * ((n : ℝ) + ‖z‖) ^ 2 := by
    have h81 : (9 * ((n : ℝ) + ‖z‖)) ^ 2 = 81 * ((n : ℝ) + ‖z‖) ^ 2 := by ring
    calc (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2 ≤ (9 * ((n : ℝ) + ‖z‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hR9 2
      _ = 81 * ((n : ℝ) + ‖z‖) ^ 2 := h81
  have hu : 4 * z.re / 81 * ((n : ℝ) ^ 2 / ((n : ℝ) + ‖z‖) ^ 2)
      ≤ 2 * (2 * z.re * ((n : ℝ) * ((n : ℝ) + (k : ℝ) + 1))
          / (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2) := by
    have hstep1 : 4 * z.re / 81 * ((n : ℝ) ^ 2 / ((n : ℝ) + ‖z‖) ^ 2)
        = (4 * z.re * (n : ℝ) ^ 2) / (81 * ((n : ℝ) + ‖z‖) ^ 2) := by
      field_simp
    have hstep2 : 2 * (2 * z.re * ((n : ℝ) * ((n : ℝ) + (k : ℝ) + 1))
          / (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2)
        = (4 * z.re * ((n : ℝ) * ((n : ℝ) + (k : ℝ) + 1)))
          / (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2 := by
      ring
    have hb : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + (k : ℝ) + 1) := by nlinarith
    rw [hstep1, hstep2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hRsq
        (by positivity : (0 : ℝ) ≤ 4 * z.re * (n : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hb
        (by positivity : (0 : ℝ) ≤ 81 * (4 * z.re) * ((n : ℝ) + ‖z‖) ^ 2)]
  have hcore := halfPlane_core (x := z.re) (σ := (n : ℝ) ^ 2 / ((n : ℝ) + ‖z‖) ^ 2)
    (u := 2 * z.re * ((n : ℝ) * ((n : ℝ) + (k : ℝ) + 1))
      / (‖z‖ + (4 * (n : ℝ) + 2 * (k : ℝ) + 1)) ^ 2)
    (aq := ‖aeval z (padeP n (n + k))‖) (bq := ‖aeval (-z) (padeP n (n + k))‖)
    (dq := ‖aeval z (padeQ n (n + k))‖) (e := ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * z + 1‖)
    hz (div_pos (pow_pos hn0 2) (pow_pos (by linarith) 2)) hDq0 hE0 (norm_nonneg _)
    (norm_nonneg _) hsigma hEB hBl hu
  unfold padeRatio
  rw [norm_div]
  exact hcore

/-! ## The tail bound for the derivative (Cauchy's estimate on `|w - z| = (Re z)/2`) -/

theorem sqrt_1080_le : Real.sqrt 1080 ≤ 33 := by
  have h := Real.sqrt_le_sqrt (by norm_num : (1080 : ℝ) ≤ 33 ^ 2)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33)] at h

theorem rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = (x * Real.sqrt x)⁻¹ := by
  rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- **The tail bound for the derivative.**  For `k ∈ {1,2}`, `n ≥ 1` and `Re z > 0`,
`‖r'_{[n,n+k]}(z)‖ ≤ 66 (Re z)^{-3/2}`.  Cauchy's estimate on the circle of radius `(Re z)/2`
turns the weighted bound `|r|^2 ≤ 540/Re z` into a bound for the derivative. -/
theorem norm_deriv_padeRatio_tail (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {z : ℂ}
    (hz : 0 < z.re) :
    ‖deriv (padeRatio n (n + k)) z‖ ≤ 66 * z.re ^ (-(3 / 2) : ℝ) := by
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  have hR : (0 : ℝ) < z.re / 2 := by linarith
  have hsq : 0 < Real.sqrt z.re := Real.sqrt_pos.mpr hz
  have hhalf : ∀ w : ℂ, ‖w - z‖ ≤ z.re / 2 → z.re / 2 ≤ w.re := by
    intro w hw
    have h1 : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm (w - z)
    have h2 : (w - z).re = w.re - z.re := by simp
    rw [h2] at h1
    have h3 : |w.re - z.re| ≤ z.re / 2 := le_trans h1 hw
    have h4 := abs_le.mp h3
    linarith [h4.1]
  have hdiff : DiffContOnCl ℂ (padeRatio n (n + k)) (Metric.ball z (z.re / 2)) := by
    have hcb : DifferentiableOn ℂ (padeRatio n (n + k)) (Metric.closedBall z (z.re / 2)) := by
      intro w hw
      have hw' : ‖w - z‖ ≤ z.re / 2 := by
        rw [← Complex.dist_eq]
        exact Metric.mem_closedBall.mp hw
      exact (differentiableAt_padeRatio n k hk2 (by omega)
        (le_trans hR.le (hhalf w hw'))).differentiableWithinAt
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball z (ne_of_gt hR)]
  have hsphere : ∀ w ∈ Metric.sphere z (z.re / 2),
      ‖padeRatio n (n + k) w‖ ≤ Real.sqrt 1080 / Real.sqrt z.re := by
    intro w hw
    have hw' : ‖w - z‖ = z.re / 2 := by
      rw [← Complex.dist_eq]
      exact Metric.mem_sphere.mp hw
    have hwre : z.re / 2 ≤ w.re := hhalf w (le_of_eq hw')
    have hwpos : 0 < w.re := lt_of_lt_of_le hR hwre
    have hb := normSq_padeRatio_halfPlane_le n k hk hn hwpos
    have hb2 : ‖padeRatio n (n + k) w‖ ^ 2 ≤ 1080 / z.re := by
      refine le_trans hb ?_
      rw [div_le_div_iff₀ hwpos hz]
      linarith
    have hrhs : (Real.sqrt 1080 / Real.sqrt z.re) ^ 2 = 1080 / z.re := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1080), Real.sq_sqrt hz.le]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [hrhs]
    exact hb2
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdiff hsphere
  refine le_trans hcauchy ?_
  have hid : Real.sqrt 1080 / Real.sqrt z.re / (z.re / 2)
      = (2 * Real.sqrt 1080) * (z.re * Real.sqrt z.re)⁻¹ := by
    field_simp
  rw [hid, rpow_neg_three_halves hz]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [sqrt_1080_le]

/-! ## The analytic Besov algebra norm

The norm bounded below is the one of Batty–Gomilko–Tomilov and of Gomilko–Tomilov
`arXiv:2403.14411` (2.1): the supremum of `|f|` over the open right half-plane plus the
integral over the half-line of the supremum of `|f'|` along each vertical line,

```
‖f‖_B = sup_{Re z > 0} |f(z)| + ∫_0^∞ (sup_{y ∈ ℝ} |f'(x + iy)|) dx.
```

The two summands are kept separate: `besovSupNorm` is bounded by `1` on its own, and the
seminorm `besovSeminorm` carries the whole content of the uniformity. -/

/-- The open right half-plane. -/
def rightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

instance nonempty_rightHalfPlane : Nonempty rightHalfPlane := ⟨⟨(1 : ℂ), by simp [rightHalfPlane]⟩⟩

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem mem_rightHalfPlane {α β : ℝ} (hα : 0 < α) :
    ((α : ℂ) + (β : ℂ) * Complex.I) ∈ rightHalfPlane := by
  simp only [rightHalfPlane, Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simpa using hα

theorem re_add_mul_I (α β : ℝ) : ((α : ℂ) + (β : ℂ) * Complex.I).re = α := by
  simp

/-- `‖f‖_{H^∞(ℂ_+)}`, the supremum of `|f|` over the open right half-plane. -/
noncomputable def besovSupNorm (f : ℂ → ℂ) : ℝ := ⨆ z : rightHalfPlane, ‖f z‖

/-- `colSup f α = sup_{β ∈ ℝ} |f'(α + iβ)|`, the column supremum of `f'` on `Re z = α`. -/
noncomputable def besovColSup (f : ℂ → ℂ) (α : ℝ) : ℝ :=
  ⨆ β : ℝ, ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖

/-- The Besov seminorm `‖f‖_{B₀} = ∫_{α > 0} colSup f α dα`. -/
noncomputable def besovSeminorm (f : ℂ → ℂ) : ℝ := ∫ α in Set.Ioi (0 : ℝ), besovColSup f α

/-- The Besov algebra norm `‖f‖_B = ‖f‖_{H^∞(ℂ_+)} + ‖f‖_{B₀}`. -/
noncomputable def besovNorm (f : ℂ → ℂ) : ℝ := besovSupNorm f + besovSeminorm f

theorem besovColSup_nonneg (f : ℂ → ℂ) (α : ℝ) : 0 ≤ besovColSup f α :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem besovSupNorm_nonneg (f : ℂ → ℂ) : 0 ≤ besovSupNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem besovSeminorm_nonneg (f : ℂ → ℂ) : 0 ≤ besovSeminorm f :=
  setIntegral_nonneg measurableSet_Ioi fun α _ => besovColSup_nonneg f α

/-- On the line `Re z = α > 0` the column supremum may be computed over rational ordinates,
the derivative being continuous there. -/
theorem besovColSup_eq_iSup_rat {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f rightHalfPlane)
    (hb : ∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖))
    {α : ℝ} (hα : 0 < α) :
    besovColSup f α = ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖ := by
  have hbdd := hb α hα
  have hbddQ : BddAbove (Set.range fun q : ℚ =>
      ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖) := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨(q : ℝ), rfl⟩⟩
  apply le_antisymm
  · refine ciSup_le fun β => ?_
    have hcont : Continuous fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ := by
      have hc : ContinuousOn (deriv f) rightHalfPlane :=
        ((hd.analyticOnNhd isOpen_rightHalfPlane).deriv).continuousOn
      exact (hc.comp_continuous (by fun_prop) fun β => mem_rightHalfPlane hα).norm
    have hclosed : IsClosed {β : ℝ | ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤
        ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖} :=
      isClosed_le hcont continuous_const
    have hsub : Set.range (Rat.cast : ℚ → ℝ) ⊆
        {β : ℝ | ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖ ≤
          ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖} := by
      rintro _ ⟨q, rfl⟩
      exact le_ciSup hbddQ q
    have hβ : β ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_eq]
      exact Set.mem_univ β
    exact hclosed.closure_subset_iff.2 hsub hβ
  · exact ciSup_le fun q => le_ciSup hbdd (q : ℝ)

/-- The column supremum of a function holomorphic on the half-plane with bounded columns is
a.e. strongly measurable on `(0, ∞)`; this is what makes the Besov seminorm an honest
integral. -/
theorem aestronglyMeasurable_besovColSup {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f rightHalfPlane)
    (hb : ∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun β : ℝ => ‖deriv f ((α : ℂ) + (β : ℂ) * Complex.I)‖)) :
    AEStronglyMeasurable (besovColSup f) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm : Measurable fun α : ℝ =>
      ⨆ q : ℚ, ‖deriv f ((α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)‖ :=
    Measurable.iSup fun q =>
      ((measurable_deriv f).comp (by fun_prop : Measurable fun α : ℝ =>
        (α : ℂ) + ((q : ℝ) : ℂ) * Complex.I)).norm
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  exact (besovColSup_eq_iSup_rat hd hb hα).symm

/-! ## The majorant and the integral assembly -/

/-- The integrable majorant of the column supremum: the constant `3/2` on `(0,1]` and the
Cauchy tail `66 α^{-3/2}` on `(1,∞)`. -/
noncomputable def besovMajorant (α : ℝ) : ℝ :=
  if α ≤ 1 then 3 / 2 else 66 * α ^ (-(3 / 2) : ℝ)

theorem besovMajorant_nonneg (α : ℝ) (hα : 0 < α) : 0 ≤ besovMajorant α := by
  unfold besovMajorant
  split_ifs with h
  · norm_num
  · positivity

theorem integrableOn_besovMajorant : IntegrableOn besovMajorant (Set.Ioi (0 : ℝ)) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun (f := fun _ : ℝ => (3 / 2 : ℝ)) ?_ ?_ measurableSet_Ioc
    · exact integrableOn_const (by simp)
    · intro α hα
      simp only [besovMajorant, if_pos hα.2]
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (f := fun t : ℝ => 66 * t ^ (-(3 / 2) : ℝ)) ?_ ?_
      measurableSet_Ioi
    · exact h1.const_mul 66
    · intro α hα
      simp only [besovMajorant, if_neg (not_le.mpr (Set.mem_Ioi.mp hα))]

theorem integral_besovMajorant : ∫ α in Set.Ioi (0 : ℝ), besovMajorant α = 267 / 2 := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  have h1 : IntegrableOn besovMajorant (Set.Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ => (3 / 2 : ℝ)) (integrableOn_const (by simp))
      ?_ measurableSet_Ioc
    intro α hα
    simp only [besovMajorant, if_pos hα.2]
  have h2 : IntegrableOn besovMajorant (Set.Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (f := fun t : ℝ => 66 * t ^ (-(3 / 2) : ℝ))
      (hr.const_mul 66) ?_ measurableSet_Ioi
    intro α hα
    simp only [besovMajorant, if_neg (not_le.mpr (Set.mem_Ioi.mp hα))]
  rw [hsplit, setIntegral_union hd measurableSet_Ioi h1 h2]
  have e1 : ∫ α in Set.Ioc (0 : ℝ) 1, besovMajorant α = 3 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ : ℝ => (3 / 2 : ℝ)) (fun α hα => by simp only [besovMajorant, if_pos hα.2]),
      setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have e2 : ∫ α in Set.Ioi (1 : ℝ), besovMajorant α = 132 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => 66 * t ^ (-(3 / 2) : ℝ))
      (fun α hα => by simp only [besovMajorant, if_neg (not_le.mpr (Set.mem_Ioi.mp hα))]),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  rw [e1, e2]
  norm_num

/-! ## The uniform bounds -/

theorem differentiableOn_padeRatio (n k : ℕ) (hk2 : k ≤ 2) (hnk : 1 ≤ n + k) :
    DifferentiableOn ℂ (padeRatio n (n + k)) rightHalfPlane := fun z hz =>
  (differentiableAt_padeRatio n k hk2 hnk (le_of_lt hz)).differentiableWithinAt

theorem bddAbove_col_padeRatio (n k : ℕ) (hk : k = 1 ∨ k = 2) (α : ℝ) (hα : 0 < α) :
    BddAbove (Set.range fun β : ℝ =>
      ‖deriv (padeRatio n (n + k)) ((α : ℂ) + (β : ℂ) * Complex.I)‖) := by
  refine ⟨3 / 2, ?_⟩
  rintro _ ⟨β, rfl⟩
  exact abs_deriv_padeRatio_halfplane_le_uncond n k hk
    (by rw [re_add_mul_I]; exact hα)

theorem besovColSup_padeRatio_le_majorant (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) : besovColSup (padeRatio n (n + k)) α ≤ besovMajorant α := by
  unfold besovMajorant
  split_ifs with h
  · exact ciSup_le fun β => abs_deriv_padeRatio_halfplane_le_uncond n k hk
      (by rw [re_add_mul_I]; exact hα)
  · refine ciSup_le fun β => ?_
    have := norm_deriv_padeRatio_tail n k hk hn
      (z := (α : ℂ) + (β : ℂ) * Complex.I) (by rw [re_add_mul_I]; exact hα)
    rwa [re_add_mul_I] at this

theorem integrableOn_besovColSup_padeRatio (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) :
    IntegrableOn (besovColSup (padeRatio n (n + k))) (Set.Ioi (0 : ℝ)) := by
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  refine MeasureTheory.Integrable.mono' integrableOn_besovMajorant
    (aestronglyMeasurable_besovColSup (differentiableOn_padeRatio n k hk2 (by omega))
      (fun α hα => bddAbove_col_padeRatio n k hk α hα)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  rw [Real.norm_of_nonneg (besovColSup_nonneg _ _)]
  exact besovColSup_padeRatio_le_majorant n k hk hn (Set.mem_Ioi.mp hα)

/-- **The Besov seminorm of the approximant is at most `267/2`,** uniformly in `n ≥ 1` and for
`k = 1, 2`. -/
theorem besovSeminorm_padeRatio_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) :
    besovSeminorm (padeRatio n (n + k)) ≤ 267 / 2 := by
  unfold besovSeminorm
  calc ∫ α in Set.Ioi (0 : ℝ), besovColSup (padeRatio n (n + k)) α
      ≤ ∫ α in Set.Ioi (0 : ℝ), besovMajorant α :=
        setIntegral_mono_on (integrableOn_besovColSup_padeRatio n k hk hn)
          integrableOn_besovMajorant measurableSet_Ioi
          (fun α hα => besovColSup_padeRatio_le_majorant n k hk hn (Set.mem_Ioi.mp hα))
    _ = 267 / 2 := integral_besovMajorant

/-- **The sup-norm part of the Besov norm is at most `1`.** -/
theorem besovSupNorm_padeRatio_le_one (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    besovSupNorm (padeRatio n (n + k)) ≤ 1 :=
  ciSup_le fun z => norm_padeRatio_halfPlane_le_one n k hk z.2

/-- **The uniform Besov-norm bound.** -/
theorem besovNorm_padeRatio_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (hn : 1 ≤ n) :
    besovNorm (padeRatio n (n + k)) ≤ 269 / 2 := by
  unfold besovNorm
  have h1 := besovSupNorm_padeRatio_le_one n k hk
  have h2 := besovSeminorm_padeRatio_le n k hk hn
  linarith

/-- **The flagship theorem.**  There is a constant, independent of `n`, bounding the Besov
algebra norm of every first and second subdiagonal Padé approximant of `exp(-z)`:
`sup_{n ≥ 1} ‖r_{[n,n+k]}‖_B < ∞` for `k = 1, 2`.  No hypothesis of any kind. -/
theorem sup_besovNorm_subdiagonal_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → (k = 1 ∨ k = 2) →
      besovNorm (padeRatio n (n + k)) ≤ C :=
  ⟨269 / 2, by norm_num, fun n k hn hk => besovNorm_padeRatio_le n k hk hn⟩

end SubdiagonalPadeBesov
