/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SubdiagonalPadeBesov.StripDerivativeBound

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Unconditional root and pole enclosure for the subdiagonal Padé approximants

Fix `N ≥ 1` and put, for `0 ≤ j ≤ N`,

```
M_j(X) := (N! / (N-j)!) · Q_{N-j, j}(X) = ∑_{m ≤ j} ((N-m)!/(N-j)!) C(j,m) X^m,
```

a monic polynomial of degree `j` with `M_0 = 1`.  These polynomials satisfy the three-term
recurrence

```
X M_j = M_{j+1} - (N - 2j) M_j - j (N + 1 - j) M_{j-1}        (M_{-1} := 0),
```

which, after diagonal balancing, corresponds to a real skew-symmetric tridiagonal matrix shifted
by the real diagonal `-(N - 2j)`.  Writing, for a root `ζ` of `M_q`,

```
v_j := M_j(ζ) / sqrt (j! · N!/(N-j)!)   (0 ≤ j < q),     γ_r := sqrt (r (N + 1 - r)) (r < q),
```

one has `v_0 = 1` and `ζ v_j = γ_{j+1} v_{j+1} - (N - 2j) v_j - γ_j v_{j-1}` for every
`j < q`.  Multiplying by `conj v_j`, summing over `j < q` and discarding the purely imaginary
skew-Hermitian off-diagonal part gives the exact identity

```
(Re ζ) ∑_{j<q} |v_j|^2 = -∑_{j<q} (N - 2j) |v_j|^2,
```

from which this module deduces, with **no external hypothesis whatsoever**:

* `skewRoot_re_le_div`, `skewRoot_re_neg` : `Re ζ ≤ -N / ∑ |v_j|^2 < 0` as soon as
  `N - 2(q-1) ≥ 0`;
* `skewRoot_re_le` : `Re ζ ≤ -c` whenever `c ≤ N - 2(q-1)`;
* `skewRoot_norm_le` : `|ζ| ≤ 2N + 1`, from the index maximising `|v_j|` and `γ_r ≤ (N+1)/2`.

Specialising `(N - q, q) = (n, n+k)` and `(N - q, q) = (n+k, n)` and using
`P_{n,n+k}(z) = Q_{n+k,n}(-z)` yields:

* `padeQ_root_re_neg`, `padeQ_ne_zero_of_re_nonneg` : for `k ≤ 2` the denominator `Q_{n,n+k}`
  has no zero in the closed right half-plane (so `r_{[n,n+k]}` has no pole there);
* `padeP_root_re_ge` : every zero of `P_{n,n+k}` has real part at least `k + 2`, for every `k`;
* `padeQ_root_norm_le`, `padeP_root_norm_le` : every zero of `P_{n,n+k}` and of `Q_{n,n+k}` has
  modulus at most `4n + 2k + 1`.

The constraint `k ≤ 2` in the pole statement is exactly the condition `N - 2(q-1) ≥ 0` for
`N = 2n + k`, `q = n + k`; it is not claimed beyond that.

The second half of the module uses the pole location to discharge the hypothesis
`ImagAxisToHalfPlane` carried by the previous module.  The Cayley map `w ↦ (1+w)/(1-w)` carries
the closed unit disc, with `1` removed, onto the closed right half-plane.  Clearing the factor
`(1-w)^{2(n+k)}` from numerator and denominator turns `r'_{[n,n+k]} ∘ cayley` into a quotient of
two polynomials in `w` (`mobiusP`) whose denominator has no zero on the closed unit disc —
precisely because `Q_{n,n+k}` has no zero in the closed right half-plane.  The resulting
function is holomorphic on a neighbourhood of the closed disc, equals `r'_{[n,n+k]}(it)` on the
unit circle away from `w = 1`, and vanishes at `w = 1` because the numerator `P'Q - PQ'` has
degree strictly below `2(n+k)`.  Mathlib's maximum-modulus statement on a ball then gives

* `imagAxisToHalfPlane_of_nonneg`, `imagAxisToHalfPlane_three_halves` :
  `ImagAxisToHalfPlane n k M` for `k ∈ {1,2}` and every `M ≥ 0`;
* `abs_deriv_padeRatio_halfplane_le_uncond` :
  `‖r'_{[n,n+k]}(z)‖ ≤ 3/2` for every `z` in the open right half-plane, unconditionally.

No Phragmén–Lindelöf theorem and no behaviour at infinity are needed: the point at infinity of
the half-plane is the ordinary point `w = 1` of the disc, where the pulled-back function is
visibly `0`.
-/

namespace SubdiagonalPadeBesov

open Polynomial Complex Finset

/-! ## The monic rescaled denominators `M_j` -/


/-- The monic rescaled Padé denominators `M_j = (N!/(N-j)!) · Q_{N-j,j}`, of degree `j` for
`j ≤ N`, with `M_0 = 1`. -/
noncomputable def skewM (N j : ℕ) : ℝ[X] :=
  C ((Nat.factorial N : ℝ) / Nat.factorial (N - j)) * padeQ (N - j) j

theorem skewM_eq_tilde (N j : ℕ) (hj : j ≤ N) :
    skewM N j = C ((Nat.factorial (N - j) : ℝ)⁻¹) * padeTildeQ (N - j) j := by
  have hsum : (N - j) + j = N := by omega
  unfold skewM padeQ
  rw [hsum, ← mul_assoc, ← C_mul]
  congr 2
  have h1 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (N - j) : ℝ) ≠ 0 := by positivity
  field_simp

theorem skewM_coeff (N j m : ℕ) (hj : j ≤ N) :
    (skewM N j).coeff m
      = if m ≤ j then ((Nat.factorial (N - m) : ℝ) / Nat.factorial (N - j)) * (j.choose m)
        else 0 := by
  have hsum : j + (N - j) = N := by omega
  rw [skewM_eq_tilde N j hj]
  unfold padeTildeQ
  rw [coeff_C_mul, coeff_comp_neg_X, padeTildeP_coeff]
  by_cases hm : m ≤ j
  · rw [if_pos hm, if_pos hm]
    unfold padeCoeff
    rw [hsum]
    have hs : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    linear_combination
      ((Nat.factorial (N - j) : ℝ)⁻¹ * (j.choose m : ℝ) * (Nat.factorial (N - m) : ℝ)) * hs
  · rw [if_neg hm, if_neg hm]; ring

/-- **The explicit coefficient form of `M_j`**:
`M_j = ∑_{m ≤ j} ((N-m)!/(N-j)!) C(j,m) X^m`. -/
theorem skewM_eq_sum (N j : ℕ) (hj : j ≤ N) :
    skewM N j = ∑ m ∈ Finset.range (j + 1),
      C (((Nat.factorial (N - m) : ℝ) / Nat.factorial (N - j)) * (j.choose m)) * X ^ m := by
  ext i
  rw [skewM_coeff N j i hj, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (j + 1)) i
    (fun m => ((Nat.factorial (N - m) : ℝ) / Nat.factorial (N - j)) * (j.choose m))]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem skewM_natDegree_le (N j : ℕ) : (skewM N j).natDegree ≤ j := by
  unfold skewM
  exact (natDegree_C_mul_le _ _).trans (padeQ_natDegree_le _ _)

theorem skewM_coeff_self (N j : ℕ) (hj : j ≤ N) : (skewM N j).coeff j = 1 := by
  rw [skewM_coeff N j j hj, if_pos le_rfl, Nat.choose_self]
  have h2 : (Nat.factorial (N - j) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_one, mul_one, div_self h2]

theorem skewM_monic (N j : ℕ) (hj : j ≤ N) : (skewM N j).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one j (skewM_natDegree_le N j)
    (skewM_coeff_self N j hj)

theorem skewM_zero (N : ℕ) : skewM N 0 = 1 := by
  have h := skewM_natDegree_le N 0
  have h0 : skewM N 0 = C ((skewM N 0).coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero h
  rw [h0, skewM_coeff_self N 0 (Nat.zero_le _), map_one]


/-! ## The three-term recurrence -/

theorem padeTildeP_one (m : ℕ) :
    padeTildeP 1 m = C ((Nat.factorial (m + 1) : ℝ)) - C ((Nat.factorial m : ℝ)) * X := by
  have h := padeTildeP_shift_p 0 m
  rw [padeTildeP_zero m, Polynomial.derivative_C, mul_zero, sub_zero] at h
  have hc : ((Nat.factorial (m + 1) : ℕ) : ℝ) = (((0 : ℕ) : ℝ) + (m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [show (1 : ℕ) = 0 + 1 from rfl, h, hc, map_mul]
  ring

/-- The three-term recurrence for the scaled numerators:
`X P̃_{q,p} = -p P̃_{q+1,p-1} + (p - q) P̃_{q,p} + q P̃_{q-1,p+1}`. -/
theorem padeTildeP_three_term (q p : ℕ) (hp : 1 ≤ p) :
    X * padeTildeP q p
      = -(C (p : ℝ)) * padeTildeP (q + 1) (p - 1) + C ((p : ℝ) - q) * padeTildeP q p
        + C (q : ℝ) * padeTildeP (q - 1) (p + 1) := by
  have hf : (p : ℝ) * (Nat.factorial (p - 1) : ℝ) = (Nat.factorial p : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (show p ≠ 0 by omega)
  have hfC : C ((p : ℝ)) * C ((Nat.factorial (p - 1) : ℝ)) = C ((Nat.factorial p : ℝ)) := by
    rw [← map_mul, hf]
  cases q with
  | zero =>
    rw [padeTildeP_zero, padeTildeP_one (p - 1), show (p - 1) + 1 = p by omega]
    simp only [Nat.cast_zero, sub_zero, map_zero, zero_mul, add_zero]
    linear_combination (-X) * hfC
  | succ i =>
    have hmix := padeTildeP_mix (i + 1) p hp
    have hd1 := padeTildeP_diff (i + 1 + 1) p (by omega) hp
    have hd2 := padeTildeP_diff (i + 1) (p + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hmix hd1 hd2 ⊢
    push_cast at hmix hd1 hd2 ⊢
    simp only [map_sub, map_add, map_one] at hmix hd1 hd2 ⊢
    linear_combination X * hmix + (C ((p : ℝ))) * hd1 + (C ((i : ℝ)) + 1) * hd2

/-- The three-term recurrence for the scaled denominators:
`X Q̃_{p,q} = p Q̃_{p-1,q+1} - (p - q) Q̃_{p,q} - q Q̃_{p+1,q-1}`. -/
theorem padeTildeQ_three_term (p q : ℕ) (hp : 1 ≤ p) :
    X * padeTildeQ p q
      = C (p : ℝ) * padeTildeQ (p - 1) (q + 1) - C ((p : ℝ) - q) * padeTildeQ p q
        - C (q : ℝ) * padeTildeQ (p + 1) (q - 1) := by
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (padeTildeP_three_term q p hp)
  simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp] at h
  unfold padeTildeQ
  linear_combination -h

theorem skewM_one (N : ℕ) (hN : 1 ≤ N) : skewM N 1 = X + C (N : ℝ) := by
  have hfac : (N : ℝ) * (Nat.factorial (N - 1) : ℝ) = (Nat.factorial N : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (show N ≠ 0 by omega)
  have hne : (Nat.factorial (N - 1) : ℝ) ≠ 0 := by positivity
  have hfacC : C ((N : ℝ)) * C ((Nat.factorial (N - 1) : ℝ)) = C ((Nat.factorial N : ℝ)) := by
    rw [← map_mul, hfac]
  have hab : C (((Nat.factorial (N - 1) : ℝ))⁻¹) * C ((Nat.factorial (N - 1) : ℝ)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [skewM_eq_tilde N 1 hN]
  unfold padeTildeQ
  rw [padeTildeP_one (N - 1), show (N - 1) + 1 = N by omega]
  simp only [sub_comp, mul_comp, C_comp, X_comp]
  linear_combination (-(C (((Nat.factorial (N - 1) : ℝ))⁻¹))) * hfacC + (X + C (N : ℝ)) * hab

/-- **The three-term recurrence for the monic polynomials `M_j`**, with the convention
`M_{-1} = 0` (the coefficient `j (N + 1 - j)` vanishes at `j = 0`):
`X M_j = M_{j+1} - (N - 2j) M_j - j (N + 1 - j) M_{j-1}`. -/
theorem skewM_rec (N j : ℕ) (hj : j < N) :
    X * skewM N j
      = skewM N (j + 1) - C ((N : ℝ) - 2 * j) * skewM N j
        - C ((j : ℝ) * ((N : ℝ) + 1 - j)) * skewM N (j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [Nat.cast_zero, zero_mul, map_zero, mul_zero, sub_zero]
    rw [skewM_zero, skewM_one N (by omega)]
    ring
  · have hp : 1 ≤ N - j := by omega
    have hjN : j ≤ N := by omega
    have hP : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hjN]
    have hPne : ((N - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac1 : ((N - j : ℕ) : ℝ) * (Nat.factorial (N - (j + 1)) : ℝ)
        = (Nat.factorial (N - j) : ℝ) := by
      have h := Nat.mul_factorial_pred (show N - j ≠ 0 by omega)
      rw [show N - j - 1 = N - (j + 1) by omega] at h
      exact_mod_cast h
    have hrA : ((Nat.factorial (N - j) : ℝ))⁻¹ * ((N - j : ℕ) : ℝ)
        = ((Nat.factorial (N - (j + 1)) : ℝ))⁻¹ := by
      have h2 : (Nat.factorial (N - (j + 1)) : ℝ) ≠ 0 := by positivity
      rw [← hfac1]
      field_simp
    have hcA : C (((Nat.factorial (N - j) : ℝ))⁻¹) * C (((N - j : ℕ) : ℝ))
        = C (((Nat.factorial (N - (j + 1)) : ℝ))⁻¹) := by rw [← map_mul, hrA]
    have hcB : C ((N : ℝ) - 2 * (j : ℝ)) = C (((N - j : ℕ) : ℝ) - (j : ℝ)) := by
      rw [hP]; congr 1; ring
    have hfac2 : (Nat.factorial (N - (j - 1)) : ℝ)
        = (((N - j : ℕ) : ℝ) + 1) * (Nat.factorial (N - j) : ℝ) := by
      rw [show N - (j - 1) = (N - j) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hrC : (j : ℝ) * (((N - j : ℕ) : ℝ) + 1) * ((Nat.factorial (N - (j - 1)) : ℝ))⁻¹
        = ((Nat.factorial (N - j) : ℝ))⁻¹ * (j : ℝ) := by
      have h1 : (((N - j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (Nat.factorial (N - j) : ℝ) ≠ 0 := by positivity
      rw [hfac2]
      field_simp
    have hcC : C ((j : ℝ) * ((N : ℝ) + 1 - (j : ℝ)))
          * C (((Nat.factorial (N - (j - 1)) : ℝ))⁻¹)
        = C (((Nat.factorial (N - j) : ℝ))⁻¹) * C ((j : ℝ)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      rw [show (N : ℝ) + 1 - (j : ℝ) = ((N - j : ℕ) : ℝ) + 1 by rw [hP]; ring]
      exact hrC
    have h3 := padeTildeQ_three_term (N - j) j hp
    rw [show N - j - 1 = N - (j + 1) by omega, show N - j + 1 = N - (j - 1) by omega] at h3
    rw [skewM_eq_tilde N j hjN, skewM_eq_tilde N (j + 1) (by omega),
      skewM_eq_tilde N (j - 1) (by omega)]
    linear_combination (C (((Nat.factorial (N - j) : ℝ))⁻¹)) * h3
      + (padeTildeQ (N - (j + 1)) (j + 1)) * hcA
      + (C (((Nat.factorial (N - j) : ℝ))⁻¹) * padeTildeQ (N - j) j) * hcB
      + (padeTildeQ (N - (j - 1)) (j - 1)) * hcC

/-! ## The vector attached to a root of `M_q` -/

/-- The squared normalising weight `j! · N!/(N-j)!` of the `j`-th entry. -/
noncomputable def skewNormSq (N j : ℕ) : ℝ :=
  (Nat.factorial j : ℝ) * ((Nat.factorial N : ℝ) / Nat.factorial (N - j))

/-- The normalising weight `sqrt (j! · N!/(N-j)!)`. -/
noncomputable def skewNorm (N j : ℕ) : ℝ := Real.sqrt (skewNormSq N j)

theorem skewNormSq_pos (N j : ℕ) : 0 < skewNormSq N j := by
  unfold skewNormSq; positivity

theorem skewNorm_pos (N j : ℕ) : 0 < skewNorm N j := Real.sqrt_pos.mpr (skewNormSq_pos N j)

theorem skewNorm_ne_zero (N j : ℕ) : (skewNorm N j : ℂ) ≠ 0 := by
  simpa using (skewNorm_pos N j).ne'

theorem skewNorm_zero (N : ℕ) : skewNorm N 0 = 1 := by
  unfold skewNorm skewNormSq
  rw [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    div_self (show (Nat.factorial N : ℝ) ≠ 0 by positivity), Real.sqrt_one]

theorem skewNormSq_succ (N j : ℕ) (hj : j < N) :
    skewNormSq N (j + 1) = ((j : ℝ) + 1) * ((N : ℝ) - j) * skewNormSq N j := by
  have hP : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hfac1 : ((N - j : ℕ) : ℝ) * (Nat.factorial (N - (j + 1)) : ℝ)
      = (Nat.factorial (N - j) : ℝ) := by
    have h := Nat.mul_factorial_pred (show N - j ≠ 0 by omega)
    rw [show N - j - 1 = N - (j + 1) by omega] at h
    exact_mod_cast h
  have h2 : (Nat.factorial (N - (j + 1)) : ℝ) ≠ 0 := by positivity
  have h3 : ((N - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold skewNormSq
  rw [Nat.factorial_succ]
  push_cast
  rw [← hP, ← hfac1]
  field_simp

theorem skewNorm_succ (N j : ℕ) (hj : j < N) :
    skewNorm N (j + 1) = Real.sqrt (((j : ℝ) + 1) * ((N : ℝ) - j)) * skewNorm N j := by
  have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
  unfold skewNorm
  rw [skewNormSq_succ N j hj, Real.sqrt_mul (by nlinarith : (0:ℝ) ≤ ((j : ℝ) + 1) * ((N : ℝ) - j))]

/-- The normalised entries `v_j = M_j(ζ) / sqrt (j! · N!/(N-j)!)`. -/
noncomputable def skewVec (N : ℕ) (ζ : ℂ) (j : ℕ) : ℂ :=
  aeval ζ (skewM N j) / ((skewNorm N j : ℝ) : ℂ)

theorem skewVec_zero (N : ℕ) (ζ : ℂ) : skewVec N ζ 0 = 1 := by
  unfold skewVec
  rw [skewM_zero, skewNorm_zero]
  simp

/-- The off-diagonal weights `γ_r = sqrt (r (N + 1 - r))` for `r < q`, and `0` for `r ≥ q`.
At `r = 0` the formula itself returns `sqrt 0 = 0`, so the two conventions agree. -/
noncomputable def skewGamma (N q r : ℕ) : ℝ :=
  if r < q then Real.sqrt ((r : ℝ) * ((N : ℝ) + 1 - r)) else 0

theorem skewGamma_nonneg (N q r : ℕ) : 0 ≤ skewGamma N q r := by
  unfold skewGamma; split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem skewGamma_eq_zero_of_le (N q r : ℕ) (h : q ≤ r) : skewGamma N q r = 0 := by
  unfold skewGamma; rw [if_neg (by omega)]

theorem skewGamma_zero (N q : ℕ) : skewGamma N q 0 = 0 := by
  unfold skewGamma; split_ifs
  · rw [Nat.cast_zero, zero_mul, Real.sqrt_zero]
  · rfl

theorem skewGamma_le (N q r : ℕ) : skewGamma N q r ≤ ((N : ℝ) + 1) / 2 := by
  unfold skewGamma
  split_ifs
  · have h1 : (r : ℝ) * ((N : ℝ) + 1 - r) ≤ (((N : ℝ) + 1) / 2) ^ 2 := by
      nlinarith [sq_nonneg (((N : ℝ) + 1) / 2 - (r : ℝ))]
    calc Real.sqrt ((r : ℝ) * ((N : ℝ) + 1 - r))
        ≤ Real.sqrt ((((N : ℝ) + 1) / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ((N : ℝ) + 1) / 2 := Real.sqrt_sq (by positivity)
  · positivity

/-- The recurrence of the monic family, evaluated at a complex point. -/
theorem skewM_rec_aeval (N j : ℕ) (hj : j < N) (ζ : ℂ) :
    ζ * aeval ζ (skewM N j)
      = aeval ζ (skewM N (j + 1)) - (((N : ℝ) - 2 * j : ℝ) : ℂ) * aeval ζ (skewM N j)
        - (((j : ℝ) * ((N : ℝ) + 1 - j) : ℝ) : ℂ) * aeval ζ (skewM N (j - 1)) := by
  have h := congrArg (fun r : ℝ[X] => aeval ζ r) (skewM_rec N j hj)
  simpa [Complex.coe_algebraMap] using h

/-- **The three-term recurrence for the normalised entries.** -/
theorem skewVec_rec (N q : ℕ) (hqN : q ≤ N) (ζ : ℂ) (hζ : aeval ζ (skewM N q) = 0)
    (j : ℕ) (hj : j < q) :
    ζ * skewVec N ζ j
      = ((skewGamma N q (j + 1) : ℝ) : ℂ) * skewVec N ζ (j + 1)
        - (((N : ℝ) - 2 * j : ℝ) : ℂ) * skewVec N ζ j
        - ((skewGamma N q j : ℝ) : ℂ) * skewVec N ζ (j - 1) := by
  have hjN : j < N := lt_of_lt_of_le hj hqN
  have hjNR : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hs := skewNorm_ne_zero N j
  have hs1 := skewNorm_ne_zero N (j + 1)
  have hsm := skewNorm_ne_zero N (j - 1)
  have hA : ((skewGamma N q (j + 1) : ℝ) : ℂ) * skewVec N ζ (j + 1)
      = aeval ζ (skewM N (j + 1)) / ((skewNorm N j : ℝ) : ℂ) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt
    · rw [show j + 1 = q from heq, skewGamma_eq_zero_of_le N q q le_rfl, hζ]
      simp
    · have hgam : skewGamma N q (j + 1) = Real.sqrt (((j : ℝ) + 1) * ((N : ℝ) - j)) := by
        unfold skewGamma
        rw [if_pos hlt]
        congr 1
        push_cast
        ring
      have hgpos : 0 < Real.sqrt (((j : ℝ) + 1) * ((N : ℝ) - j)) :=
        Real.sqrt_pos.mpr (by nlinarith)
      have hgne : ((Real.sqrt (((j : ℝ) + 1) * ((N : ℝ) - j)) : ℝ) : ℂ) ≠ 0 := by
        simpa using hgpos.ne'
      unfold skewVec
      rw [hgam, skewNorm_succ N j hjN]
      push_cast
      field_simp
  have hB : ((skewGamma N q j : ℝ) : ℂ) * skewVec N ζ (j - 1)
      = (((j : ℝ) * ((N : ℝ) + 1 - j) : ℝ) : ℂ) * aeval ζ (skewM N (j - 1))
          / ((skewNorm N j : ℝ) : ℂ) := by
    have hreal : (j : ℝ) * ((N : ℝ) + 1 - j) * skewNorm N (j - 1)
        = skewGamma N q j * skewNorm N j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [skewGamma_zero]
        simp
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hiN : i < N := by omega
        have hgam : skewGamma N q (i + 1) = Real.sqrt (((i : ℝ) + 1) * ((N : ℝ) - i)) := by
          unfold skewGamma
          rw [if_pos hj]
          congr 1
          push_cast
          ring
        have hiNR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN.le
        rw [Nat.add_sub_cancel, hgam, skewNorm_succ N i hiN, ← mul_assoc,
          Real.mul_self_sqrt (by nlinarith : (0:ℝ) ≤ ((i : ℝ) + 1) * ((N : ℝ) - i))]
        push_cast
        ring
    have hcast : ((((j : ℝ) * ((N : ℝ) + 1 - j)) : ℝ) : ℂ) * ((skewNorm N (j - 1) : ℝ) : ℂ)
        = ((skewGamma N q j : ℝ) : ℂ) * ((skewNorm N j : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    unfold skewVec
    field_simp
    linear_combination (-(aeval ζ (skewM N (j - 1)))) * hcast
  have h := skewM_rec_aeval N j hjN ζ
  rw [hA, hB]
  unfold skewVec
  field_simp
  linear_combination h

/-! ## The real-part identity -/

/-- `∑_{j < q} |v_j|^2`, the squared length of the vector attached to a root. -/
noncomputable def skewSum (N q : ℕ) (ζ : ℂ) : ℝ :=
  ∑ j ∈ Finset.range q, ‖skewVec N ζ j‖ ^ 2

theorem skewSum_ge_one (N q : ℕ) (hq : 1 ≤ q) (ζ : ℂ) : 1 ≤ skewSum N q ζ := by
  have h0 : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun j => ‖skewVec N ζ j‖ ^ 2)
    (fun i _ => by positivity) h0
  rw [skewVec_zero] at h
  simpa [skewSum] using h

theorem skewSum_pos (N q : ℕ) (hq : 1 ≤ q) (ζ : ℂ) : 0 < skewSum N q ζ :=
  lt_of_lt_of_le zero_lt_one (skewSum_ge_one N q hq ζ)

/-- **The real-part identity.**  Multiplying the three-term recurrence by `conj v_j`, summing
over `j < q` and discarding the purely imaginary skew-Hermitian off-diagonal part gives
`(Re ζ) ∑ |v_j|^2 = -∑ (N - 2j) |v_j|^2`. -/
theorem skewRe_identity (N q : ℕ) (hqN : q ≤ N) (ζ : ℂ) (hζ : aeval ζ (skewM N q) = 0) :
    ζ.re * skewSum N q ζ
      = -∑ j ∈ Finset.range q, ((N : ℝ) - 2 * j) * ‖skewVec N ζ j‖ ^ 2 := by
  classical
  set T : ℂ := ∑ j ∈ Finset.range q,
      ((skewGamma N q (j + 1) : ℝ) : ℂ) * skewVec N ζ (j + 1)
        * (starRingEnd ℂ) (skewVec N ζ j) with hTdef
  have key : ∀ j ∈ Finset.range q,
      ζ * ((‖skewVec N ζ j‖ ^ 2 : ℝ) : ℂ)
        = ((skewGamma N q (j + 1) : ℝ) : ℂ) * skewVec N ζ (j + 1)
              * (starRingEnd ℂ) (skewVec N ζ j)
          - (((N : ℝ) - 2 * j : ℝ) : ℂ) * ((‖skewVec N ζ j‖ ^ 2 : ℝ) : ℂ)
          - ((skewGamma N q j : ℝ) : ℂ) * skewVec N ζ (j - 1)
              * (starRingEnd ℂ) (skewVec N ζ j) := by
    intro j hjm
    have hj := Finset.mem_range.mp hjm
    have hrec := skewVec_rec N q hqN ζ hζ j hj
    have hmc : skewVec N ζ j * (starRingEnd ℂ) (skewVec N ζ j)
        = ((‖skewVec N ζ j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    linear_combination ((starRingEnd ℂ) (skewVec N ζ j)) * hrec
      - (ζ + (((N : ℝ) - 2 * j : ℝ) : ℂ)) * hmc
  have hsum := Finset.sum_congr rfl key
  have hTT : (∑ j ∈ Finset.range q, ((skewGamma N q j : ℝ) : ℂ) * skewVec N ζ (j - 1)
        * (starRingEnd ℂ) (skewVec N ζ j)) = (starRingEnd ℂ) T := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [hTdef]
    · obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
      have e1 : (∑ j ∈ Finset.range (Q + 1), ((skewGamma N (Q + 1) j : ℝ) : ℂ)
            * skewVec N ζ (j - 1) * (starRingEnd ℂ) (skewVec N ζ j))
          = ∑ i ∈ Finset.range Q, ((skewGamma N (Q + 1) (i + 1) : ℝ) : ℂ)
              * skewVec N ζ i * (starRingEnd ℂ) (skewVec N ζ (i + 1)) := by
        rw [Finset.sum_range_succ' (fun j => ((skewGamma N (Q + 1) j : ℝ) : ℂ)
          * skewVec N ζ (j - 1) * (starRingEnd ℂ) (skewVec N ζ j)) Q, skewGamma_zero]
        simp
      have e2 : (starRingEnd ℂ) T
          = ∑ i ∈ Finset.range Q, ((skewGamma N (Q + 1) (i + 1) : ℝ) : ℂ)
              * skewVec N ζ i * (starRingEnd ℂ) (skewVec N ζ (i + 1)) := by
        rw [hTdef, map_sum, Finset.sum_range_succ,
          skewGamma_eq_zero_of_le N (Q + 1) (Q + 1) le_rfl]
        simp only [Complex.ofReal_zero, zero_mul, map_zero, add_zero]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
        ring
      rw [e1, e2]
  have hl : ζ * ((skewSum N q ζ : ℝ) : ℂ)
      = ∑ j ∈ Finset.range q, ζ * ((‖skewVec N ζ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [skewSum, Complex.ofReal_sum]
  have hmain : ζ * ((skewSum N q ζ : ℝ) : ℂ)
      = -(∑ j ∈ Finset.range q, (((N : ℝ) - 2 * j : ℝ) : ℂ)
            * ((‖skewVec N ζ j‖ ^ 2 : ℝ) : ℂ))
        + (T - (starRingEnd ℂ) T) := by
    rw [hl, hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hTT, hTdef]
    ring
  have hre := congrArg Complex.re hmain
  simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, mul_zero, sub_zero, zero_mul,
    sub_self, add_zero] at hre
  linarith [hre]

/-! ## Consequences for a root of `M_q` -/

/-- **Left half-plane bound with an explicit gap.**  If `N - 2(q-1) ≥ c` then every root of
`M_q` has real part at most `-c`. -/
theorem skewRoot_re_le (N q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) (ζ : ℂ)
    (hζ : aeval ζ (skewM N q) = 0) (c : ℝ) (hc : c ≤ (N : ℝ) - 2 * ((q : ℝ) - 1)) :
    ζ.re ≤ -c := by
  have hS := skewSum_ge_one N q hq1 ζ
  have hid := skewRe_identity N q hqN ζ hζ
  have hbound : c * skewSum N q ζ
      ≤ ∑ j ∈ Finset.range q, ((N : ℝ) - 2 * j) * ‖skewVec N ζ j‖ ^ 2 := by
    rw [skewSum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hiq : i < q := Finset.mem_range.mp hi
    have hiq' : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hiq
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [hS, hid, hbound]

/-- **The quantitative left half-plane bound** `Re ζ ≤ -N / ∑_{j<q} |v_j|^2`, valid whenever
`N - 2(q-1) ≥ 0`. -/
theorem skewRoot_re_le_div (N q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hgap : 2 * ((q : ℝ) - 1) ≤ (N : ℝ)) (ζ : ℂ) (hζ : aeval ζ (skewM N q) = 0) :
    ζ.re ≤ -(N : ℝ) / skewSum N q ζ := by
  have hS := skewSum_pos N q hq1 ζ
  have hid := skewRe_identity N q hqN ζ hζ
  have hnn : ∀ i ∈ Finset.range q, 0 ≤ ((N : ℝ) - 2 * i) * ‖skewVec N ζ i‖ ^ 2 := by
    intro i hi
    have hiq : i < q := Finset.mem_range.mp hi
    have hiq' : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hiq
    exact mul_nonneg (by linarith) (by positivity)
  have h0 := Finset.single_le_sum (f := fun j => ((N : ℝ) - 2 * j) * ‖skewVec N ζ j‖ ^ 2)
    hnn (Finset.mem_range.mpr (show 0 < q by omega))
  rw [skewVec_zero] at h0
  simp only [Nat.cast_zero, mul_zero, sub_zero, norm_one, one_pow, mul_one] at h0
  rw [le_div_iff₀ hS]
  linarith

/-- **Strict left half-plane bound.**  If `N - 2(q-1) ≥ 0` and `N ≥ 1`, then every root of
`M_q` satisfies `Re ζ ≤ -N / ∑ |v_j|^2 < 0`. -/
theorem skewRoot_re_neg (N q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hN : 1 ≤ N)
    (hgap : 2 * ((q : ℝ) - 1) ≤ (N : ℝ)) (ζ : ℂ) (hζ : aeval ζ (skewM N q) = 0) :
    ζ.re < 0 := by
  have hS := skewSum_pos N q hq1 ζ
  have h := skewRoot_re_le_div N q hq1 hqN hgap ζ hζ
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hneg : -(N : ℝ) / skewSum N q ζ < 0 := div_neg_of_neg_of_pos (by linarith) hS
  linarith

/-- **The linear modulus bound** `|ζ| ≤ 2N + 1` for every root of `M_q`. -/
theorem skewRoot_norm_le (N q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) (ζ : ℂ)
    (hζ : aeval ζ (skewM N q) = 0) : ‖ζ‖ ≤ 2 * (N : ℝ) + 1 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range q)
    (fun j => ‖skewVec N ζ j‖) ⟨0, Finset.mem_range.mpr (show 0 < q by omega)⟩
  have hmq : m < q := Finset.mem_range.mp hm
  have hone : (1 : ℝ) ≤ ‖skewVec N ζ m‖ := by
    have h : ‖skewVec N ζ 0‖ ≤ ‖skewVec N ζ m‖ :=
      hmax 0 (Finset.mem_range.mpr (show 0 < q by omega))
    rwa [skewVec_zero, norm_one] at h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmN : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast lt_of_lt_of_le hmq hqN
  have hrec := skewVec_rec N q hqN ζ hζ m hmq
  have hA : ‖((skewGamma N q (m + 1) : ℝ) : ℂ) * skewVec N ζ (m + 1)‖
      ≤ ((N : ℝ) + 1) / 2 * ‖skewVec N ζ m‖ := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmq) with heq | hlt
    · rw [show m + 1 = q from heq, skewGamma_eq_zero_of_le N q q le_rfl]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · have hle : ‖skewVec N ζ (m + 1)‖ ≤ ‖skewVec N ζ m‖ :=
        hmax (m + 1) (Finset.mem_range.mpr hlt)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (skewGamma_nonneg N q (m + 1))]
      exact mul_le_mul (skewGamma_le N q (m + 1)) hle (norm_nonneg _) (by positivity)
  have hB : ‖((skewGamma N q m : ℝ) : ℂ) * skewVec N ζ (m - 1)‖
      ≤ ((N : ℝ) + 1) / 2 * ‖skewVec N ζ m‖ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [skewGamma_zero]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · have hle : ‖skewVec N ζ (m - 1)‖ ≤ ‖skewVec N ζ m‖ :=
        hmax (m - 1) (Finset.mem_range.mpr (by omega))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (skewGamma_nonneg N q m)]
      exact mul_le_mul (skewGamma_le N q m) hle (norm_nonneg _) (by positivity)
  have hC : ‖(((N : ℝ) - 2 * m : ℝ) : ℂ) * skewVec N ζ m‖ ≤ (N : ℝ) * ‖skewVec N ζ m‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have ht2 := norm_sub_le (((skewGamma N q (m + 1) : ℝ) : ℂ) * skewVec N ζ (m + 1))
      ((((N : ℝ) - 2 * m : ℝ) : ℂ) * skewVec N ζ m)
  have ht1 := norm_sub_le (((skewGamma N q (m + 1) : ℝ) : ℂ) * skewVec N ζ (m + 1)
      - (((N : ℝ) - 2 * m : ℝ) : ℂ) * skewVec N ζ m)
      (((skewGamma N q m : ℝ) : ℂ) * skewVec N ζ (m - 1))
  have hz : ‖ζ‖ * ‖skewVec N ζ m‖
      = ‖((skewGamma N q (m + 1) : ℝ) : ℂ) * skewVec N ζ (m + 1)
          - (((N : ℝ) - 2 * m : ℝ) : ℂ) * skewVec N ζ m
          - ((skewGamma N q m : ℝ) : ℂ) * skewVec N ζ (m - 1)‖ := by
    rw [← hrec, norm_mul]
  have hpos : (0 : ℝ) < ‖skewVec N ζ m‖ := lt_of_lt_of_le zero_lt_one hone
  have hfinal : ‖ζ‖ * ‖skewVec N ζ m‖ ≤ (2 * (N : ℝ) + 1) * ‖skewVec N ζ m‖ := by
    rw [hz]
    nlinarith [ht1, ht2, hA, hB, hC]
  exact le_of_mul_le_mul_right hfinal hpos

/-! ## Root and pole location for the subdiagonal approximants -/

theorem skewM_aeval_eq_zero (N q : ℕ) (ζ : ℂ) (h : aeval ζ (padeQ (N - q) q) = 0) :
    aeval ζ (skewM N q) = 0 := by
  unfold skewM
  rw [map_mul, h, mul_zero]

/-- **Pole location, unconditionally.**  For `k ≤ 2` every zero of the Padé denominator
`Q_{n,n+k}` has strictly negative real part; in particular `r_{[n,n+k]}` has no pole in the
closed right half-plane. -/
theorem padeQ_root_re_neg (n k : ℕ) (hk : k ≤ 2) (hnk : 1 ≤ n + k) {z : ℂ}
    (hz : aeval z (padeQ n (n + k)) = 0) : z.re < 0 := by
  have hNq : (2 * n + k) - (n + k) = n := by omega
  have h : aeval z (skewM (2 * n + k) (n + k)) = 0 := by
    apply skewM_aeval_eq_zero
    rw [hNq]
    exact hz
  have hgap : 2 * (((n + k : ℕ) : ℝ) - 1) ≤ ((2 * n + k : ℕ) : ℝ) := by
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    push_cast
    linarith
  exact skewRoot_re_neg (2 * n + k) (n + k) (by omega) (by omega) (by omega) hgap z h

/-- `Q_{n,n+k}` does not vanish anywhere in the closed right half-plane (`k ≤ 2`). -/
theorem padeQ_ne_zero_of_re_nonneg (n k : ℕ) (hk : k ≤ 2) (hnk : 1 ≤ n + k) {z : ℂ}
    (hz : 0 ≤ z.re) : aeval z (padeQ n (n + k)) ≠ 0 := fun h =>
  absurd (padeQ_root_re_neg n k hk hnk h) (not_lt.mpr hz)

/-- **Zero location of the numerator, unconditionally.**  Every zero of `P_{n,n+k}` has real
part at least `k + 2`.  This uses `P_{n,n+k}(z) = Q_{n+k,n}(-z)` and holds for every `k`. -/
theorem padeP_root_re_ge (n k : ℕ) (hn : 1 ≤ n) {z : ℂ}
    (hz : aeval z (padeP n (n + k)) = 0) : (k : ℝ) + 2 ≤ z.re := by
  have h1 : aeval (-z) (padeQ (n + k) n) = 0 := by
    rw [padeQ_eval_eq (n + k) n (-z), neg_neg]
    exact hz
  have hNq : (2 * n + k) - n = n + k := by omega
  have h : aeval (-z) (skewM (2 * n + k) n) = 0 := by
    apply skewM_aeval_eq_zero
    rw [hNq]
    exact h1
  have hc : (k : ℝ) + 2 ≤ ((2 * n + k : ℕ) : ℝ) - 2 * (((n : ℕ) : ℝ) - 1) := by
    push_cast
    linarith
  have hre := skewRoot_re_le (2 * n + k) n (by omega) (by omega) (-z) h ((k : ℝ) + 2) hc
  rw [Complex.neg_re] at hre
  linarith

/-- `P_{n,n+k}` does not vanish anywhere in the half-plane `Re z < k + 2`. -/
theorem padeP_ne_zero_of_re_lt (n k : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : z.re < (k : ℝ) + 2) :
    aeval z (padeP n (n + k)) ≠ 0 := fun h =>
  absurd (padeP_root_re_ge n k hn h) (not_le.mpr hz)

/-- **The linear modulus bound for the poles**: every zero of `Q_{n,n+k}` has modulus at most
`4n + 2k + 1`. -/
theorem padeQ_root_norm_le (n k : ℕ) (hnk : 1 ≤ n + k) {z : ℂ}
    (hz : aeval z (padeQ n (n + k)) = 0) : ‖z‖ ≤ 4 * (n : ℝ) + 2 * k + 1 := by
  have hNq : (2 * n + k) - (n + k) = n := by omega
  have h : aeval z (skewM (2 * n + k) (n + k)) = 0 := by
    apply skewM_aeval_eq_zero
    rw [hNq]
    exact hz
  have hb := skewRoot_norm_le (2 * n + k) (n + k) (by omega) (by omega) z h
  have hcast : ((2 * n + k : ℕ) : ℝ) = 2 * (n : ℝ) + k := by push_cast; ring
  rw [hcast] at hb
  linarith

/-- **The linear modulus bound for the zeros**: every zero of `P_{n,n+k}` has modulus at most
`4n + 2k + 1`. -/
theorem padeP_root_norm_le (n k : ℕ) (hn : 1 ≤ n) {z : ℂ}
    (hz : aeval z (padeP n (n + k)) = 0) : ‖z‖ ≤ 4 * (n : ℝ) + 2 * k + 1 := by
  have h1 : aeval (-z) (padeQ (n + k) n) = 0 := by
    rw [padeQ_eval_eq (n + k) n (-z), neg_neg]
    exact hz
  have hNq : (2 * n + k) - n = n + k := by omega
  have h : aeval (-z) (skewM (2 * n + k) n) = 0 := by
    apply skewM_aeval_eq_zero
    rw [hNq]
    exact h1
  have hb := skewRoot_norm_le (2 * n + k) n (by omega) (by omega) (-z) h
  have hcast : ((2 * n + k : ℕ) : ℝ) = 2 * (n : ℝ) + k := by push_cast; ring
  rw [hcast, norm_neg] at hb
  linarith

/-! ## The Cayley transform -/

/-- The Cayley map `w ↦ (1 + w)/(1 - w)`, which carries the closed unit disc minus `{1}` onto
the closed right half-plane. -/
noncomputable def cayley (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- The inverse Cayley map `z ↦ (z - 1)/(z + 1)`. -/
noncomputable def cayleyInv (z : ℂ) : ℂ := (z - 1) / (z + 1)

theorem cayley_re (w : ℂ) :
    (cayley w).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  unfold cayley
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re,
    Complex.sub_im, Complex.normSq_apply]
  ring

/-- On the closed unit disc the Cayley image lies in the closed right half-plane. -/
theorem cayley_re_nonneg (w : ℂ) (hw : ‖w‖ ≤ 1) : 0 ≤ (cayley w).re := by
  rw [cayley_re]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  have h : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  linarith

/-- On the unit circle the Cayley image lies on the imaginary axis. -/
theorem cayley_re_eq_zero (w : ℂ) (hw : ‖w‖ = 1) : (cayley w).re = 0 := by
  rw [cayley_re, Complex.normSq_eq_norm_sq, hw]
  norm_num

theorem add_one_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z + 1 ≠ 0 := by
  intro h
  have hre : (z + 1).re = 0 := by rw [h]; simp
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

theorem cayleyInv_norm_lt_one {z : ℂ} (hz : 0 < z.re) : ‖cayleyInv z‖ < 1 := by
  have hne : z + 1 ≠ 0 := add_one_ne_zero_of_re_pos hz
  have hnp : 0 < ‖z + 1‖ := norm_pos_iff.mpr hne
  have h1 : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith [hz]
  have h2 : ‖z - 1‖ < ‖z + 1‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  unfold cayleyInv
  rw [norm_div, div_lt_one hnp]
  exact h2

theorem cayley_cayleyInv {z : ℂ} (hz : 0 < z.re) : cayley (cayleyInv z) = z := by
  have hne : z + 1 ≠ 0 := add_one_ne_zero_of_re_pos hz
  have h1 : 1 + (z - 1) / (z + 1) = 2 * z / (z + 1) := by field_simp; ring
  have h2 : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp; ring
  have h3 : (2 : ℂ) / (z + 1) ≠ 0 := div_ne_zero two_ne_zero hne
  unfold cayley cayleyInv
  rw [h1, h2, div_eq_iff h3]
  ring

theorem eq_I_mul_im_of_re_eq_zero {z : ℂ} (h : z.re = 0) : z = I * ((z.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [h]

/-! ## The homogenised Möbius pull-back of a polynomial -/

/-- For a real polynomial `R` and a degree bound `D`, the complex polynomial
`∑_{i ≤ D} R_i (1+X)^i (1-X)^{D-i}`, which equals `(1-w)^D R((1+w)/(1-w))` at every `w ≠ 1`. -/
noncomputable def mobiusP (D : ℕ) (R : ℝ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (D + 1), C (((R.coeff i : ℝ) : ℂ)) * (1 + X) ^ i * (1 - X) ^ (D - i)

theorem eval_mobiusP (D : ℕ) (R : ℝ[X]) (w : ℂ) :
    (mobiusP D R).eval w
      = ∑ i ∈ Finset.range (D + 1),
          ((R.coeff i : ℝ) : ℂ) * (1 + w) ^ i * (1 - w) ^ (D - i) := by
  unfold mobiusP
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

theorem eval_mobiusP_one (D : ℕ) (R : ℝ[X]) :
    (mobiusP D R).eval 1 = ((R.coeff D : ℝ) : ℂ) * 2 ^ D := by
  rw [eval_mobiusP, Finset.sum_eq_single D]
  · rw [Nat.sub_self, pow_zero, mul_one]
    norm_num
  · intro b hb hne
    have hbD : b < D := by
      have := Finset.mem_range.mp hb; omega
    rw [show (1 : ℂ) - 1 = 0 by ring, zero_pow (by omega : D - b ≠ 0), mul_zero]
  · intro h
    exact absurd (Finset.self_mem_range_succ D) h

/-- **The defining property of `mobiusP`.** -/
theorem eval_mobiusP_eq (D : ℕ) (R : ℝ[X]) (hD : R.natDegree < D + 1) {w : ℂ} (hw : w ≠ 1) :
    (mobiusP D R).eval w = (1 - w) ^ D * aeval (cayley w) R := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  rw [eval_mobiusP, Polynomial.aeval_eq_sum_range' hD (cayley w), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hiD : i ≤ D := by have := Finset.mem_range.mp hi; omega
  have hpow : ((1 : ℂ) - w) ^ (D - i) * ((1 : ℂ) - w) ^ i = ((1 : ℂ) - w) ^ D := by
    rw [← pow_add, show (D - i) + i = D by omega]
  have hui : ((1 : ℂ) - w) ^ i ≠ 0 := pow_ne_zero _ h1
  rw [Complex.real_smul, cayley, div_pow, ← hpow]
  field_simp

/-! ## The derivative of the approximant as a quotient of polynomials -/

/-- The numerator of `r'_{[n,n+k]}`, namely `P' Q - P Q'`. -/
noncomputable def padeDerivNum (n k : ℕ) : ℝ[X] :=
  derivative (padeP n (n + k)) * padeQ n (n + k)
    - padeP n (n + k) * derivative (padeQ n (n + k))

/-- The denominator of `r'_{[n,n+k]}`, namely `Q^2`. -/
noncomputable def padeDerivDen (n k : ℕ) : ℝ[X] := padeQ n (n + k) * padeQ n (n + k)

theorem deriv_padeRatio_eq_ratio (n k : ℕ) {z : ℂ} (hz : aeval z (padeQ n (n + k)) ≠ 0) :
    deriv (padeRatio n (n + k)) z
      = aeval z (padeDerivNum n k) / aeval z (padeDerivDen n k) := by
  rw [deriv_padeRatio n (n + k) z hz]
  unfold padeDerivNum padeDerivDen
  rw [map_sub, map_mul, map_mul, map_mul, sq]

theorem padeDerivNum_natDegree_le (n k : ℕ) : (padeDerivNum n k).natDegree ≤ 2 * n + k := by
  unfold padeDerivNum
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have h1 := Polynomial.natDegree_derivative_le (padeP n (n + k))
    have h2 := padeP_natDegree_le n (n + k)
    have h3 := padeQ_natDegree_le n (n + k)
    omega
  · refine natDegree_mul_le.trans ?_
    have h1 := Polynomial.natDegree_derivative_le (padeQ n (n + k))
    have h2 := padeP_natDegree_le n (n + k)
    have h3 := padeQ_natDegree_le n (n + k)
    omega

theorem padeDerivNum_coeff_top (n k : ℕ) (hk : 1 ≤ k) :
    (padeDerivNum n k).coeff (2 * (n + k)) = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (padeDerivNum_natDegree_le n k) (by omega))

theorem padeDerivDen_natDegree_le (n k : ℕ) : (padeDerivDen n k).natDegree ≤ 2 * (n + k) := by
  unfold padeDerivDen
  refine natDegree_mul_le.trans ?_
  have h3 := padeQ_natDegree_le n (n + k)
  omega

theorem padeDerivDen_coeff_top_ne_zero (n k : ℕ) :
    (padeDerivDen n k).coeff (2 * (n + k)) ≠ 0 := by
  unfold padeDerivDen
  rw [show 2 * (n + k) = (n + k) + (n + k) by ring,
    Polynomial.coeff_mul_add_eq_of_natDegree_le (padeQ_natDegree_le n (n + k))
      (padeQ_natDegree_le n (n + k)), padeQ_coeff_top]
  have h : (0 : ℝ) < (Nat.factorial n : ℝ) / Nat.factorial (n + (n + k)) := by positivity
  positivity

/-! ## The pull-back to the closed unit disc -/

/-- `r'_{[n,n+k]}` pulled back to the closed unit disc through the Cayley map, with the
factors `(1-w)^{2(n+k)}` cleared from numerator and denominator.  It is a quotient of two
polynomials in `w` whose denominator does not vanish on the closed disc. -/
noncomputable def padeDerivDisc (n k : ℕ) : ℂ → ℂ := fun w =>
  (mobiusP (2 * (n + k)) (padeDerivNum n k)).eval w
    / (mobiusP (2 * (n + k)) (padeDerivDen n k)).eval w

theorem padeDerivDisc_den_ne_zero (n k : ℕ) (hk : k ≤ 2) (hnk : 1 ≤ n + k) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : (mobiusP (2 * (n + k)) (padeDerivDen n k)).eval w ≠ 0 := by
  by_cases h1 : w = 1
  · subst h1
    rw [eval_mobiusP_one]
    exact mul_ne_zero
      (by exact_mod_cast padeDerivDen_coeff_top_ne_zero n k)
      (pow_ne_zero _ (two_ne_zero (α := ℂ)))
  · rw [eval_mobiusP_eq _ _ (by
      have := padeDerivDen_natDegree_le n k; omega) h1]
    refine mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1))) ?_
    unfold padeDerivDen
    rw [map_mul]
    exact mul_ne_zero (padeQ_ne_zero_of_re_nonneg n k hk hnk (cayley_re_nonneg w hw))
      (padeQ_ne_zero_of_re_nonneg n k hk hnk (cayley_re_nonneg w hw))

theorem padeDerivDisc_eq_deriv (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hnk : 1 ≤ n + k)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    padeDerivDisc n k w = deriv (padeRatio n (n + k)) (cayley w) := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hQ : aeval (cayley w) (padeQ n (n + k)) ≠ 0 :=
    padeQ_ne_zero_of_re_nonneg n k hk2 hnk (cayley_re_nonneg w hw)
  unfold padeDerivDisc
  rw [eval_mobiusP_eq _ _ (by have := padeDerivNum_natDegree_le n k; omega) hw1,
    eval_mobiusP_eq _ _ (by have := padeDerivDen_natDegree_le n k; omega) hw1,
    deriv_padeRatio_eq_ratio n k hQ, mul_div_mul_left _ _ (pow_ne_zero _ h1)]

theorem padeDerivDisc_differentiableAt (n k : ℕ) (hk : k ≤ 2) (hnk : 1 ≤ n + k) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (padeDerivDisc n k) w := by
  unfold padeDerivDisc
  exact DifferentiableAt.div
    (Polynomial.differentiable_aeval _).differentiableAt
    (Polynomial.differentiable_aeval _).differentiableAt
    (padeDerivDisc_den_ne_zero n k hk hnk hw)

theorem padeDerivDisc_diffContOnCl (n k : ℕ) (hk : k ≤ 2) (hnk : 1 ≤ n + k) :
    DiffContOnCl ℂ (padeDerivDisc n k) (Metric.ball 0 1) := by
  have hcb : DifferentiableOn ℂ (padeDerivDisc n k) (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    exact (padeDerivDisc_differentiableAt n k hk hnk
      (by simpa using Metric.mem_closedBall.mp hw)).differentiableWithinAt
  refine DifferentiableOn.diffContOnCl ?_
  rwa [closure_ball (0 : ℂ) (one_ne_zero)]

/-! ## The maximum-modulus transfer -/

/-- **The transfer from the imaginary axis to the open right half-plane.**  This discharges the
hypothesis `ImagAxisToHalfPlane` of the previous module: the Cayley map carries the closed unit
disc onto the closed right half-plane, the pulled-back derivative is a quotient of polynomials
whose denominator has no zero on the closed disc (by the pole-location theorem above), and the
maximum-modulus principle on the unit ball does the rest. -/
theorem imagAxisToHalfPlane_of_nonneg (n k : ℕ) (hk : k = 1 ∨ k = 2) {M : ℝ} (hM : 0 ≤ M) :
    ImagAxisToHalfPlane n k M := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
  have hnk : 1 ≤ n + k := by omega
  intro hax z hz
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖padeDerivDisc n k w‖ ≤ M := by
    intro w hwf
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hwf
    have hw1 : ‖w‖ = 1 := by simpa using Metric.mem_sphere.mp hwf
    by_cases hwe : w = 1
    · subst hwe
      unfold padeDerivDisc
      rw [eval_mobiusP_one, padeDerivNum_coeff_top n k hk1]
      simpa using hM
    · rw [padeDerivDisc_eq_deriv n k hk1 hk2 hnk (le_of_eq hw1) hwe,
        eq_I_mul_im_of_re_eq_zero (cayley_re_eq_zero w hw1)]
      exact hax (cayley w).im
  have hmem : cayleyInv z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using (cayleyInv_norm_lt_one hz).le
  have hval : padeDerivDisc n k (cayleyInv z) = deriv (padeRatio n (n + k)) z := by
    rw [padeDerivDisc_eq_deriv n k hk1 hk2 hnk
      (cayleyInv_norm_lt_one hz).le (by
        intro h
        have := cayleyInv_norm_lt_one hz
        rw [h] at this
        simp at this), cayley_cayleyInv hz]
  rw [← hval]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (padeDerivDisc_diffContOnCl n k hk2 hnk) hfront hmem

/-- **`ImagAxisToHalfPlane n k (3/2)` holds for `k = 1` and `k = 2`.** -/
theorem imagAxisToHalfPlane_three_halves (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    ImagAxisToHalfPlane n k (3 / 2) :=
  imagAxisToHalfPlane_of_nonneg n k hk (by norm_num)

/-- **The unconditional half-plane derivative bound.** -/
theorem abs_deriv_padeRatio_halfplane_le_uncond (n k : ℕ) (hk : k = 1 ∨ k = 2) {z : ℂ}
    (hz : 0 < z.re) : ‖deriv (padeRatio n (n + k)) z‖ ≤ 3 / 2 :=
  abs_deriv_padeRatio_halfplane_le n k hk (imagAxisToHalfPlane_three_halves n k hk) hz

end SubdiagonalPadeBesov
