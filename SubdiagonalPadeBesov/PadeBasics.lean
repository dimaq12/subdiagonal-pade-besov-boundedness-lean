/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Padé approximants of `exp(-z)`: exact algebra of the numerator and denominator

This module fixes the normalisation of the Padé numerator and denominator of `exp(-z)` and
proves the exact algebraic identities that the Besov-norm estimates of the following modules
consume.

For `p q : ℕ` put

```
P̃_{p,q}(X) = ∑_{j ≤ p} (-1)^j C(p,j) (p+q-j)! X^j,     Q̃_{p,q}(X) = P̃_{q,p}(-X),
P_{p,q}    = P̃_{p,q} / (p+q)!,                          Q_{p,q}    = Q̃_{p,q} / (p+q)!.
```

Then `P_{p,q}/Q_{p,q}` is the `(p,q)` Padé approximant of `exp(-z)`, normalised by
`P_{p,q}(0) = Q_{p,q}(0) = 1`.  Writing `r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}` for the `k`-th
subdiagonal approximant, the results proved here are:

* `padeP_eval_zero`, `padeQ_eval_zero` : `P_{p,q}(0) = Q_{p,q}(0) = 1`;
* `padeQ_eval_eq` : `Q_{p,q}(z) = P_{q,p}(-z)`;
* `padeP_coeff_top`, `padeQ_coeff_top` : the leading coefficients `(-1)^p q!/(p+q)!` and
  `p!/(p+q)!`;
* `padeTildeP_shift_q`, `padeTildeP_shift_p` : the two index-shift recurrences
  `P̃_{p,q+1} = (p+q+1) P̃_{p,q} - X P̃'_{p,q}` and
  `P̃_{p+1,q} = (p+q+1-X) P̃_{p,q} - X P̃'_{p,q}`;
* `padeP_roots_sum` : the sum of the (complex) roots of `P_{n,n+k}` is `n(n+k+1)`;
* `pade_wronskian` : the Padé–Wronskian identity
  `P'Q - PQ' + PQ = (-1)^p p! q! / ((p+q)!)^2 · X^{p+q}`;
* `imag_axis_first_subdiag`, `imag_axis_second_subdiag` : the defect identities
  `|Q_{n,n+k}(it)|^2 - |P_{n,n+k}(it)|^2 = (n!/(2n+k)!)^2 t^{2(n+k)}` for `k = 1` and `k = 2`,
  together with the resulting A-stability bounds `|r_{[n,n+k]}(it)| ≤ 1`.

## Provenance

The algebraic core of this module (the Frobenius relations for `P̃`, the Wronskian induction,
the divisibility lemma for the defect and the two subdiagonal defect identities) is carried
over, with new names and docstrings, from the author's earlier development
`semigroup-pade-schauder-lean`, files `OperatorTheoryNotes/SubdiagonalPadeWronskian.lean` and
`OperatorTheoryNotes/SubdiagonalPadeAllOrders.lean`.  The index-shift recurrences, the root
sum, the leading coefficient of the numerator and the evaluation forms are new here.
-/

namespace SubdiagonalPadeBesov

open Polynomial Complex Finset

/-! ## Definitions -/

/-- Coefficient of `X^j` in the scaled Padé numerator `P̃_{p,q}`:
`(-1)^j C(p,j) (p+q-j)!`. -/
noncomputable def padeCoeff (p q j : ℕ) : ℝ :=
  (-1) ^ j * (p.choose j) * ((p + q - j).factorial)

/-- The scaled Padé numerator `P̃_{p,q}(X) = ∑_{j ≤ p} (-1)^j C(p,j) (p+q-j)! X^j`. -/
noncomputable def padeTildeP (p q : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (p + 1), C (padeCoeff p q j) * X ^ j

/-- The scaled Padé denominator `Q̃_{p,q}(X) = P̃_{q,p}(-X)`. -/
noncomputable def padeTildeQ (p q : ℕ) : ℝ[X] := (padeTildeP q p).comp (-X)

/-- The Padé numerator in the classical normalisation `P_{p,q} = P̃_{p,q}/(p+q)!`,
so that `P_{p,q}(0) = 1`. -/
noncomputable def padeP (p q : ℕ) : ℝ[X] :=
  C ((Nat.factorial (p + q) : ℝ)⁻¹) * padeTildeP p q

/-- The Padé denominator in the classical normalisation `Q_{p,q} = Q̃_{p,q}/(p+q)!`,
so that `Q_{p,q}(0) = 1`. -/
noncomputable def padeQ (p q : ℕ) : ℝ[X] :=
  C ((Nat.factorial (p + q) : ℝ)⁻¹) * padeTildeQ p q

/-- The Padé–Wronskian constant `w_{p,q} = (-1)^p p! q! / ((p+q)!)^2`. -/
noncomputable def wronskConst (p q : ℕ) : ℝ :=
  (-1 : ℝ) ^ p * Nat.factorial p * Nat.factorial q / (Nat.factorial (p + q)) ^ 2

/-- The Padé numerator viewed as a complex polynomial. -/
noncomputable def padePC (p q : ℕ) : ℂ[X] := (padeP p q).map (algebraMap ℝ ℂ)

/-- The Padé denominator viewed as a complex polynomial. -/
noncomputable def padeQC (p q : ℕ) : ℂ[X] := (padeQ p q).map (algebraMap ℝ ℂ)

/-! ## Generic polynomial lemmas -/

/-- Coefficients of `R(-X)`. -/
theorem coeff_comp_neg_X (R : ℝ[X]) (k : ℕ) :
    (R.comp (-X)).coeff k = (-1) ^ k * R.coeff k := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => simp [add_comp, hR, hS, mul_add]
  | monomial n a =>
    have h : (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [neg_pow, C_pow, C_neg, C_1]
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, h, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; ring
    · simp

theorem natDegree_comp_neg_X_le {R : ℝ[X]} {n : ℕ} (h : R.natDegree ≤ n) :
    (R.comp (-X)).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro N hN
  rw [coeff_comp_neg_X, h N hN, mul_zero]

/-- The coefficients of `X · R'` are `k · R_k`. -/
theorem coeff_X_mul_derivative (R : ℝ[X]) (k : ℕ) :
    (X * derivative R).coeff k = (k : ℝ) * R.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- If `R(0) = 0`, `H(0) ≠ 0` and `R'H - RH'` is divisible by `X^N`, then `X^{N+1} ∣ R`. -/
theorem X_pow_succ_dvd_of_wronskian {R H T : ℝ[X]} {N : ℕ} (hH : H.coeff 0 ≠ 0)
    (hR : R.coeff 0 = 0) (hW : derivative R * H - R * derivative H = X ^ N * T) :
    X ^ (N + 1) ∣ R := by
  have key : ∀ m, m ≤ N + 1 → X ^ m ∣ R := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨S, hS⟩ := ih (by omega)
      subst hS
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [pow_zero, one_mul, zero_add, pow_one] at hR ⊢
        exact X_dvd_iff.mpr hR
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have hd : derivative (X ^ (j + 1) * S) * H - X ^ (j + 1) * S * derivative H
            = X ^ j * (C ((j : ℝ) + 1) * S * H
                + X * (derivative S * H - S * derivative H)) := by
          rw [derivative_mul, derivative_X_pow]
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
        rw [hd] at hW
        have h1 : X ^ (j + 1) ∣ X ^ j * (C ((j : ℝ) + 1) * S * H
            + X * (derivative S * H - S * derivative H)) := by
          rw [hW]; exact (pow_dvd_pow X (by omega)).mul_right T
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h1
        have h2 : X ∣ C ((j : ℝ) + 1) * S * H :=
          (dvd_add_left (dvd_mul_right X _)).mp h1
        rw [X_dvd_iff, mul_coeff_zero, mul_coeff_zero, coeff_C_zero] at h2
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        have hS0 : S.coeff 0 = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h hj
            · exact h
          · exact absurd h hH
        obtain ⟨S', rfl⟩ := X_dvd_iff.mpr hS0
        exact ⟨S', by ring⟩
  exact key (N + 1) le_rfl

/-! ## Coefficients of the Padé polynomials -/

theorem padeTildeP_coeff (p q k : ℕ) :
    (padeTildeP p q).coeff k = if k ≤ p then padeCoeff p q k else 0 := by
  unfold padeTildeP
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (p + 1)) k (fun j => padeCoeff p q j)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem padeP_coeff (p q k : ℕ) :
    (padeP p q).coeff k
      = ((Nat.factorial (p + q) : ℝ))⁻¹ * (if k ≤ p then padeCoeff p q k else 0) := by
  unfold padeP; rw [coeff_C_mul, padeTildeP_coeff]

theorem padeP_coeff_zero (p q : ℕ) : (padeP p q).coeff 0 = 1 := by
  rw [padeP_coeff, if_pos (Nat.zero_le _)]
  unfold padeCoeff
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  exact inv_mul_cancel₀ (by positivity)

/-- The reciprocity `Q_{p,q} = P_{q,p}(-X)`, which holds by construction. -/
theorem padeQ_eq_comp (p q : ℕ) : padeQ p q = (padeP q p).comp (-X) := by
  unfold padeQ padeP padeTildeQ
  rw [Polynomial.mul_comp, Polynomial.C_comp, Nat.add_comm q p]

theorem padeQ_coeff (p q k : ℕ) : (padeQ p q).coeff k = (-1) ^ k * (padeP q p).coeff k := by
  rw [padeQ_eq_comp, coeff_comp_neg_X]

theorem padeQ_coeff_zero (p q : ℕ) : (padeQ p q).coeff 0 = 1 := by
  rw [padeQ_coeff, padeP_coeff_zero]; simp

/-- **`P_{p,q}(0) = 1`.** -/
theorem padeP_eval_zero (p q : ℕ) : (padeP p q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, padeP_coeff_zero]

/-- **`Q_{p,q}(0) = 1`.** -/
theorem padeQ_eval_zero (p q : ℕ) : (padeQ p q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, padeQ_coeff_zero]

/-- **`Q_{p,q}(z) = P_{q,p}(-z)`** in evaluation form, over any commutative `ℝ`-algebra. -/
theorem padeQ_eval_eq {A : Type*} [CommRing A] [Algebra ℝ A] (p q : ℕ) (z : A) :
    aeval z (padeQ p q) = aeval (-z) (padeP q p) := by
  rw [padeQ_eq_comp, aeval_comp]
  simp

theorem padeP_natDegree_le (p q : ℕ) : (padeP p q).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [padeP_coeff, if_neg (by omega), mul_zero]

theorem padeQ_natDegree_le (p q : ℕ) : (padeQ p q).natDegree ≤ q := by
  rw [padeQ_eq_comp]; exact natDegree_comp_neg_X_le (padeP_natDegree_le q p)

/-- **Leading coefficient of the numerator**: `P_{p,q}` has `X^p`-coefficient
`(-1)^p q!/(p+q)!`. -/
theorem padeP_coeff_top (p q : ℕ) :
    (padeP p q).coeff p = (-1) ^ p * (Nat.factorial q : ℝ) / Nat.factorial (p + q) := by
  rw [padeP_coeff, if_pos le_rfl]
  unfold padeCoeff
  rw [Nat.choose_self, Nat.add_sub_cancel_left]
  push_cast
  field_simp

/-- **Leading coefficient of the denominator**: `Q_{p,q}` has `X^q`-coefficient
`p!/(p+q)!`. -/
theorem padeQ_coeff_top (p q : ℕ) :
    (padeQ p q).coeff q = (Nat.factorial p : ℝ) / Nat.factorial (p + q) := by
  rw [padeQ_coeff, padeP_coeff_top, Nat.add_comm q p]
  have h : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  linear_combination ((Nat.factorial p : ℝ) / Nat.factorial (p + q)) * h

theorem padeP_coeff_top_ne_zero (p q : ℕ) : (padeP p q).coeff p ≠ 0 := by
  rw [padeP_coeff_top]
  have h1 : (0 : ℝ) < (Nat.factorial q : ℝ) := by positivity
  have h2 : (0 : ℝ) < (Nat.factorial (p + q) : ℝ) := by positivity
  intro h
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow] at h
    field_simp at h
    linarith
  · rw [hp.neg_one_pow] at h
    field_simp at h
    linarith

theorem padeP_natDegree (p q : ℕ) : (padeP p q).natDegree = p :=
  natDegree_eq_of_le_of_coeff_ne_zero (padeP_natDegree_le p q) (padeP_coeff_top_ne_zero p q)

/-! ## The two index-shift recurrences -/

/-- **First index-shift recurrence**:
`P̃_{p,q+1} = (p+q+1) P̃_{p,q} - X P̃'_{p,q}`. -/
theorem padeTildeP_shift_q (p q : ℕ) :
    padeTildeP p (q + 1)
      = C ((p : ℝ) + q + 1) * padeTildeP p q - X * derivative (padeTildeP p q) := by
  ext k
  rw [coeff_sub, coeff_C_mul, coeff_X_mul_derivative, padeTildeP_coeff, padeTildeP_coeff]
  by_cases hk : k ≤ p
  · rw [if_pos hk, if_pos hk]
    unfold padeCoeff
    have hfac : (p + (q + 1) - k).factorial = (p + q + 1 - k) * (p + q - k).factorial := by
      have he : p + (q + 1) - k = (p + q - k) + 1 := by omega
      rw [he, Nat.factorial_succ]
      congr 1
      omega
    have hcast : ((p + q + 1 - k : ℕ) : ℝ) = (p : ℝ) + q + 1 - k := by
      have : k ≤ p + q + 1 := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [hfac]
    push_cast
    rw [hcast]
    ring
  · rw [if_neg hk, if_neg hk]; ring

theorem coeff_X_mul_padeTildeP (p q k : ℕ) :
    (X * padeTildeP p q).coeff (k + 1) = if k ≤ p then padeCoeff p q k else 0 := by
  rw [Polynomial.coeff_X_mul, padeTildeP_coeff]

/-- **Second index-shift recurrence**:
`P̃_{p+1,q} = (p+q+1-X) P̃_{p,q} - X P̃'_{p,q}`. -/
theorem padeTildeP_shift_p (p q : ℕ) :
    padeTildeP (p + 1) q
      = (C ((p : ℝ) + q + 1) - X) * padeTildeP p q - X * derivative (padeTildeP p q) := by
  ext k
  rw [sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_X_mul_derivative]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, padeTildeP_coeff, padeTildeP_coeff,
      if_pos (Nat.zero_le _), if_pos (Nat.zero_le _)]
    unfold padeCoeff
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have he : p + 1 + q = (p + q) + 1 := by omega
    rw [he, Nat.factorial_succ]
    push_cast
    ring
  | succ m =>
    rw [coeff_X_mul_padeTildeP, padeTildeP_coeff, padeTildeP_coeff]
    by_cases h1 : m + 1 ≤ p
    · rw [if_pos (by omega : m + 1 ≤ p + 1), if_pos h1, if_pos (by omega : m ≤ p)]
      unfold padeCoeff
      have hfac1 : (p + q - m).factorial = (p + q - m) * (p + q - (m + 1)).factorial := by
        have he : p + q - m = (p + q - (m + 1)) + 1 := by omega
        rw [he, Nat.factorial_succ]
      have hf2 : (p + 1 + q - (m + 1)).factorial = (p + q - m).factorial := by
        congr 1; omega
      have hpascal : ((p + 1).choose (m + 1) : ℝ) = (p.choose m : ℝ) + (p.choose (m + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ' p m
      have hcast : ((p + q - m : ℕ) : ℝ) = (p : ℝ) + q - m := by
        have : m ≤ p + q := by omega
        push_cast [Nat.cast_sub this]
        ring
      rw [hf2, hfac1, hpascal]
      push_cast [pow_succ]
      rw [hcast]
      ring
    · by_cases h2 : m ≤ p
      · have hmp : m = p := by omega
        subst hmp
        rw [if_pos (by omega : m + 1 ≤ m + 1), if_neg h1, if_pos le_rfl]
        unfold padeCoeff
        have hf : m + 1 + q - (m + 1) = q := by omega
        have hf2 : m + q - m = q := by omega
        rw [hf, hf2]
        simp only [Nat.choose_self, Nat.cast_one]
        push_cast [pow_succ]
        ring
      · rw [if_neg (by omega : ¬ m + 1 ≤ p + 1), if_neg h1, if_neg h2]
        ring

/-! ## Frobenius relations and the Padé–Wronskian identity -/

/-- Natural-number core for the derivative relation: `C(p,k+1)(k+1) = p C(p-1,k)`. -/
theorem choose_succ_mul_nat (p k : ℕ) (hp : 1 ≤ p) :
    p.choose (k + 1) * (k + 1) = p * (p - 1).choose k := by
  have h := Nat.add_one_mul_choose_eq (p - 1) k
  rw [Nat.sub_add_cancel hp] at h
  omega

/-- Natural-number core for the Frobenius mixing relation:
`C(p,k)(p+q-k) = q C(p,k) + p C(p-1,k)`. -/
theorem choose_mix_nat (p q k : ℕ) (hp : 1 ≤ p) (hk : k ≤ p) :
    p.choose k * (p + q - k) = q * p.choose k + p * (p - 1).choose k := by
  have h1 : p.choose (k + 1) * (k + 1) = p.choose k * (p - k) := Nat.choose_succ_right_eq p k
  have h2 := choose_succ_mul_nat p k hp
  have h3 : p.choose k * (p - k) = p * (p - 1).choose k := by omega
  have e : p + q - k = (p - k) + q := by omega
  rw [e, Nat.mul_add, h3]; ring

/-- Natural-number core for the Pascal relation `C(p,j+1) = C(p-1,j) + C(p-1,j+1)`. -/
theorem choose_pascal_nat (p j : ℕ) (hp : 1 ≤ p) :
    p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
  have h := Nat.choose_succ_succ' (p - 1) j
  rw [Nat.sub_add_cancel hp] at h
  exact h

/-- Derivative relation `P̃'_{p,q} = -p · P̃_{p-1,q}`, positive case. -/
theorem derivative_padeTildeP_pos (p q : ℕ) (hp : 1 ≤ p) :
    derivative (padeTildeP p q) = C (-(p : ℝ)) * padeTildeP (p - 1) q := by
  ext k
  rw [Polynomial.coeff_derivative, padeTildeP_coeff, Polynomial.coeff_C_mul, padeTildeP_coeff]
  by_cases h : k + 1 ≤ p
  · have hk : k ≤ p - 1 := by omega
    rw [if_pos h, if_pos hk]
    have hfac : (p + q - (k + 1)).factorial = ((p - 1) + q - k).factorial := by
      congr 1; omega
    have hnatR : (p.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (p : ℝ) * ((p - 1).choose k : ℝ) := by
      exact_mod_cast choose_succ_mul_nat p k hp
    unfold padeCoeff
    rw [hfac]
    push_cast [pow_succ]
    linear_combination (-((-1 : ℝ)) ^ k * (((p - 1) + q - k).factorial : ℝ)) * hnatR
  · have hk : ¬ k ≤ p - 1 := by omega
    rw [if_neg h, if_neg hk]; ring

theorem padeTildeP_zero (q : ℕ) : padeTildeP 0 q = C ((Nat.factorial q : ℝ)) := by
  simp only [padeTildeP, Finset.sum_range_one, pow_zero, mul_one, padeCoeff,
    Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.zero_add, one_mul]

/-- Derivative relation `P̃'_{p,q} = -p · P̃_{p-1,q}` for all `p`. -/
theorem derivative_padeTildeP (p q : ℕ) :
    derivative (padeTildeP p q) = C (-(p : ℝ)) * padeTildeP (p - 1) q := by
  cases p with
  | zero => rw [padeTildeP_zero q, Polynomial.derivative_C]; simp
  | succ n => exact derivative_padeTildeP_pos (n + 1) q (by omega)

/-- Frobenius mixing relation `P̃_{p,q} = q P̃_{p,q-1} + p P̃_{p-1,q}`, positive case. -/
theorem padeTildeP_mix_pos (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeTildeP p q = C (q : ℝ) * padeTildeP p (q - 1) + C (p : ℝ) * padeTildeP (p - 1) q := by
  ext k
  rw [Polynomial.coeff_add, padeTildeP_coeff, Polynomial.coeff_C_mul, padeTildeP_coeff,
    Polynomial.coeff_C_mul, padeTildeP_coeff]
  by_cases hkp : k ≤ p
  · rw [if_pos hkp, if_pos hkp]
    have hcore : padeCoeff p q k
        = (q : ℝ) * padeCoeff p (q - 1) k + (p : ℝ) * padeCoeff (p - 1) q k := by
      have hf2 : p + (q - 1) - k = p + q - 1 - k := by omega
      have hf3 : (p - 1) + q - k = p + q - 1 - k := by omega
      have hfac : (p + q - k).factorial = (p + q - k) * (p + q - 1 - k).factorial := by
        have he : p + q - k = (p + q - 1 - k) + 1 := by omega
        rw [he, Nat.factorial_succ]
      have hnatR : (p.choose k : ℝ) * ((p + q - k : ℕ) : ℝ)
          = (q : ℝ) * (p.choose k : ℝ) + (p : ℝ) * ((p - 1).choose k : ℝ) := by
        exact_mod_cast choose_mix_nat p q k hp hkp
      unfold padeCoeff
      rw [hf2, hf3, hfac]
      push_cast
      linear_combination (((-1 : ℝ)) ^ k * ((p + q - 1 - k).factorial : ℝ)) * hnatR
    by_cases hkp1 : k ≤ p - 1
    · rw [if_pos hkp1]; rw [hcore]
    · rw [if_neg hkp1]
      have hpk : k = p := by omega
      have hz : padeCoeff (p - 1) q k = 0 := by
        unfold padeCoeff
        have : (p - 1).choose k = 0 := by
          apply Nat.choose_eq_zero_of_lt; omega
        rw [this]; push_cast; ring
      rw [hcore, hz]
  · rw [if_neg hkp, if_neg hkp]
    have hk1 : ¬ k ≤ p - 1 := by omega
    rw [if_neg hk1]; ring

/-- Frobenius mixing relation `P̃_{p,q} = q P̃_{p,q-1} + p P̃_{p-1,q}` for all `p`. -/
theorem padeTildeP_mix (p q : ℕ) (hq : 1 ≤ q) :
    padeTildeP p q = C (q : ℝ) * padeTildeP p (q - 1) + C (p : ℝ) * padeTildeP (p - 1) q := by
  cases p with
  | zero =>
    rw [padeTildeP_zero q, padeTildeP_zero (q - 1)]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, ← Polynomial.C_mul]
    congr 1
    rw [← Nat.cast_mul]
    congr 1
    exact (Nat.mul_factorial_pred (by omega)).symm
  | succ n => exact padeTildeP_mix_pos (n + 1) q (by omega) hq

/-- Frobenius difference relation `P̃_{p,q-1} - P̃_{p-1,q} = -X · P̃_{p-1,q-1}`. -/
theorem padeTildeP_diff (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeTildeP p (q - 1) - padeTildeP (p - 1) q = -X * padeTildeP (p - 1) (q - 1) := by
  ext k
  rw [Polynomial.coeff_sub, padeTildeP_coeff, padeTildeP_coeff, neg_mul, Polynomial.coeff_neg]
  cases k with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, neg_zero]
    rw [if_pos (Nat.zero_le p), if_pos (by omega : 0 ≤ p - 1)]
    unfold padeCoeff
    have ha : p + (q - 1) - 0 = p + q - 1 := by omega
    have hb : (p - 1) + q - 0 = p + q - 1 := by omega
    rw [ha, hb]
    simp only [Nat.choose_zero_right, Nat.cast_one]; ring
  | succ k =>
    rw [Polynomial.coeff_X_mul, padeTildeP_coeff]
    have hcore : padeCoeff p (q - 1) (k + 1) - padeCoeff (p - 1) q (k + 1)
        = - padeCoeff (p - 1) (q - 1) k := by
      have hf1 : p + (q - 1) - (k + 1) = p + q - 2 - k := by omega
      have hf2 : (p - 1) + q - (k + 1) = p + q - 2 - k := by omega
      have hf3 : (p - 1) + (q - 1) - k = p + q - 2 - k := by omega
      have hnatR : (p.choose (k + 1) : ℝ)
          = ((p - 1).choose k : ℝ) + ((p - 1).choose (k + 1) : ℝ) := by
        exact_mod_cast choose_pascal_nat p k hp
      unfold padeCoeff
      rw [hf1, hf2, hf3]
      push_cast [pow_succ]
      linear_combination (-((-1 : ℝ)) ^ k * ((p + q - 2 - k).factorial : ℝ)) * hnatR
    by_cases h1 : k + 1 ≤ p
    · rw [if_pos h1]
      by_cases h2 : k + 1 ≤ p - 1
      · rw [if_pos h2, if_pos (by omega : k ≤ p - 1)]
        linear_combination hcore
      · rw [if_neg h2, if_pos (by omega : k ≤ p - 1)]
        have hz : padeCoeff (p - 1) q (k + 1) = 0 := by
          unfold padeCoeff
          have : (p - 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [this]; push_cast; ring
        rw [hz] at hcore; linear_combination hcore
    · rw [if_neg h1]
      have h2 : ¬ k + 1 ≤ p - 1 := by omega
      rw [if_neg h2]
      by_cases h3 : k ≤ p - 1
      · rw [if_pos h3]
        have hz : padeCoeff (p - 1) (q - 1) k = 0 := by
          unfold padeCoeff
          have : (p - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [this]; push_cast; ring
        rw [hz]; ring
      · rw [if_neg h3]; ring

/-- Derivative relation for the denominator: `Q̃'_{p,q} = q · Q̃_{p,q-1}`. -/
theorem derivative_padeTildeQ (p q : ℕ) (hq : 1 ≤ q) :
    derivative (padeTildeQ p q) = C (q : ℝ) * padeTildeQ p (q - 1) := by
  unfold padeTildeQ
  rw [Polynomial.derivative_comp, derivative_padeTildeP q p]
  simp only [Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.mul_comp,
    Polynomial.C_comp]
  simp only [map_neg]
  ring

/-- Frobenius mixing relation for the denominator. -/
theorem padeTildeQ_mix (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeTildeQ p q = C (p : ℝ) * padeTildeQ (p - 1) q + C (q : ℝ) * padeTildeQ p (q - 1) := by
  unfold padeTildeQ
  rw [padeTildeP_mix q p hp]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]

/-- Frobenius difference relation for the denominator. -/
theorem padeTildeQ_diff (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeTildeQ (p - 1) q - padeTildeQ p (q - 1) = X * padeTildeQ (p - 1) (q - 1) := by
  unfold padeTildeQ
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (padeTildeP_diff q p hq hp)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.X_comp,
    neg_neg] at h
  exact h

theorem padeTildeQ_q_zero (p : ℕ) : padeTildeQ p 0 = C ((Nat.factorial p : ℝ)) := by
  unfold padeTildeQ
  rw [padeTildeP_zero p, Polynomial.C_comp]

/-- Telescoping base identity `P̃'_{p,0} + P̃_{p,0} = (-1)^p X^p`. -/
theorem padeTildeP_telescope (p : ℕ) :
    derivative (padeTildeP p 0) + padeTildeP p 0 = C ((-1 : ℝ) ^ p) * X ^ p := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_derivative, padeTildeP_coeff, padeTildeP_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < p
  · rw [if_pos (by omega : k + 1 ≤ p), if_pos (by omega : k ≤ p), if_neg (by omega : ¬ k = p)]
    have hfac : (p - k).factorial = (p - k) * (p - 1 - k).factorial := by
      have he : p - k = (p - 1 - k) + 1 := by omega
      rw [he, Nat.factorial_succ]
    have hnatR : (p.choose (k + 1) : ℝ) * ((k : ℝ) + 1)
        = (p.choose k : ℝ) * ((p - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p k
    have ha1 : p + 0 - (k + 1) = p - 1 - k := by omega
    have ha2 : p + 0 - k = p - k := by omega
    unfold padeCoeff
    rw [ha1, ha2, hfac]
    push_cast [pow_succ]
    linear_combination (-((-1 : ℝ)) ^ k * ((p - 1 - k).factorial : ℝ)) * hnatR
  · by_cases hkp : k = p
    · subst hkp
      rw [if_neg (by omega : ¬ k + 1 ≤ k), if_pos (le_refl k), if_pos rfl]
      unfold padeCoeff
      simp only [Nat.choose_self, Nat.cast_one, Nat.add_zero, Nat.sub_self, Nat.factorial_zero]
      ring
    · rw [if_neg (by omega : ¬ k + 1 ≤ p), if_neg (by omega : ¬ k ≤ p),
        if_neg (by omega : ¬ k = p)]
      ring

/-- The scaled Wronskian object `W̃_{p,q} = P̃' Q̃ - P̃ Q̃' + P̃ Q̃`. -/
noncomputable def padeWronskianTilde (p q : ℕ) : ℝ[X] :=
  derivative (padeTildeP p q) * padeTildeQ p q
    - padeTildeP p q * derivative (padeTildeQ p q)
    + padeTildeP p q * padeTildeQ p q

theorem padeWronskianTilde_step_one (p q : ℕ) (hq : 1 ≤ q) :
    padeWronskianTilde p q
      = C (q : ℝ) * (padeTildeP p (q - 1) * padeTildeQ p q
          - padeTildeP p q * padeTildeQ p (q - 1)) := by
  unfold padeWronskianTilde
  rw [derivative_padeTildeP p q, derivative_padeTildeQ p q hq]
  simp only [map_neg]
  linear_combination (padeTildeQ p q) * (padeTildeP_mix p q hq)

theorem padeWronskianTilde_step_two (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeWronskianTilde p q = C ((p : ℝ) * (q : ℝ))
      * (padeTildeP p (q - 1) * padeTildeQ (p - 1) q
          - padeTildeP (p - 1) q * padeTildeQ p (q - 1)) := by
  rw [padeWronskianTilde_step_one p q hq, padeTildeQ_mix p q hp hq, padeTildeP_mix p q hq,
    Polynomial.C_mul]
  ring

/-- The Wronskian recurrence `W̃_{p,q} = -p · X · W̃_{p-1,q}`. -/
theorem padeWronskianTilde_rec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    padeWronskianTilde p q = C (-(p : ℝ)) * X * padeWronskianTilde (p - 1) q := by
  rw [padeWronskianTilde_step_two p q hp hq, padeWronskianTilde_step_one (p - 1) q hq,
    Polynomial.C_mul]
  simp only [map_neg]
  have hD := padeTildeP_diff p q hp hq
  have hD' := padeTildeQ_diff p q hp hq
  linear_combination (C (p : ℝ) * C (q : ℝ) * padeTildeQ (p - 1) q) * hD
    + (C (p : ℝ) * C (q : ℝ) * padeTildeP (p - 1) q) * hD'

theorem padeWronskianTilde_q_zero (p : ℕ) :
    padeWronskianTilde p 0 = C ((-1 : ℝ) ^ p * Nat.factorial p) * X ^ p := by
  unfold padeWronskianTilde
  rw [padeTildeQ_q_zero p, Polynomial.derivative_C]
  have e : derivative (padeTildeP p 0) * C ((Nat.factorial p : ℝ)) - padeTildeP p 0 * 0
      + padeTildeP p 0 * C ((Nat.factorial p : ℝ))
      = (derivative (padeTildeP p 0) + padeTildeP p 0) * C ((Nat.factorial p : ℝ)) := by ring
  rw [e, padeTildeP_telescope p, mul_right_comm, ← Polynomial.C_mul]

theorem comp_neg_X_sign_pow (q : ℕ) : (C ((-1 : ℝ) ^ q) * X ^ q).comp (-X) = X ^ q := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hn : ((-X : ℝ[X])) ^ q = C ((-1 : ℝ) ^ q) * X ^ q := by
    rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by rw [map_neg, map_one]; ring, mul_pow,
      ← Polynomial.C_pow]
  rw [hn, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, map_one]

theorem padeWronskianTilde_p_zero (q : ℕ) :
    padeWronskianTilde 0 q = C ((Nat.factorial q : ℝ)) * X ^ q := by
  unfold padeWronskianTilde
  rw [padeTildeP_zero q, Polynomial.derivative_C]
  have hQtele : padeTildeQ 0 q - derivative (padeTildeQ 0 q) = X ^ q := by
    unfold padeTildeQ
    rw [Polynomial.derivative_comp]
    simp only [Polynomial.derivative_neg, Polynomial.derivative_X, neg_one_mul, sub_neg_eq_add]
    rw [← Polynomial.add_comp, add_comm (padeTildeP q 0) (derivative (padeTildeP q 0)),
      padeTildeP_telescope q, comp_neg_X_sign_pow q]
  have e : (0 : ℝ[X]) * padeTildeQ 0 q - C ((Nat.factorial q : ℝ)) * derivative (padeTildeQ 0 q)
      + C ((Nat.factorial q : ℝ)) * padeTildeQ 0 q
      = C ((Nat.factorial q : ℝ)) * (padeTildeQ 0 q - derivative (padeTildeQ 0 q)) := by ring
  rw [e, hQtele]

/-- The Padé–Wronskian identity for the scaled polynomials, for all `p q`. -/
theorem pade_wronskian_tilde (p q : ℕ) :
    padeWronskianTilde p q
      = C ((-1 : ℝ) ^ p * Nat.factorial p * Nat.factorial q) * X ^ (p + q) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simpa [Nat.factorial_zero] using padeWronskianTilde_q_zero p
  · induction p with
    | zero => simpa [Nat.factorial_zero] using padeWronskianTilde_p_zero q
    | succ n ih =>
      rw [padeWronskianTilde_rec (n + 1) q (by omega) hq, Nat.add_sub_cancel, ih,
        mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_succ']
      congr 1
      · push_cast [Nat.factorial_succ, pow_succ]; ring_nf
      · congr 1; omega

/-- **The Padé–Wronskian identity**, for all `p q : ℕ`:
`P'_{p,q} Q_{p,q} - P_{p,q} Q'_{p,q} + P_{p,q} Q_{p,q} = (-1)^p p! q!/((p+q)!)^2 · X^{p+q}`.

Note the constant: it is `(-1)^p p! q!/((p+q)!)^2`, *not* the Padé error constant
`(-1)^{p+1} p! q!/((p+q)! (p+q+1)!)`. -/
theorem pade_wronskian (p q : ℕ) :
    derivative (padeP p q) * padeQ p q - padeP p q * derivative (padeQ p q)
      + padeP p q * padeQ p q
      = C (wronskConst p q) * X ^ (p + q) := by
  unfold padeP padeQ wronskConst
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have expand : ∀ c : ℝ, ∀ DP DQ Pp Qq : ℝ[X],
      (C c * DP) * (C c * Qq) - (C c * Pp) * (C c * DQ) + (C c * Pp) * (C c * Qq)
        = C (c * c) * (DP * Qq - Pp * DQ + Pp * Qq) := by
    intro c DP DQ Pp Qq; rw [Polynomial.C_mul]; ring
  rw [expand]
  rw [show (derivative (padeTildeP p q) * padeTildeQ p q
      - padeTildeP p q * derivative (padeTildeQ p q)
      + padeTildeP p q * padeTildeQ p q) = padeWronskianTilde p q from rfl,
    pade_wronskian_tilde p q, ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  congr 1
  ring

/-- **The Padé–Wronskian identity** in evaluation form over a commutative `ℝ`-algebra. -/
theorem pade_wronskian_aeval {A : Type*} [CommRing A] [Algebra ℝ A] (p q : ℕ) (z : A) :
    aeval z (derivative (padeP p q)) * aeval z (padeQ p q)
      - aeval z (padeP p q) * aeval z (derivative (padeQ p q))
      + aeval z (padeP p q) * aeval z (padeQ p q)
      = algebraMap ℝ A (wronskConst p q) * z ^ (p + q) := by
  have h := congrArg (fun r : ℝ[X] => aeval z r) (pade_wronskian p q)
  simpa using h

/-! ## The defect polynomial and the first two subdiagonals -/

/-- The imaginary-axis defect `F_{p,q}(X) = Q_{p,q}(X) Q_{p,q}(-X) - P_{p,q}(X) P_{p,q}(-X)`,
so that `F_{p,q}(it) = |Q_{p,q}(it)|^2 - |P_{p,q}(it)|^2` for real `t`. -/
noncomputable def padeDefect (p q : ℕ) : ℝ[X] :=
  padeQ p q * (padeQ p q).comp (-X) - padeP p q * (padeP p q).comp (-X)

theorem padeDefect_comp_neg (p q : ℕ) : (padeDefect p q).comp (-X) = padeDefect p q := by
  unfold padeDefect
  simp only [sub_comp, mul_comp, comp_neg_X_comp_neg_X]
  ring

theorem padeDefect_coeff_odd (p q j : ℕ) (hj : Odd j) : (padeDefect p q).coeff j = 0 := by
  have h := congrArg (fun r : ℝ[X] => r.coeff j) (padeDefect_comp_neg p q)
  simp only [coeff_comp_neg_X, hj.neg_one_pow] at h
  linarith

theorem padeDefect_coeff_zero (p q : ℕ) : (padeDefect p q).coeff 0 = 0 := by
  unfold padeDefect
  simp [mul_coeff_zero, coeff_comp_neg_X, padeP_coeff_zero, padeQ_coeff_zero]

/-- The Wronskian identity for `P(-X)`, `Q(-X)`. -/
theorem pade_wronskian_comp_neg (p q : ℕ) :
    derivative ((padeP p q).comp (-X)) * (padeQ p q).comp (-X)
      - (padeP p q).comp (-X) * derivative ((padeQ p q).comp (-X))
      - (padeP p q).comp (-X) * (padeQ p q).comp (-X)
      = -(C (wronskConst p q) * (-X) ^ (p + q)) := by
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (pade_wronskian p q)
  simp only [add_comp, sub_comp, mul_comp, C_comp, pow_comp, X_comp] at h
  rw [derivative_comp, derivative_comp]
  simp only [derivative_neg, derivative_X]
  linear_combination (-1 : ℝ[X]) * h

/-- Differential identity for the defect: `F'H - FH' = X^{p+q} T` with `H(X) = Q(X)Q(-X)`. -/
theorem padeDefect_wronskian (p q : ℕ) :
    derivative (padeDefect p q) * (padeQ p q * (padeQ p q).comp (-X))
      - padeDefect p q * derivative (padeQ p q * (padeQ p q).comp (-X))
      = X ^ (p + q) * (C (wronskConst p q) * ((-1) ^ (p + q) * (padeP p q * padeQ p q)
          - (padeP p q).comp (-X) * (padeQ p q).comp (-X))) := by
  have hW := pade_wronskian p q
  have hW' := pade_wronskian_comp_neg p q
  unfold padeDefect
  simp only [derivative_mul, derivative_sub]
  rw [neg_pow (X : ℝ[X])] at hW'
  linear_combination (-((padeP p q).comp (-X) * (padeQ p q).comp (-X))) * hW
    + (-(padeP p q * padeQ p q)) * hW'

/-- **Padé order of the defect**: `X^{p+q+1}` divides `Q(X)Q(-X) - P(X)P(-X)` for all `p q`. -/
theorem padeDefect_dvd (p q : ℕ) : X ^ (p + q + 1) ∣ padeDefect p q := by
  refine X_pow_succ_dvd_of_wronskian (H := padeQ p q * (padeQ p q).comp (-X)) ?_
    (padeDefect_coeff_zero p q) (padeDefect_wronskian p q)
  rw [mul_coeff_zero, coeff_comp_neg_X, padeQ_coeff_zero]; norm_num

theorem padeDefect_coeff_le (p q j : ℕ) (hj : j ≤ p + q) : (padeDefect p q).coeff j = 0 := by
  obtain ⟨S, hS⟩ := padeDefect_dvd p q
  rw [hS, coeff_X_pow_mul', if_neg (by omega)]

theorem padeDefect_natDegree_le (p q : ℕ) (h : p ≤ q) : (padeDefect p q).natDegree ≤ 2 * q := by
  unfold padeDefect
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    have := padeQ_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeQ_natDegree_le p q)
    omega
  · refine (natDegree_mul_le).trans ?_
    have := padeP_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeP_natDegree_le p q)
    omega

theorem padeDefect_coeff_gt (p q j : ℕ) (h : p ≤ q) (hj : 2 * q < j) :
    (padeDefect p q).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((padeDefect_natDegree_le p q h).trans_lt hj)

/-- Top coefficient of the defect: for `p < q`, `F_{2q} = (-1)^q (p!/(p+q)!)^2`. -/
theorem padeDefect_coeff_top (p q : ℕ) (h : p < q) :
    (padeDefect p q).coeff (2 * q) =
      (-1) ^ q * ((Nat.factorial p : ℝ) / Nat.factorial (p + q)) ^ 2 := by
  unfold padeDefect
  rw [coeff_sub, two_mul, coeff_mul_add_eq_of_natDegree_le (padeQ_natDegree_le p q)
    (natDegree_comp_neg_X_le (padeQ_natDegree_le p q)), coeff_comp_neg_X, padeQ_coeff_top]
  have hPP : (padeP p q * (padeP p q).comp (-X)).coeff (q + q) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    refine (natDegree_mul_le).trans_lt ?_
    have := padeP_natDegree_le p q
    have := natDegree_comp_neg_X_le (padeP_natDegree_le p q)
    omega
  rw [hPP]; ring

/-- **The defect on the first subdiagonal**:
`F_{n,n+1} = (-1)^{n+1} (n!/(2n+1)!)^2 X^{2n+2}`. -/
theorem padeDefect_first (n : ℕ) :
    padeDefect n (n + 1) =
      C ((-1) ^ (n + 1) * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2)
        * X ^ (2 * n + 2) := by
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, padeDefect_coeff_top n (n + 1) (by omega),
      show n + (n + 1) = 2 * n + 1 by ring]
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · exact padeDefect_coeff_le _ _ _ (by omega)
    · exact padeDefect_coeff_gt _ _ _ (by omega) (by omega)

/-- **The defect on the second subdiagonal**:
`F_{n,n+2} = (-1)^n (n!/(2n+2)!)^2 X^{2n+4}`. -/
theorem padeDefect_second (n : ℕ) :
    padeDefect n (n + 2) =
      C ((-1) ^ n * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2)
        * X ^ (2 * n + 4) := by
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, padeDefect_coeff_top n (n + 2) (by omega),
      show n + (n + 2) = 2 * n + 2 by ring, pow_add]
    norm_num
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · by_cases h3 : j = 2 * n + 3
      · subst h3; exact padeDefect_coeff_odd _ _ _ ⟨n + 1, by ring⟩
      · exact padeDefect_coeff_le _ _ _ (by omega)
    · exact padeDefect_coeff_gt _ _ _ (by omega) (by omega)

/-! ## Evaluation on the imaginary axis -/

/-- `|Q(it)|^2 - |P(it)|^2 = F(it)`. -/
theorem norm_sq_sub_eq_aeval_defect (p q : ℕ) (t : ℝ) :
    (((‖aeval (I * t) (padeQ p q)‖ ^ 2 - ‖aeval (I * t) (padeP p q)‖ ^ 2 : ℝ)) : ℂ)
      = aeval (I * t) (padeDefect p q) := by
  have hc : (starRingEnd ℂ) (I * t) = -(I * t) := by
    simp [map_mul, conj_I, conj_ofReal]
  push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj', ← aeval_conj, ← aeval_conj, hc]
  unfold padeDefect
  simp [aeval_comp]

theorem aeval_I_mul_pow_even (t : ℝ) (m : ℕ) :
    (I * (t : ℂ)) ^ (2 * m) = (-1) ^ m * ((t ^ (2 * m) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, I_sq]; push_cast; ring

/-- **Defect identity, first subdiagonal, all `n`**:
`|Q_{n,n+1}(it)|^2 - |P_{n,n+1}(it)|^2 = (n!/(2n+1)!)^2 t^{2n+2}`. -/
theorem imag_axis_first_subdiag (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeQ n (n + 1))‖ ^ 2 - ‖aeval (I * t) (padeP n (n + 1))‖ ^ 2
      = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * t ^ (2 * n + 2) := by
  apply Complex.ofReal_injective
  rw [norm_sq_sub_eq_aeval_defect, padeDefect_first]
  simp only [map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, aeval_I_mul_pow_even]
  push_cast
  have h : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (((Nat.factorial n : ℂ) / (Nat.factorial (2 * n + 1) : ℂ)) ^ 2
    * (t : ℂ) ^ (2 * (n + 1))) * h

/-- **Defect identity, second subdiagonal, all `n`**:
`|Q_{n,n+2}(it)|^2 - |P_{n,n+2}(it)|^2 = (n!/(2n+2)!)^2 t^{2n+4}`. -/
theorem imag_axis_second_subdiag (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeQ n (n + 2))‖ ^ 2 - ‖aeval (I * t) (padeP n (n + 2))‖ ^ 2
      = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * t ^ (2 * n + 4) := by
  apply Complex.ofReal_injective
  rw [norm_sq_sub_eq_aeval_defect, padeDefect_second]
  simp only [map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [show 2 * n + 4 = 2 * (n + 2) by ring, aeval_I_mul_pow_even]
  push_cast
  have h : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (((Nat.factorial n : ℂ) / (Nat.factorial (2 * n + 2) : ℂ)) ^ 2
    * (t : ℂ) ^ (2 * (n + 2))) * h

/-! ## Consequences on the imaginary axis -/

theorem ratio_norm_le_one_of {Pv Qv : ℂ} (h : ‖Pv‖ ^ 2 ≤ ‖Qv‖ ^ 2) : ‖Pv / Qv‖ ≤ 1 := by
  rw [norm_div]
  rcases eq_or_lt_of_le (norm_nonneg Qv) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem aeval_zero_padeQ (p q : ℕ) : aeval (I * ((0 : ℝ) : ℂ)) (padeQ p q) = 1 := by
  simp [aeval_def, eval₂_at_zero, padeQ_coeff_zero]

theorem padeQ_ne_zero_of_gap {p q : ℕ} {t : ℝ}
    (h : ∀ s : ℝ, s ≠ 0 → ‖aeval (I * s) (padeP p q)‖ ^ 2 < ‖aeval (I * s) (padeQ p q)‖ ^ 2) :
    aeval (I * t) (padeQ p q) ≠ 0 := by
  by_cases ht : t = 0
  · subst ht; rw [aeval_zero_padeQ]; exact one_ne_zero
  · intro h0
    have := h t ht
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ‖aeval (I * t) (padeP p q)‖]

/-- `Q_{n,n+1}` has no zeros on the imaginary axis. -/
theorem padeQ_first_ne_zero (n : ℕ) (t : ℝ) : aeval (I * t) (padeQ n (n + 1)) ≠ 0 := by
  refine padeQ_ne_zero_of_gap (fun s hs => ?_)
  have h1 := imag_axis_first_subdiag n s
  have h2 : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * s ^ (2 * n + 2) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
  linarith

/-- `Q_{n,n+2}` has no zeros on the imaginary axis. -/
theorem padeQ_second_ne_zero (n : ℕ) (t : ℝ) : aeval (I * t) (padeQ n (n + 2)) ≠ 0 := by
  refine padeQ_ne_zero_of_gap (fun s hs => ?_)
  have h1 := imag_axis_second_subdiag n s
  have h2 : 0 < ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * s ^ (2 * n + 4) := by
    apply mul_pos (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  linarith

/-- **A-stability of the first subdiagonal**: `|r_{[n,n+1]}(it)| ≤ 1` for all `n` and all real
`t`. -/
theorem first_subdiag_imag_axis_bound (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeP n (n + 1)) / aeval (I * t) (padeQ n (n + 1))‖ ≤ 1 := by
  apply ratio_norm_le_one_of
  have h1 := imag_axis_first_subdiag n t
  have h2 : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 1)) ^ 2 * t ^ (2 * n + 2) := by
    apply mul_nonneg (by positivity)
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
  linarith

/-- **A-stability of the second subdiagonal**: `|r_{[n,n+2]}(it)| ≤ 1` for all `n` and all real
`t`. -/
theorem second_subdiag_imag_axis_bound (n : ℕ) (t : ℝ) :
    ‖aeval (I * t) (padeP n (n + 2)) / aeval (I * t) (padeQ n (n + 2))‖ ≤ 1 := by
  apply ratio_norm_le_one_of
  have h1 := imag_axis_second_subdiag n t
  have h2 : 0 ≤ ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + 2)) ^ 2 * t ^ (2 * n + 4) := by
    apply mul_nonneg (by positivity)
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, pow_mul]; positivity
  linarith

/-! ## The sum of the roots of the numerator -/

theorem padePC_coeff (p q k : ℕ) : (padePC p q).coeff k = ((padeP p q).coeff k : ℂ) := by
  unfold padePC
  rw [coeff_map]
  rfl

theorem padePC_natDegree (p q : ℕ) : (padePC p q).natDegree = p := by
  unfold padePC
  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, padeP_natDegree]

theorem padePC_leadingCoeff (p q : ℕ) :
    (padePC p q).leadingCoeff = ((-1) ^ p * (Nat.factorial q : ℂ)) / Nat.factorial (p + q) := by
  rw [Polynomial.leadingCoeff, padePC_natDegree, padePC_coeff, padeP_coeff_top]
  push_cast
  ring

/-- **Sum of the roots of the Padé numerator.** For `P_{n,n+k}` the sum of the complex roots,
counted with multiplicity, equals `n(n+k+1)`. -/
theorem padeP_roots_sum (n k : ℕ) :
    (padePC n (n + k)).roots.sum = (n : ℂ) * ((n : ℂ) + k + 1) := by
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (padePC_natDegree 0 (0 + k))
    rw [← ha, Polynomial.roots_C]
    simp
  | succ m =>
    have hdeg : (padePC (m + 1) (m + 1 + k)).natDegree = m + 1 := padePC_natDegree _ _
    have hsplits : (padePC (m + 1) (m + 1 + k)).Splits := IsAlgClosed.splits _
    have hsum := hsplits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    have hFne : ((Nat.factorial ((m + 1) + (m + 1 + k)) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hGne : ((Nat.factorial (m + 1 + k) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsgn : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hnext : (padePC (m + 1) (m + 1 + k)).nextCoeff
        = (padePC (m + 1) (m + 1 + k)).coeff m := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg]; omega), hdeg]
      norm_num
    have hcm : (padePC (m + 1) (m + 1 + k)).coeff m
        = (-1 : ℂ) ^ m * (((m : ℂ) + 1) * ((m : ℂ) + 2 + k))
            * (Nat.factorial (m + 1 + k) : ℂ)
            / (Nat.factorial ((m + 1) + (m + 1 + k)) : ℂ) := by
      rw [padePC_coeff, padeP_coeff, if_pos (by omega : m ≤ m + 1)]
      unfold padeCoeff
      rw [show (m + 1).choose m = m + 1 from Nat.choose_succ_self_right m,
        show (m + 1) + (m + 1 + k) - m = (m + 1 + k) + 1 by omega, Nat.factorial_succ]
      have hcast : (((m + 1 + k) + 1 : ℕ) : ℂ) = (m : ℂ) + 2 + k := by push_cast; ring
      push_cast [hcast]
      field_simp
      ring
    have hlead : (padePC (m + 1) (m + 1 + k)).leadingCoeff
        = (-1 : ℂ) ^ m * (-1) * (Nat.factorial (m + 1 + k) : ℂ)
            / (Nat.factorial ((m + 1) + (m + 1 + k)) : ℂ) := by
      rw [padePC_leadingCoeff, pow_succ]
    have hleadne : (padePC (m + 1) (m + 1 + k)).leadingCoeff ≠ 0 := by
      rw [hlead]
      exact div_ne_zero (by exact mul_ne_zero (mul_ne_zero hsgn (by norm_num)) hGne) hFne
    have hS : (padePC (m + 1) (m + 1 + k)).roots.sum
        = (padePC (m + 1) (m + 1 + k)).nextCoeff
            / (-(padePC (m + 1) (m + 1 + k)).leadingCoeff) := by
      rw [hsum]
      field_simp
    rw [hS, hnext, hcm, hlead]
    field_simp
    push_cast
    ring


/-! ## Kummer's equation and the coefficients of `|P_{p,q}(it)|^2`

The numerator `y = P_{p,q}` satisfies Kummer's confluent equation
`z y'' + (z - N) y' - p y = 0` with `N = p + q`, and the mirrored polynomial
`u(z) = P_{p,q}(-z)` satisfies `z u'' - (z + N) u' + p u = 0`.  The three products
`F = y u`, `D = y' u - y u'`, `G = y' u'` are even, and the two equations give a closed
linear system for them, from which the coefficients of `F(it) = |P_{p,q}(it)|^2` satisfy an
explicit two-term recursion with strictly positive ratios. -/

/-- **Kummer's equation for the scaled numerator**: `z P̃'' + (z - N) P̃' - p P̃ = 0`,
`N = p + q`. -/
theorem padeTildeP_kummer (p q : ℕ) :
    X * derivative (derivative (padeTildeP p q))
      + (X - C ((p + q : ℕ) : ℝ)) * derivative (padeTildeP p q)
      - C ((p : ℕ) : ℝ) * padeTildeP p q = 0 := by
  cases p with
  | zero => simp [padeTildeP_zero]
  | succ m =>
    have hcast : (((m + 1 + q : ℕ)) : ℝ) = (m : ℝ) + q + 1 := by push_cast; ring
    have hs : padeTildeP (m + 1) q
        = (C (((m + 1 + q : ℕ)) : ℝ) - X) * padeTildeP m q
          - X * derivative (padeTildeP m q) := by
      rw [hcast]; exact padeTildeP_shift_p m q
    have hd : derivative (padeTildeP (m + 1) q)
        = -(C (((m + 1 : ℕ)) : ℝ)) * padeTildeP m q := by
      rw [derivative_padeTildeP, map_neg]
      norm_num
    have hd2 : derivative (derivative (padeTildeP (m + 1) q))
        = -(C (((m + 1 : ℕ)) : ℝ)) * derivative (padeTildeP m q) := by
      rw [hd, neg_mul, Polynomial.derivative_neg, Polynomial.derivative_C_mul]
      ring
    rw [hd2, hd]
    linear_combination (-(C (((m + 1 : ℕ)) : ℝ))) * hs

/-- **Kummer's equation for the normalised numerator**: `z P'' + (z - N) P' - p P = 0`. -/
theorem padeP_kummer (p q : ℕ) :
    X * derivative (derivative (padeP p q))
      + (X - C ((p + q : ℕ) : ℝ)) * derivative (padeP p q)
      - C ((p : ℕ) : ℝ) * padeP p q = 0 := by
  have h := padeTildeP_kummer p q
  unfold padeP
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  linear_combination (C ((Nat.factorial (p + q) : ℝ))⁻¹) * h

/-- The mirrored numerator `u(z) = P_{p,q}(-z)`. -/
noncomputable def padeMirror (p q : ℕ) : ℝ[X] := (padeP p q).comp (-X)

theorem derivative_padeMirror (p q : ℕ) :
    derivative (padeMirror p q) = -((derivative (padeP p q)).comp (-X)) := by
  unfold padeMirror
  rw [Polynomial.derivative_comp]
  simp

theorem derivative2_padeMirror (p q : ℕ) :
    derivative (derivative (padeMirror p q))
      = (derivative (derivative (padeP p q))).comp (-X) := by
  rw [derivative_padeMirror, Polynomial.derivative_neg, Polynomial.derivative_comp]
  simp

/-- **Kummer's equation for the mirrored numerator**: `z u'' - (z + N) u' + p u = 0`. -/
theorem padeMirror_kummer (p q : ℕ) :
    X * derivative (derivative (padeMirror p q))
      - (X + C ((p + q : ℕ) : ℝ)) * derivative (padeMirror p q)
      + C ((p : ℕ) : ℝ) * padeMirror p q = 0 := by
  have h := congrArg (fun r : ℝ[X] => r.comp (-X)) (padeP_kummer p q)
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.zero_comp] at h
  rw [derivative2_padeMirror, derivative_padeMirror]
  unfold padeMirror
  linear_combination -h

/-- `F(z) = P_{p,q}(z) P_{p,q}(-z)`, so that `F(it) = |P_{p,q}(it)|^2` for real `t`. -/
noncomputable def padeF (p q : ℕ) : ℝ[X] := padeP p q * padeMirror p q

/-- `D(z) = P'(z) P(-z) - P(z) (d/dz) P(-z)`. -/
noncomputable def padeD (p q : ℕ) : ℝ[X] :=
  derivative (padeP p q) * padeMirror p q - padeP p q * derivative (padeMirror p q)

/-- `G(z) = P'(z) (d/dz) P(-z)`. -/
noncomputable def padeG (p q : ℕ) : ℝ[X] :=
  derivative (padeP p q) * derivative (padeMirror p q)

/-- First identity of the Kummer product system: `z F'' - N F' + z D - 2 z G = 0`. -/
theorem padeFDG_one (p q : ℕ) :
    X * derivative (derivative (padeF p q)) - C ((p + q : ℕ) : ℝ) * derivative (padeF p q)
      + X * padeD p q - 2 * (X * padeG p q) = 0 := by
  have h1 := padeP_kummer p q
  have h2 := padeMirror_kummer p q
  unfold padeF padeD padeG
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub]
  linear_combination (padeMirror p q) * h1 + (padeP p q) * h2

/-- Second identity of the Kummer product system: `z D' - N D + z F' - 2 p F = 0`. -/
theorem padeFDG_two (p q : ℕ) :
    X * derivative (padeD p q) - C ((p + q : ℕ) : ℝ) * padeD p q
      + X * derivative (padeF p q) - 2 * (C ((p : ℕ) : ℝ) * padeF p q) = 0 := by
  have h1 := padeP_kummer p q
  have h2 := padeMirror_kummer p q
  unfold padeF padeD
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub]
  linear_combination (padeMirror p q) * h1 - (padeP p q) * h2

/-- Third identity of the Kummer product system: `z G' - 2 N G + p D = 0`. -/
theorem padeFDG_three (p q : ℕ) :
    X * derivative (padeG p q) - 2 * (C ((p + q : ℕ) : ℝ) * padeG p q)
      + C ((p : ℕ) : ℝ) * padeD p q = 0 := by
  have h1 := padeP_kummer p q
  have h2 := padeMirror_kummer p q
  unfold padeD padeG
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub]
  linear_combination (derivative (padeMirror p q)) * h1 + (derivative (padeP p q)) * h2

/-! ### Reading off the coefficients -/

theorem coeff_two_mul_poly (R : ℝ[X]) (j : ℕ) : ((2 : ℝ[X]) * R).coeff j = 2 * R.coeff j := by
  rw [two_mul, two_mul, Polynomial.coeff_add]

theorem coeff_derivative_derivative (R : ℝ[X]) (j : ℕ) :
    (derivative (derivative R)).coeff j
      = ((j : ℝ) + 1) * ((j : ℝ) + 2) * R.coeff (j + 1 + 1) := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  push_cast
  ring

/-- The coefficient sequence of `|R(it)|^2`: one has
`|R(it)|^2 = ∑_m absSqCoeff R m · t^{2m}` (see `normSq_aeval_I_mul_eq_sum`). -/
noncomputable def absSqCoeff (R : ℝ[X]) (m : ℕ) : ℝ :=
  (-1) ^ m * (R * R.comp (-X)).coeff (2 * m)

/-- Coefficient sequence of the auxiliary polynomial `D`. -/
noncomputable def padeDCoeff (p q m : ℕ) : ℝ := (-1) ^ m * (padeD p q).coeff (2 * m)

/-- Coefficient sequence of the auxiliary polynomial `G`. -/
noncomputable def padeGCoeff (p q m : ℕ) : ℝ := (-1) ^ m * (padeG p q).coeff (2 * m)

theorem absSqCoeff_padeP (p q m : ℕ) :
    absSqCoeff (padeP p q) m = (-1) ^ m * (padeF p q).coeff (2 * m) := by
  unfold absSqCoeff padeF padeMirror
  rfl

/-- Coefficient relation from the second identity, at index `2l`:
`(N - 2l) d_l = (2l - 2p) c_l`. -/
theorem padeFDG_coeff_two (p q l : ℕ) :
    (((p : ℝ) + q) - 2 * l) * padeDCoeff p q l
      = (2 * (l : ℝ) - 2 * p) * absSqCoeff (padeP p q) l := by
  have h := congrArg (fun r : ℝ[X] => r.coeff (2 * l)) (padeFDG_two p q)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero,
    Polynomial.coeff_C_mul, coeff_X_mul_derivative, coeff_two_mul_poly] at h
  rw [absSqCoeff_padeP]
  unfold padeDCoeff
  push_cast at h ⊢
  linear_combination (-((-1 : ℝ) ^ l)) * h

/-- Coefficient relation from the third identity, at index `2l`:
`(2N - 2l) g_l = p d_l`. -/
theorem padeFDG_coeff_three (p q l : ℕ) :
    (2 * ((p : ℝ) + q) - 2 * l) * padeGCoeff p q l = (p : ℝ) * padeDCoeff p q l := by
  have h := congrArg (fun r : ℝ[X] => r.coeff (2 * l)) (padeFDG_three p q)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero,
    Polynomial.coeff_C_mul, coeff_X_mul_derivative, coeff_two_mul_poly] at h
  unfold padeDCoeff padeGCoeff
  push_cast at h ⊢
  linear_combination (-((-1 : ℝ) ^ l)) * h

/-- Coefficient relation from the first identity, at index `2l+1`:
`(2l + 2)(N - 2l - 1) c_{l+1} = 2 g_l - d_l`. -/
theorem padeFDG_coeff_one (p q l : ℕ) :
    (2 * (l : ℝ) + 2) * (((p : ℝ) + q) - 2 * l - 1) * absSqCoeff (padeP p q) (l + 1)
      = 2 * padeGCoeff p q l - padeDCoeff p q l := by
  have h := congrArg (fun r : ℝ[X] => r.coeff (2 * l + 1)) (padeFDG_one p q)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_derivative_derivative,
    Polynomial.coeff_derivative, coeff_two_mul_poly] at h
  rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring] at h
  rw [absSqCoeff_padeP]
  unfold padeDCoeff padeGCoeff
  push_cast at h ⊢
  linear_combination (((-1 : ℝ) ^ l)) * h

/-- **The exact recursion for the coefficients of `|P_{p,q}(it)|^2`**:
`(l+1)(N-l)(N-2l)(N-2l-1) c_{l+1} = (p-l)(q-l) c_l` with `N = p + q`. -/
theorem absSqCoeff_padeP_rec (p q l : ℕ) :
    ((l : ℝ) + 1) * (((p : ℝ) + q) - l) * (((p : ℝ) + q) - 2 * l)
        * (((p : ℝ) + q) - 2 * l - 1) * absSqCoeff (padeP p q) (l + 1)
      = ((p : ℝ) - l) * ((q : ℝ) - l) * absSqCoeff (padeP p q) l := by
  have hi := padeFDG_coeff_two p q l
  have hii := padeFDG_coeff_three p q l
  have hiii := padeFDG_coeff_one p q l
  linear_combination ((((p : ℝ) + q) - 2 * l) * (((p : ℝ) + q) - l) / 2) * hiii
    + ((((p : ℝ) + q) - 2 * l) / 2) * hii - (((q : ℝ) - l) / 2) * hi

theorem absSqCoeff_padeP_zero (p q : ℕ) : absSqCoeff (padeP p q) 0 = 1 := by
  unfold absSqCoeff
  simp [Polynomial.mul_coeff_zero, coeff_comp_neg_X, padeP_coeff_zero]

/-- **Positivity of the coefficients of `|P_{p,q}(it)|^2`** for `p ≤ q`: every `c_m`,
`0 ≤ m ≤ p`, is strictly positive.  This is proved from the Kummer recursion, with no
additional hypotheses. -/
theorem absSqCoeff_padeP_pos (p q : ℕ) (hpq : p ≤ q) :
    ∀ m, m ≤ p → 0 < absSqCoeff (padeP p q) m := by
  intro m
  induction m with
  | zero => intro _; rw [absSqCoeff_padeP_zero]; norm_num
  | succ l ih =>
    intro hl
    have hprev := ih (by omega)
    have hrec := absSqCoeff_padeP_rec p q l
    have hlp : (l : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hl
    have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    have h1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((p : ℝ) + q) - l := by linarith
    have h3 : (0 : ℝ) < ((p : ℝ) + q) - 2 * l := by linarith
    have h4 : (0 : ℝ) < ((p : ℝ) + q) - 2 * l - 1 := by linarith
    have h5 : (0 : ℝ) < (p : ℝ) - l := by linarith
    have h6 : (0 : ℝ) < (q : ℝ) - l := by linarith
    have hA : (0 : ℝ) < ((l : ℝ) + 1) * (((p : ℝ) + q) - l) * (((p : ℝ) + q) - 2 * l)
        * (((p : ℝ) + q) - 2 * l - 1) :=
      mul_pos (mul_pos (mul_pos h1 h2) h3) h4
    have hB : (0 : ℝ) < ((p : ℝ) - l) * ((q : ℝ) - l) * absSqCoeff (padeP p q) l :=
      mul_pos (mul_pos h5 h6) hprev
    by_contra hcon0
    have hcon : absSqCoeff (padeP p q) (l + 1) ≤ 0 := not_lt.mp hcon0
    have hmul : (0 : ℝ) ≤ (((l : ℝ) + 1) * (((p : ℝ) + q) - l) * (((p : ℝ) + q) - 2 * l)
        * (((p : ℝ) + q) - 2 * l - 1)) * (-(absSqCoeff (padeP p q) (l + 1))) :=
      mul_nonneg hA.le (by linarith)
    nlinarith [hrec, hB, hmul]

/-- The top coefficient of `|R(it)|^2` is the square of the leading coefficient of `R`. -/
theorem absSqCoeff_top (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) :
    absSqCoeff R d = (R.coeff d) ^ 2 := by
  unfold absSqCoeff
  rw [two_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hd (natDegree_comp_neg_X_le hd),
    coeff_comp_neg_X]
  have h : ((-1 : ℝ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  linear_combination ((R.coeff d) ^ 2) * h

/-- `c_p = (q!/(p+q)!)^2 = (lead P_{p,q})^2`. -/
theorem absSqCoeff_padeP_top (p q : ℕ) :
    absSqCoeff (padeP p q) p = ((Nat.factorial q : ℝ) / Nat.factorial (p + q)) ^ 2 := by
  rw [absSqCoeff_top _ _ (padeP_natDegree_le p q), padeP_coeff_top]
  have h : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [div_pow, div_pow, mul_pow, h, one_mul]

/-- `c_q(Q) = (p!/(p+q)!)^2 = (lead Q_{p,q})^2`. -/
theorem absSqCoeff_padeQ_top (p q : ℕ) :
    absSqCoeff (padeQ p q) q = ((Nat.factorial p : ℝ) / Nat.factorial (p + q)) ^ 2 := by
  rw [absSqCoeff_top _ _ (padeQ_natDegree_le p q), padeQ_coeff_top]

/-! ### The expansion `|R(it)|^2 = ∑_m c_m t^{2m}` -/

theorem sum_range_two_mul_of_odd_eq_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (hodd : ∀ j, Odd j → f j = 0) (d : ℕ) :
    ∑ i ∈ Finset.range (2 * d), f i = ∑ m ∈ Finset.range d, f (2 * m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, hodd (2 * d + 1) ⟨d, by ring⟩]
    simp

theorem absSqPoly_comp_neg (R : ℝ[X]) : (R * R.comp (-X)).comp (-X) = R * R.comp (-X) := by
  simp only [Polynomial.mul_comp, Polynomial.comp_neg_X_comp_neg_X]
  ring

theorem absSqPoly_coeff_odd (R : ℝ[X]) (j : ℕ) (hj : Odd j) : (R * R.comp (-X)).coeff j = 0 := by
  have h := congrArg (fun r : ℝ[X] => r.coeff j) (absSqPoly_comp_neg R)
  simp only [coeff_comp_neg_X, hj.neg_one_pow] at h
  linarith

theorem absSqPoly_natDegree_le (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) :
    (R * R.comp (-X)).natDegree ≤ 2 * d := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := natDegree_comp_neg_X_le hd
  omega

theorem normSq_aeval_I_mul_eq_aeval (R : ℝ[X]) (t : ℝ) :
    ((‖aeval (I * (t : ℂ)) R‖ ^ 2 : ℝ) : ℂ) = aeval (I * (t : ℂ)) (R * R.comp (-X)) := by
  have hc : (starRingEnd ℂ) (I * (t : ℂ)) = -(I * (t : ℂ)) := by
    simp [map_mul, conj_I, conj_ofReal]
  push_cast
  rw [← Complex.mul_conj', ← aeval_conj, hc]
  simp [aeval_comp]

/-- **The expansion of `|R(it)|^2` in powers of `t^2`.** -/
theorem normSq_aeval_I_mul_eq_sum (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (t : ℝ) :
    ‖aeval (I * (t : ℂ)) R‖ ^ 2
      = ∑ m ∈ Finset.range (d + 1), absSqCoeff R m * t ^ (2 * m) := by
  have hlt : (R * R.comp (-X)).natDegree < 2 * (d + 1) := by
    have := absSqPoly_natDegree_le R d hd
    omega
  have hC := normSq_aeval_I_mul_eq_aeval R t
  rw [Polynomial.aeval_eq_sum_range' hlt] at hC
  rw [sum_range_two_mul_of_odd_eq_zero
    (fun i => (R * R.comp (-X)).coeff i • (I * (t : ℂ)) ^ i)
    (fun j hj => by rw [absSqPoly_coeff_odd R j hj, zero_smul]) (d + 1)] at hC
  apply Complex.ofReal_injective
  rw [hC]
  push_cast
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Complex.real_smul, aeval_I_mul_pow_even]
  unfold absSqCoeff
  push_cast
  ring


/-- Beyond the degree of `P_{p,q}` the coefficients of `|P_{p,q}(it)|^2` vanish. -/
theorem absSqCoeff_padeP_eq_zero_of_gt (p q m : ℕ) (hm : p < m) :
    absSqCoeff (padeP p q) m = 0 := by
  unfold absSqCoeff
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    ((absSqPoly_natDegree_le (padeP p q) p (padeP_natDegree_le p q)).trans_lt (by omega)),
    mul_zero]

/-- **All coefficients of `|P_{p,q}(it)|^2` are nonnegative** when `p ≤ q`. -/
theorem absSqCoeff_padeP_nonneg (p q m : ℕ) (hpq : p ≤ q) : 0 ≤ absSqCoeff (padeP p q) m := by
  rcases le_or_gt m p with h | h
  · exact (absSqCoeff_padeP_pos p q hpq m h).le
  · rw [absSqCoeff_padeP_eq_zero_of_gt p q m h]

end SubdiagonalPadeBesov
