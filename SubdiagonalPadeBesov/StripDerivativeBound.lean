/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SubdiagonalPadeBesov.PadeBasics

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# The derivative of the subdiagonal Padé approximant on the imaginary axis

Let `r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}` be the `k`-th subdiagonal Padé approximant of
`exp(-z)`, and write

```
|Q_{n,n+k}(it)|^2 = ∑_{m ≤ n+k} c_m t^{2m}.
```

This module proves, for `k = 1` and `k = 2` and every `n`, the uniform derivative bound

```
‖r'_{[n,n+k]}(it)‖ ≤ 3/2    for every real t,
```

with no root-location input and no unproved hypothesis.  The three ingredients are:

* the Padé–Wronskian identity of `PadeBasics`, in the form
  `r' + r = w_{n,k} z^{2n+k} / Q_{n,n+k}(z)^2`;
* the exact factorial identity `|w_{n,k}| = sqrt (c_n · c_{n+k})`, valid for every `k ≥ 1`;
* the strict positivity of the coefficients of `|P_{n,n+k}(it)|^2`, proved in `PadeBasics`
  from Kummer's equation, which gives `|Q_{n,n+k}(it)|^2 ≥ c_n t^{2n} + c_{n+k} t^{2(n+k)}`
  and then the arithmetic–geometric mean step.

On the second subdiagonal the coefficient `c_{n+1}` of `|Q_{n,n+2}(it)|^2` vanishes
identically (`absSqCoeff_padeQ_middle_eq_zero`), so the arithmetic–geometric mean step pairs
the indices `n` and `n+2`; this is exactly the pairing used here for every `k`.

Also proved: the exact ratio of consecutive coefficients of `|P_{n,n+k}(it)|^2`
(`absSqCoeff_padeP_ratio`) and the bound `c_{n-s} ≤ 16 n^2 c_{n-s+1}`
(`absSqCoeff_padeP_ratio_le`), the high-frequency input of the later decay estimate.

The transfer of the derivative bound from the imaginary axis to the open right half-plane is
*not* proved here: it needs the location of the zeros of `Q_{n,n+k}`, which is the subject of a
later module.  It is carried as the named hypothesis `ImagAxisToHalfPlane`.
-/

namespace SubdiagonalPadeBesov

open Polynomial Complex Finset

/-! ## The coefficient sequence of `|Q(it)|^2` -/

/-- The coefficients `c_m` of `|Q_{n,n+k}(it)|^2 = ∑_{m ≤ n+k} c_m t^{2m}`, as a real
sequence. -/
noncomputable def qCoeff (n k m : ℕ) : ℝ := absSqCoeff (padeQ n (n + k)) m

/-- **Expansion of `|Q_{n,n+k}(it)|^2` in powers of `t^2`.** -/
theorem qCoeff_expansion (n k : ℕ) (t : ℝ) :
    ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2
      = ∑ m ∈ Finset.range (n + k + 1), qCoeff n k m * t ^ (2 * m) :=
  normSq_aeval_I_mul_eq_sum _ (n + k) (padeQ_natDegree_le n (n + k)) t

/-- On the first subdiagonal the coefficients of `|Q(it)|^2` and `|P(it)|^2` agree below the
top index. -/
theorem absSqCoeff_padeQ_eq_padeP_first (n m : ℕ) (hm : m < n + 1) :
    absSqCoeff (padeQ n (n + 1)) m = absSqCoeff (padeP n (n + 1)) m := by
  have h := congrArg (fun r : ℝ[X] => r.coeff (2 * m)) (padeDefect_first n)
  unfold padeDefect at h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at h
  rw [if_neg (by omega : ¬ 2 * m = 2 * n + 2)] at h
  unfold absSqCoeff
  have he : (padeQ n (n + 1) * (padeQ n (n + 1)).comp (-X)).coeff (2 * m)
      = (padeP n (n + 1) * (padeP n (n + 1)).comp (-X)).coeff (2 * m) := by linarith
  rw [he]

/-- On the second subdiagonal the coefficients of `|Q(it)|^2` and `|P(it)|^2` agree below the
top index. -/
theorem absSqCoeff_padeQ_eq_padeP_second (n m : ℕ) (hm : m < n + 2) :
    absSqCoeff (padeQ n (n + 2)) m = absSqCoeff (padeP n (n + 2)) m := by
  have h := congrArg (fun r : ℝ[X] => r.coeff (2 * m)) (padeDefect_second n)
  unfold padeDefect at h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at h
  rw [if_neg (by omega : ¬ 2 * m = 2 * n + 4)] at h
  unfold absSqCoeff
  have he : (padeQ n (n + 2) * (padeQ n (n + 2)).comp (-X)).coeff (2 * m)
      = (padeP n (n + 2) * (padeP n (n + 2)).comp (-X)).coeff (2 * m) := by linarith
  rw [he]

theorem absSqCoeff_padeQ_eq_padeP (n k : ℕ) (hk : k = 1 ∨ k = 2) (m : ℕ) (hm : m < n + k) :
    absSqCoeff (padeQ n (n + k)) m = absSqCoeff (padeP n (n + k)) m := by
  rcases hk with rfl | rfl
  · exact absSqCoeff_padeQ_eq_padeP_first n m hm
  · exact absSqCoeff_padeQ_eq_padeP_second n m hm

/-- **The middle coefficient of `|Q_{n,n+2}(it)|^2` vanishes identically.**  This is why the
arithmetic–geometric mean step must pair the indices `n` and `n+2` on the second
subdiagonal. -/
theorem absSqCoeff_padeQ_middle_eq_zero (n : ℕ) : qCoeff n 2 (n + 1) = 0 := by
  unfold qCoeff
  rw [absSqCoeff_padeQ_eq_padeP_second n (n + 1) (by omega),
    absSqCoeff_padeP_eq_zero_of_gt n (n + 2) (n + 1) (by omega)]

/-- `c_n = ((n+k)!/(2n+k)!)^2`, the square of the leading coefficient of `P_{n,n+k}`. -/
theorem qCoeff_at_deg (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    qCoeff n k n = ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2 := by
  have hfac : Nat.factorial (n + (n + k)) = Nat.factorial (2 * n + k) := by congr 1; omega
  unfold qCoeff
  rw [absSqCoeff_padeQ_eq_padeP n k hk n (by omega), absSqCoeff_padeP_top, hfac]

/-- `c_{n+k} = (n!/(2n+k)!)^2`, the square of the leading coefficient of `Q_{n,n+k}`. -/
theorem qCoeff_at_top (n k : ℕ) :
    qCoeff n k (n + k) = ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2 := by
  have hfac : Nat.factorial (n + (n + k)) = Nat.factorial (2 * n + k) := by congr 1; omega
  unfold qCoeff
  rw [absSqCoeff_padeQ_top, hfac]

theorem qCoeff_nonneg (n k : ℕ) (hk : k = 1 ∨ k = 2) (m : ℕ) (hm : m ≤ n + k) :
    0 ≤ qCoeff n k m := by
  rcases Nat.lt_or_ge m (n + k) with h | h
  · unfold qCoeff
    rw [absSqCoeff_padeQ_eq_padeP n k hk m h]
    exact absSqCoeff_padeP_nonneg n (n + k) m (by omega)
  · have hm' : m = n + k := by omega
    subst hm'
    rw [qCoeff_at_top]
    positivity

/-- **Dropping all but the two extreme terms of `|Q_{n,n+k}(it)|^2`.** -/
theorem qCoeff_two_term_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (t : ℝ) :
    qCoeff n k n * t ^ (2 * n) + qCoeff n k (n + k) * t ^ (2 * (n + k))
      ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl <;> omega
  have hne : n ≠ n + k := by omega
  rw [qCoeff_expansion n k t,
    ← Finset.sum_pair (f := fun m => qCoeff n k m * t ^ (2 * m)) hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  · intro m hm _
    simp only [Finset.mem_range] at hm
    have h1 : 0 ≤ qCoeff n k m := qCoeff_nonneg n k hk m (by omega)
    have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
    exact mul_nonneg h1 h2

/-! ## The exact Wronskian–coefficient identity -/

/-- **`|w_{n,k}| = sqrt (c_n · c_{n+k})` — pure factorial algebra, valid for every `k ≥ 1`.**
Here `c_n = ((n+k)!/(2n+k)!)^2` and `c_{n+k} = (n!/(2n+k)!)^2` are the two extreme
coefficients of `|Q_{n,n+k}(it)|^2`. -/
theorem abs_wronskConst_eq_sqrt (n k : ℕ) (hk : 1 ≤ k) :
    |wronskConst n (n + k)|
      = Real.sqrt (((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2
          * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2) := by
  have hfac : Nat.factorial (n + (n + k)) = Nat.factorial (2 * n + k) := by congr 1; omega
  have hF : (0 : ℝ) < (Nat.factorial (2 * n + k) : ℝ) := by positivity
  have hval : wronskConst n (n + k)
      = (-1 : ℝ) ^ n * ((Nat.factorial n : ℝ) * Nat.factorial (n + k)
          / (Nat.factorial (2 * n + k) : ℝ) ^ 2) := by
    unfold wronskConst
    rw [hfac]
    ring
  have hnn : (0 : ℝ) ≤ (Nat.factorial n : ℝ) * Nat.factorial (n + k)
      / (Nat.factorial (2 * n + k) : ℝ) ^ 2 := by positivity
  rw [hval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn,
    show ((Nat.factorial (n + k) : ℝ) / Nat.factorial (2 * n + k)) ^ 2
        * ((Nat.factorial n : ℝ) / Nat.factorial (2 * n + k)) ^ 2
      = ((Nat.factorial n : ℝ) * Nat.factorial (n + k)
          / (Nat.factorial (2 * n + k) : ℝ) ^ 2) ^ 2 by field_simp]
  exact (Real.sqrt_sq hnn).symm

/-- The same identity written with the coefficient sequence of `|Q_{n,n+k}(it)|^2`. -/
theorem abs_wronskConst_eq_sqrt_qCoeff (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    |wronskConst n (n + k)| = Real.sqrt (qCoeff n k n * qCoeff n k (n + k)) := by
  rw [qCoeff_at_deg n k hk, qCoeff_at_top n k]
  exact abs_wronskConst_eq_sqrt n k (by rcases hk with rfl | rfl <;> omega)

/-! ## The arithmetic–geometric mean step -/

/-- Arithmetic–geometric mean inequality in the form used below: the exponent `2n+k` is the
arithmetic mean of `2n` and `2(n+k)`. -/
theorem amgm_pow (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n k : ℕ) :
    2 * Real.sqrt (a * b) * u ^ (2 * n + k) ≤ a * u ^ (2 * n) + b * u ^ (2 * (n + k)) := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have h1 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]
  have h2 : u ^ (2 * (n + k)) = (u ^ (n + k)) ^ 2 := by rw [← pow_mul, mul_comm (n + k) 2]
  have h3 : u ^ (2 * n + k) = u ^ n * u ^ (n + k) := by rw [← pow_add]; congr 1; ring
  have e1 : Real.sqrt a ^ 2 * (u ^ n) ^ 2 = a * (u ^ n) ^ 2 := by rw [hsa]
  have e2 : Real.sqrt b ^ 2 * (u ^ (n + k)) ^ 2 = b * (u ^ (n + k)) ^ 2 := by rw [hsb]
  rw [hab, h1, h2, h3]
  nlinarith [sq_nonneg (Real.sqrt a * u ^ n - Real.sqrt b * u ^ (n + k)), e1, e2]

/-- **The key lower bound** `2 |w_{n,k}| |t|^{2n+k} ≤ |Q_{n,n+k}(it)|^2`. -/
theorem two_mul_abs_wronskConst_mul_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (t : ℝ) :
    2 * |wronskConst n (n + k)| * |t| ^ (2 * n + k)
      ≤ ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 := by
  have hev : ∀ j : ℕ, t ^ (2 * j) = |t| ^ (2 * j) := by
    intro j
    rw [← abs_pow]
    refine (abs_of_nonneg ?_).symm
    rw [pow_mul]
    positivity
  have hlow := qCoeff_two_term_le n k hk t
  rw [hev n, hev (n + k)] at hlow
  rw [abs_wronskConst_eq_sqrt_qCoeff n k hk]
  exact le_trans
    (amgm_pow (qCoeff n k n) (qCoeff n k (n + k)) |t|
      (qCoeff_nonneg n k hk n (by omega)) (qCoeff_nonneg n k hk (n + k) le_rfl) n k) hlow

/-! ## The Padé approximant as a function on `ℂ`, and its derivative -/

/-- The Padé approximant `r_{p,q} = P_{p,q}/Q_{p,q}` as a function on `ℂ`. -/
noncomputable def padeRatio (p q : ℕ) : ℂ → ℂ :=
  fun z => aeval z (padeP p q) / aeval z (padeQ p q)

theorem deriv_padeRatio (p q : ℕ) (z : ℂ) (hz : aeval z (padeQ p q) ≠ 0) :
    deriv (padeRatio p q) z
      = (aeval z (derivative (padeP p q)) * aeval z (padeQ p q)
          - aeval z (padeP p q) * aeval z (derivative (padeQ p q)))
        / (aeval z (padeQ p q)) ^ 2 := by
  have hP : HasDerivAt (fun w : ℂ => aeval w (padeP p q))
      (aeval z (derivative (padeP p q))) z :=
    Polynomial.hasDerivAt_aeval (q := padeP p q) (x := z)
  have hQ : HasDerivAt (fun w : ℂ => aeval w (padeQ p q))
      (aeval z (derivative (padeQ p q))) z :=
    Polynomial.hasDerivAt_aeval (q := padeQ p q) (x := z)
  exact (hP.div hQ hz).deriv

/-- **The Wronskian form of the derivative**:
`r'_{p,q}(z) + r_{p,q}(z) = w_{p,q} z^{p+q} / Q_{p,q}(z)^2`. -/
theorem deriv_padeRatio_add (p q : ℕ) (z : ℂ) (hz : aeval z (padeQ p q) ≠ 0) :
    deriv (padeRatio p q) z + padeRatio p q z
      = (algebraMap ℝ ℂ (wronskConst p q) * z ^ (p + q)) / (aeval z (padeQ p q)) ^ 2 := by
  have hw := pade_wronskian_aeval p q z
  rw [deriv_padeRatio p q z hz]
  unfold padeRatio
  rw [div_add_div _ _ (pow_ne_zero 2 hz) hz,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hz) hz) (pow_ne_zero 2 hz)]
  linear_combination (aeval z (padeQ p q) ^ 3) * hw

/-- **The uniform derivative bound on the imaginary axis**: for `k = 1` and `k = 2`, every `n`
and every real `t`,
`‖r'_{[n,n+k]}(it)‖ ≤ 3/2`. -/
theorem abs_deriv_padeRatio_imag_axis_le (n k : ℕ) (hk : k = 1 ∨ k = 2) (t : ℝ) :
    ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ≤ 3 / 2 := by
  have hQ : aeval (I * (t : ℂ)) (padeQ n (n + k)) ≠ 0 := by
    rcases hk with rfl | rfl
    · exact padeQ_first_ne_zero n t
    · exact padeQ_second_ne_zero n t
  have hr : ‖padeRatio n (n + k) (I * (t : ℂ))‖ ≤ 1 := by
    unfold padeRatio
    rcases hk with rfl | rfl
    · exact first_subdiag_imag_axis_bound n t
    · exact second_subdiag_imag_axis_bound n t
  have hQnorm : (0 : ℝ) < ‖aeval (I * (t : ℂ)) (padeQ n (n + k))‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hQ) 2
  have hIt : ‖I * (t : ℂ)‖ = |t| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ‖(algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
      / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs, hIt, div_le_iff₀ hQnorm]
    have hb := two_mul_abs_wronskConst_mul_le n k hk t
    rw [show n + (n + k) = 2 * n + k by ring]
    linarith
  have hsplit : deriv (padeRatio n (n + k)) (I * (t : ℂ))
      = (algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
          / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2
        - padeRatio n (n + k) (I * (t : ℂ)) := by
    linear_combination deriv_padeRatio_add n (n + k) (I * (t : ℂ)) hQ
  rw [hsplit]
  calc ‖(algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
          / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2
        - padeRatio n (n + k) (I * (t : ℂ))‖
      ≤ ‖(algebraMap ℝ ℂ (wronskConst n (n + k)) * (I * (t : ℂ)) ^ (n + (n + k)))
          / (aeval (I * (t : ℂ)) (padeQ n (n + k))) ^ 2‖
        + ‖padeRatio n (n + k) (I * (t : ℂ))‖ := norm_sub_le _ _
    _ ≤ 1 / 2 + 1 := add_le_add hterm hr
    _ = 3 / 2 := by norm_num

/-! ## The ratio of consecutive coefficients of `|P_{n,n+k}(it)|^2` -/

/-- **The exact ratio of consecutive coefficients on the `k`-th subdiagonal**: for
`1 ≤ s ≤ n`,
`(n-s+1)(n+k+s)(k+2s)(k+2s-1) c_{n-s+1} = s(k+s) c_{n-s}`. -/
theorem absSqCoeff_padeP_ratio (n k s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((n : ℝ) - s + 1) * ((n : ℝ) + k + s) * ((k : ℝ) + 2 * s) * ((k : ℝ) + 2 * s - 1)
        * absSqCoeff (padeP n (n + k)) (n - s + 1)
      = (s : ℝ) * ((k : ℝ) + s) * absSqCoeff (padeP n (n + k)) (n - s) := by
  have h := absSqCoeff_padeP_rec n (n + k) (n - s)
  have hcast : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by
    push_cast [Nat.cast_sub hsn]
    ring
  rw [hcast] at h
  push_cast at h ⊢
  linear_combination h

/-- The arithmetic bound behind the high-frequency estimate: for `k ∈ {1,2}` and
`1 ≤ s ≤ n`, `(n-s+1)(n+k+s)(k+2s)(k+2s-1) ≤ 16 n^2 s(k+s)`.  (The constant `16` cannot be
replaced by `12`: at `n = 1`, `k = 2`, `s = 1` the two sides are `48` and `48`.) -/
theorem ratio_numer_le (n k s : ℕ) (hk : k = 1 ∨ k = 2) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((n : ℝ) - s + 1) * ((n : ℝ) + k + s) * ((k : ℝ) + 2 * s) * ((k : ℝ) + 2 * s - 1)
      ≤ 16 * (n : ℝ) ^ 2 * ((s : ℝ) * ((k : ℝ) + s)) := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsn' : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := le_trans hs' hsn'
  rcases hk with rfl | rfl <;> push_cast <;>
    nlinarith [hs', hsn', hn', sq_nonneg ((s : ℝ) - 1), sq_nonneg ((n : ℝ) - s),
      mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hsn'),
      mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hsn'),
      mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hn'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hsn'))
        (sub_nonneg.mpr hn')]

/-- **The high-frequency ratio bound**: for `k ∈ {1,2}` and `1 ≤ s ≤ n`,
`c_{n-s} ≤ 16 n^2 c_{n-s+1}`. -/
theorem absSqCoeff_padeP_ratio_le (n k s : ℕ) (hk : k = 1 ∨ k = 2) (hs : 1 ≤ s) (hsn : s ≤ n) :
    absSqCoeff (padeP n (n + k)) (n - s)
      ≤ 16 * (n : ℝ) ^ 2 * absSqCoeff (padeP n (n + k)) (n - s + 1) := by
  have hratio := absSqCoeff_padeP_ratio n k s hs hsn
  have hnum := ratio_numer_le n k s hk hs hsn
  have hcp : 0 < absSqCoeff (padeP n (n + k)) (n - s + 1) :=
    absSqCoeff_padeP_pos n (n + k) (by omega) _ (by omega)
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hsk : (0 : ℝ) < (s : ℝ) * ((k : ℝ) + s) := mul_pos hs0 (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hnum hcp.le
  rw [hratio] at h1
  nlinarith [h1, hsk]

/-! ## From the imaginary axis to the open right half-plane

The transfer of the bound from the imaginary axis to the open right half-plane rests on the
maximum modulus principle applied to `r'_{[n,n+k]}`, which first requires that `Q_{n,n+k}` have
no zeros in the closed right half-plane.  That zero location is not established in this module,
so the transfer itself is carried as a named hypothesis, to be discharged in a later module. -/

/-- The maximum-modulus transfer from the imaginary axis to the open right half-plane, carried
as a named hypothesis.  It is *not* proved here: it rests on the location of the zeros of
`Q_{n,n+k}`, which belongs to a later module. -/
def ImagAxisToHalfPlane (n k : ℕ) (M : ℝ) : Prop :=
  (∀ t : ℝ, ‖deriv (padeRatio n (n + k)) (I * (t : ℂ))‖ ≤ M) →
    ∀ z : ℂ, 0 < z.re → ‖deriv (padeRatio n (n + k)) z‖ ≤ M

/-- **The half-plane derivative bound, conditional on the maximum-modulus transfer.**  The
imaginary-axis hypothesis is discharged by `abs_deriv_padeRatio_imag_axis_le`; only the
transfer itself is assumed. -/
theorem abs_deriv_padeRatio_halfplane_le (n k : ℕ) (hk : k = 1 ∨ k = 2)
    (htransfer : ImagAxisToHalfPlane n k (3 / 2)) {z : ℂ} (hz : 0 < z.re) :
    ‖deriv (padeRatio n (n + k)) z‖ ≤ 3 / 2 :=
  htransfer (fun t => abs_deriv_padeRatio_imag_axis_le n k hk t) z hz

end SubdiagonalPadeBesov
