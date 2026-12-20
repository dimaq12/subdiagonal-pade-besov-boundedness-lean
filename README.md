# Uniform Besov-Algebra Bounds for the First Two Subdiagonal Padé Approximants of the Exponential

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460605.svg)](https://doi.org/10.5281/zenodo.25460605)

Paper, Lean 4 formalisation, and deterministic numerical stand by Dmitry Serikov.

## Overview

Let $r_{[n,n+k]} = P_{n,n+k}/Q_{n,n+k}$ denote the $(n,n+k)$ subdiagonal Padé approximant of $e^{-z}$ normalised by $P_{n,n+k}(0)=Q_{n,n+k}(0)=1$, and let
$$\|f\|_{\mathcal{B}} = \|f\|_{H^\infty(\mathbb{C}_+)} + \int_0^\infty \sup_{y\in\mathbb{R}} |f'(x+iy)|\,dx$$
be the norm of the analytic Besov algebra $\mathcal{B}$ on the open right half-plane $\mathbb{C}_+ = \{\operatorname{Re} z > 0\}$ introduced by Batty, Gomilko, and Tomilov (*Math. Ann.* **379** (2021), 23–93). Answering affirmatively an open question of Gomilko and Tomilov (*J. Funct. Anal.* **287** (2024), 110426; `arXiv:2403.14411v2`, remark after Lemma 2.13), we prove **unconditionally** in Lean 4 (Lean `v4.36.0`, Mathlib `v4.36.0`) that for $k \in \{1, 2\}$ and every $n \ge 1$,
$$\|r_{[n,n+k]}\|_{H^\infty(\mathbb{C}_+)} \le 1, \qquad \|r_{[n,n+k]}\|_{\mathcal{B}_0} \le \frac{267}{2}, \qquad \|r_{[n,n+k]}\|_{\mathcal{B}} \le \frac{269}{2}.$$

The proof avoids asymptotic root theory altogether and rests on two elementary algebraic mechanisms:
1. **Non-asymptotic zero and pole geometry from one skew-symmetric tridiagonal recurrence.** Rescaling the denominators along the anti-diagonal $p+q=N=2n+k$ produces monic polynomials $M_j$ obeying $z M_j = M_{j+1} - (N-2j)M_j - j(N+1-j)M_{j-1}$. Symmetrically balancing the off-diagonal weights turns this into an eigenvalue equation for $-D + S$ with $D = \operatorname{diag}(N, N-2, \dots)$ real diagonal and $S$ real skew-symmetric. Taking the real part of the quadratic form eliminates $S$ identically, proving on a single page that all zeros of $P_{n,n+k}$ satisfy $\operatorname{Re} z_j \ge k+2$, all poles of $r_{[n,n+k]}$ satisfy $\operatorname{Re} w_i < 0$ for $k \le 2$, and all zeros and poles satisfy $|z_j|, |w_i| \le 4n + 2k + 1$.
2. **Closed-form imaginary-axis positivity from Kummer's differential equation.** Differentiating $F(z)=P_{p,q}(z)P_{p,q}(-z)$ alongside $D = y'u - yu'$ and $G = y'u'$ yields a closed $3 \times 3$ linear differential system and the exact two-term recursion $(l+1)(N-l)(N-2l)(N-2l-1)c_{l+1} = (p-l)(q-l)c_l$ for the coefficients of $|P_{p,q}(it)|^2 = \sum_{m=0}^p c_m t^{2m}$, giving $c_m > 0$ for $p \le q$, the sharp ratio bound $c_{n-s} \le 16n^2 c_{n-s+1}$ for high-frequency decay, and — combined with the Padé–Wronskian geometric-mean identity $|w_{n,n+k}| = \sqrt{c_n c_{n+k}}$ — the root-free boundary derivative bound $\sup_{t\in\mathbb{R}}|r_{[n,n+k]}'(it)| \le 3/2$.

In the smaller Hille–Phillips algebra $\mathcal{L}\mathcal{M}$ of Laplace transforms of finite measures on $[0,\infty)$, we also formalise Carlson's half-line inequality and the $L^2(i\mathbb{R})$ bounds $\|r_{[n,n+k]}(i\cdot)\|_{L^2}^2 \le 36\pi n$, $\|r_{[n,n+k]}'(i\cdot)\|_{L^2}^2 \le 576\pi n$, yielding $\|g_{n,k}\|_{L^1(0,\infty)} \le \sqrt{72\pi}\,\sqrt{n} \le 16\sqrt{n}$ conditionally on an explicit five-field Fourier–Laplace Plancherel bridge (`LaplaceRepresentation`).

## Repository layout

- `paper/subdiagonal_pade_besov_boundedness.pdf` (and `.tex`, `references.bib`): 27-page manuscript.
- `SubdiagonalPadeBesov/`: 5 Lean 4 proof modules imported by `SubdiagonalPadeBesov.lean` and audited by `AxiomAudit.lean` (309 public declarations).
- `scripts/verify_subdiagonal_pade_besov.py`: deterministic arbitrary-precision (`mpmath`) and exact-rational verification script writing `scripts/subdiagonal_pade_besov_verification.json`.

## Formalised modules

| Module | Content |
|---|---|
| `PadeBasics` | Scaled and normalised Padé polynomials $\widetilde{P}_{p,q}, P_{p,q}, Q_{p,q}$, Frobenius contiguous relations, Vieta root-sum identity $\sum z_j = n(n+k+1)$, Padé–Wronskian identity $P'Q - PQ' + PQ = w_{p,q}z^{p+q}$, monomial imaginary-axis defect identity for $k \in \{1,2\}$ and A-stability $|r_{[n,n+k]}(it)| \le 1$, Kummer's differential equation for $P_{p,q}$, the $(F,D,G)$ differential system, and the exact hypergeometric recursion with strict positivity of the coefficients of $|P_{p,q}(it)|^2$ for $p \le q$. |
| `StripDerivativeBound` | Denominator coefficient sequence $c_m$ of $|Q_{n,n+k}(it)|^2$, vanishing of $c_{n+1}$ on the second subdiagonal, consecutive ratio identity and bound $c_{n-s} \le 16n^2 c_{n-s+1}$, Wronskian geometric-mean identity $|w_{n,k}| = \sqrt{c_n c_{n+k}}$, unconditional boundary derivative bound $\sup_{t\in\mathbb{R}}|r_{[n,n+k]}'(it)| \le 3/2$, and conditional strip transfer `ImagAxisToHalfPlane`. |
| `ZeroPoleEnclosure` | Anti-diagonal monic polynomials $M_j$, balanced skew-symmetric vector recurrence, real-part quadratic identity, non-asymptotic bounds $\operatorname{Re} z_j \ge k+2$, $\operatorname{Re} w_i < 0$ ($k \le 2$), $|z_j|, |w_i| \le 4n+2k+1$, and homogenised Cayley unit-disc maximum-modulus transfer discharging `ImagAxisToHalfPlane`. |
| `BesovUniformBoundedness` | Reflected Blaschke product decay on $\mathbb{C}_+$, high-frequency imaginary-axis bound $(1+t^2/n^2)|r_{[n,n+k]}(it)|^2 \le 36$, half-plane decay $|r_{[n,n+k]}(z)|^2 \le 540/\operatorname{Re} z$, Cauchy derivative bound $|r_{[n,n+k]}'(z)| \le 66(\operatorname{Re} z)^{-3/2}$, measurability and integrability of vertical suprema, and the unconditional flagship bounds `besovNorm_padeRatio_le` ($\le 269/2$) and `sup_besovNorm_subdiagonal_bounded`. |
| `HillePhillipsUpperBound` | Unconditional half-line Carlson inequality, $L^2(i\mathbb{R})$ bounds $36\pi n$ and $576\pi n$ for $r_{[n,n+k]}$ and $r_{[n,n+k]}'$, the explicit `LaplaceRepresentation` hypothesis structure, and the conditional $O(n^{1/2})$ upper bounds `hillePhillips_upper_bound_sharp` and `hillePhillips_upper_bound`. |

## Scope and limitations

- **Unconditional Besov bound vs conditional Hille–Phillips bound.** The main Besov-algebra results (`besovSupNorm_padeRatio_le_one`, `besovSeminorm_padeRatio_le`, `besovNorm_padeRatio_le`, `sup_besovNorm_subdiagonal_bounded`) are 100% unconditional. By contrast, `hillePhillips_upper_bound` takes `LaplaceRepresentation` (encoding the $L^2$ Fourier–Laplace Plancherel identities for the inverse-Laplace density $g_{n,k}$) as an explicit hypothesis, and no lower bound on $\|r_{[n,n+k]}\|_{\mathcal{L}\mathcal{M}}$ is proved.
- **Subdiagonal restriction $k \in \{1, 2\}$.** Both the monomial imaginary-axis defect identity and left-half-plane pole confinement break down for $k \ge 3$, where A-acceptability fails classically.
- **Unoptimised explicit constant.** The rigorous Besov bound $269/2 = 134.5$ favours transparent algebra over numerical tightness (quadrature indicates $\sup_{n\ge 1}\|r_{[n,n+1]}\|_{\mathcal{B}} \approx 2.30$ and $\sup_{n\ge 1}\|r_{[n,n+2]}\|_{\mathcal{B}} \approx 2.07$).

## Building and auditing

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` verifies all 309 public declarations across the 5 modules. Every declaration depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool` or `Lean.trustCompiler`, and zero custom axioms.

## Running the numerical stand

```bash
python3 scripts/verify_subdiagonal_pade_besov.py
```

Requires Python 3 with `numpy` and `mpmath` (`scipy` optional). Uses a fixed seed (`20240321`), runs single-threaded, writes `scripts/subdiagonal_pade_besov_verification.json`, and exits with code `0` when all 25 correctness checks pass.

## Licence

Apache-2.0; see `LICENSE`.
