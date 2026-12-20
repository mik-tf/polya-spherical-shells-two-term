# Explicit Uniform Two-Term Dirichlet Polya Inequalities for Spherical Shells and Aharonov-Bohm Annuli

Concept DOI: https://doi.org/10.5281/zenodo.24991178

Analytic proof of an explicit, non-asymptotic, uniform two-term Dirichlet Polya inequality for concentric spherical shells $A_{r,R}^d = \{x \in \mathbb{R}^d : r < |x| < R\}$ across every dimension $d \ge 2$ and every radius ratio $\rho = r/R \in (0, 1)$, quantifying Section 7.4 of Yutian Li's October 2026 preprint (arXiv:2610.27707) with effective (non-sharp) constants.

## Main Results

- **Theorem 1 (Quantitative Uniform Translated-Tail Estimate):** $D_A(a, \alpha) > \frac{1}{450}(K - a)$ for all $0 \le \mu < K$, all $a \in [0, K)$ with $q(a) \ge 1$, and all $\alpha \in \mathbb{R}$.
- **Theorem 2 (Uniform Two-Term Bound for Spherical Shells):** For every $d \ge 2$, all $0 < r < R$, and all $\Lambda \ge 0$,
  $$N_D(A_{r,R}^d, \Lambda) \le L_{0,d} |A_{r,R}^d| \Lambda^{(d-1)/2} \left(\sqrt{\Lambda} - \frac{\kappa_d}{R(1 - (r/R)^d)}\right)_+,$$
  with direct constant $\kappa_2^{\mathrm{dir}} = 2/225$, universal floor $\kappa_d > 1/115$ for all $d \ge 2$, asymptotic limit $\lim_{d\to\infty}\kappa_d = 3\pi/4$, exact $(R - r)^{-1}$ thin-shell scaling, positive full-ball limit $\kappa_d/R$ as $r \to 0^+$, and $C(d, r, R) < \sqrt{\lambda_1^D(A_{r,R}^d)}$.
- **Theorem 3 (Aharonov-Bohm Planar Annuli):** Uniform two-term shift $\frac{2}{225\,R(1 - (r/R)^2)}$ for arbitrary magnetic flux $\alpha \in \mathbb{R}$.
- **Corollaries 1--3:** Explicit individual eigenvalue surplus $\sqrt{\lambda_k^D} > (k / (L_{0,d}|A_{r,R}^d|))^{1/d} + C(d, r, R)/d$ for all $k \ge 1$; radius-ratio-independent cubical perforation threshold $\sum \ell_j^{d-1} < \frac{\kappa_d \omega_d}{d^{3/2}\pi} R^{d-1}$; and an explicit low-frequency Polya energy window for near-circular confocal elliptic annuli via circular-annulus embedding.

## Repository Contents

- `paper.md` / `polya-spherical-shells-two-term.pdf`: Full research manuscript.
- `intro/intro.md` / `intro/how-much-room-under-polyas-ceiling.pdf`: Plain-language companion introduction.
- `code/verify_all.py`: 50-digit outward-rounded `mpmath.iv` interval verifier (zero floating-point comparisons).
- `code/make_figures.py`: Reproducible 300-DPI publication figure generator (`figures/`).
- `results/verification_summary.json`: Outward-rounded interval verification outputs and Table 1 constants.
- `lean/`: Standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization of the 17 discrete algebraic, combinatorial, and homogenized polynomial core lemmas (`PolyaAnnuliTwoTerm` + `AxiomCheck.lean`, 0 `sorry`, 0 `native_decide`; continuous calculus and imported lemmas of arXiv:2610.27707 are proved on paper and corroborated by `code/verify_all.py`).

## Verification

```bash
python3 code/verify_all.py
cd lean && lake build && lake env lean -DwarningAsError=true AxiomCheck.lean
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Verification scripts and Lean 4 code: MIT (`LICENSE`).
