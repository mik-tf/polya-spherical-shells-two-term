---
title: "How Much Room Under Polya's Ceiling? Uniform Two-Term Bounds for Rings and Spherical Shells"
description: "A plain-language companion introduction to Explicit Uniform Two-Term Dirichlet Polya Inequalities for Spherical Shells and Aharonov-Bohm Annuli."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "How Much Room Under Polya's Ceiling?"
---

**Abstract.** This companion introduction explains the main ideas and geometric meaning of *Explicit Uniform Two-Term Dirichlet Polya Inequalities for Spherical Shells and Aharonov-Bohm Annuli*. We describe how Polya's conjecture bounds the number of resonant notes a clamped drum can play, why spherical shells of arbitrary thickness posed an explicit quantitative challenge in October 2026, and how three simple geometric ideas establish an effective uniform safety margin across every dimension and every shell thickness at once.

**Keywords.** Polya's conjecture; Dirichlet eigenvalues; spherical shells; two-term spectral inequalities; Aharonov-Bohm annuli; effective constants.

*Version 1.1, 2026-12-20. Concept DOI: https://doi.org/10.5281/zenodo.24991178. This text is licensed under CC BY 4.0.*

# Counting the notes of a hollow drum {#sec.drum-notes}

Stretch a drumhead tightly across a flat metal frame and strike it. It vibrates only at a discrete sequence of resonant pitches, mathematically encoded by the Dirichlet eigenvalues $0 < \lambda_1^D \le \lambda_2^D \le \cdots$ of the region $\Omega$. A central question in spectral geometry is simple to state: up to a given frequency cutoff $\Lambda$, how many resonant notes $N_D(\Omega, \Lambda)$ can the drum produce?

In 1911, Hermann Weyl showed that at very high frequencies, the answer depends only on the size of the drum:
$$
N_D(\Omega, \Lambda) \approx L_{0,d}\, |\Omega|\, \Lambda^{d/2},
$$
where $|\Omega|$ is the area (in 2D) or $d$-dimensional volume of the shape and $L_{0,d} = \omega_d / (2\pi)^d$ is the Weyl constant. Half a century later, George Polya [Pol61] conjectured that for a clamped drum (Dirichlet boundary conditions), Weyl's high-frequency formula is not merely an approximation -- it is a hard ceiling at **every** frequency $\Lambda \ge 0$:
$$
N_D(\Omega, \Lambda) \le L_{0,d}\, |\Omega|\, \Lambda^{d/2}.
$$
The physical intuition is straightforward: pinning the membrane to zero along its boundary forces waves to bend more sharply, raising every pitch and reducing the number of notes available below any cutoff $\Lambda$.

Weyl's second-order asymptotic law makes this boundary penalty even sharper: at high frequencies, the note count actually falls below the Weyl ceiling by an amount proportional to the boundary perimeter $|\partial\Omega|$ times $\Lambda^{(d-1)/2}$. In other words, there should be a growing **safety cushion** separating the actual eigenvalue staircase from Polya's ceiling.

# The October 2026 open question for spherical shells {#sec.open-question}

After Filonov, Levitin, Polterovich, and Sher [FLPS23] proved Polya's conjecture for Euclidean balls in 2023 and planar annuli in 2024--2026, Yutian Li [Li26a] gave a purely analytic proof in October 2026 that every concentric spherical shell
$$
A_{r,R}^d = \{x \in \mathbb{R}^d : r < |x| < R\} \qquad (0 < r < R)
$$
strictly obeys Polya's inequality in every dimension $d \ge 2$ and for every radius ratio $\rho = r/R \in (0, 1)$, and proved the same for planar annuli threaded by an arbitrary Aharonov-Bohm magnetic flux.

By stitching this strict inequality together with high-frequency two-term asymptotics, Li also noted that any single fixed shell enjoys a two-term safety margin
$$
N_D(A_{r,R}^d, \Lambda) \le L_{0,d}\, |A_{r,R}^d|\, \Lambda^{(d-1)/2}\bigl(\sqrt{\Lambda} - C_\Omega\bigr)_+
$$
for some positive number $C_\Omega > 0$. Because that argument relies on an unspecified asymptotic crossover energy and a finite check of low eigenvalues, it could not say how large $C_\Omega$ actually is, nor what happens to $C_\Omega$ when the shell becomes razor-thin ($r \to R^-$) or when the central hole shrinks to a pinhole ($r \to 0^+$). Section 7.4 of Li's paper posed finding an explicit, uniform formula for $C_\Omega$ in terms of $r$, $R$, and $d$ as an open problem.

![Left: On a planar washer-shaped drum ($\rho = 1/2$), the exact margin $\frac{|A|}{4\pi}\Lambda - N_D(\Lambda)$ between Polya's ceiling and the true Dirichlet note count stays strictly positive and well above our certified $\sqrt{\Lambda}$ safety floor at every frequency. Right: Our explicit shift $C(2, r, 1) = \frac{2/225}{1 - \rho^2}$ remains strictly positive down to a pinhole ($\rho \to 0^+$) and grows like $(1 - \rho)^{-1}$ as the ring becomes razor-thin ($\rho \to 1^-$).](figures/fig_intro_shell_gap.png)

Figure 1 captures both halves of the uniform guarantee: at fixed thickness the spectral safety margin grows steadily as $\sqrt{\Lambda}$ across all frequencies, while across shapes the shift never collapses to zero as the inner hole disappears and tracks the exact $(R - r)^{-1}$ boundary blow-up as the ring becomes thin.

# Three simple ideas that unlock every dimension at once {#sec.three-ideas}

The companion research paper solves this quantitative problem completely, with an explicit formula valid for **every** dimension $d \ge 2$, **every** radius ratio $0 < r < R$, and **every** energy $\Lambda \ge 0$:
$$
C(d, r, R) = \frac{\kappa_d}{R\bigl(1 - (r/R)^d\bigr)},
$$
where $\kappa_2^{\mathrm{dir}} = \frac{2}{225}$ for planar and magnetic annuli, $\kappa_d > \frac{1}{115}$ uniformly in every dimension $d \ge 2$, and $\kappa_d \to \frac{3\pi}{4} \approx 2.356$ as $d \to \infty$.

How does a purely hand-checkable analytic proof capture every shape from a pinhole disk to a razor-thin 50-dimensional shell without a single computer-assisted case split? Three geometric ideas do all the work:

1. **Keep the full radial drop on every quadrature cell.** In the radial phase-space formulation, counting modes reduces to comparing an integral of the inverse radial action $x(t)$ against samples at the three-quarter points $t_j = j - \frac{1}{4}$. Earlier bounds replaced the slope $w(t) = -x'(t)$ by its global minimum $w_{\min}$, throwing away the macroscopic growth of $x(t)$ as the frequency grows. By pinching the outer convex branch ($t^{1/3} w(t)$ varies by less than $9\%$ everywhere) and decomposing the inner concave branch into Choquet extreme rays (constant plus linear ramps), we keep a fixed fraction of the radial drop $\Delta_j = x(j-1) - x(j)$ on every cell. When summed across cells, the intermediate endpoints cancel identically -- telescoping straight into a macroscopic $O(K)$ surplus.
2. **A four-line pointwise stretch inequality.** To pass from cell endpoints $x(n)$ to arbitrary angular-momentum cutoffs $a$, we write the shell action $A(z)$ as a one-dimensional average of quarter-circles over radii $L \in [\mu, K]$. Comparing two radii pointwise inside that integral proves in four lines of algebra that an action ratio $\le \lambda$ forces a radial-drop ratio $\le 2\lambda^2$, converting the cell sum into the uniform tail bound $D_A(a, \alpha) > \frac{1}{450}(K - a)$.
3. **Truncate the action before lifting to higher dimensions.** Instead of summing discrete tail bounds term by term and losing the discretization slack, we clip the radial action $A(z)$ at height $\frac{1}{900}$ and feed the clipped function $B(z) = (A(z) - \frac{1}{900})_+$ directly into the angular-lifting lemma. Because $A(uK)/T$ is always at least its full-ball profile $\pi g(u)$ regardless of the hole size $\rho$, the energy factor $K^{d-1}$ pulls out cleanly in every dimension $d \ge 2$.

These three ingredients operate directly on top of the radial-reduction and angular-lifting framework of Yutian Li's October 2026 preprint [Li26a], so the uniform inequalities are conditional on that foundation. The resulting constants are effective lower bounds rather than sharp two-term Weyl constants, trading sharpness for closed-form uniformity across every shell thickness and dimension.

# What the uniform constant gives us {#sec.consequences}

An explicit formula for $C(d, r, R)$ immediately turns qualitative statements into concrete geometric guarantees:

- **Every resonant note sits measurably above Weyl's prediction.** In every dimension $d \ge 2$ and for every shell $A_{r,R}^d$, the $k$-th frequency satisfies $\sqrt{\lambda_k^D} > (k / (L_{0,d}|A_{r,R}^d|))^{1/d} + C(d, r, R)/d$ for every $k \ge 1$.
- **Punching cubical holes never loses its budget in thin shells.** When multiplying $C(d, r, R)$ by the shell volume $|A_{r,R}^d| = \omega_d R^d (1 - (r/R)^d)$, the thickness factor $1 - (r/R)^d$ cancels identically. One can punch arbitrarily placed disjoint cubical holes of total $(d-1)$-volume up to $\frac{\kappa_d \omega_d}{d^{3/2}\pi} R^{d-1}$ -- a positive threshold depending only on $d$ and the outer radius $R$, even for very thin shells.
- **Near-circular confocal elliptic rings inherit a low-frequency Polya window.** Stretching a confocal elliptic annulus $E_{\xi_1,\xi_2}$ vertically embeds it inside a circular annulus with an exact three-line area-excess identity. Our two-term circular margin absorbs that area excess across a low-frequency window $\Lambda \le \frac{16}{450^2 a_2^2 e_2^4 (1 - (b_1/b_2)^2)^2}$, which widens as the elliptic ring becomes thin while stopping short of an all-frequency theorem.

To make verification straightforward, the companion repository includes a 50-digit outward-rounded interval checker (`code/verify_all.py`) and a standalone, zero-Mathlib Lean 4 (`v4.36.0`) formalization of the 17 discrete combinatorial, polynomial, and algebraic core lemmas with zero `sorry`s, while the continuous analysis and imported lemmas of [Li26a] are proved on paper.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

Full proofs, Lean 4 source files, and 50-digit interval arithmetic verification scripts appear in the companion research paper, *Explicit Uniform Two-Term Dirichlet Polya Inequalities for Spherical Shells and Aharonov-Bohm Annuli* (`paper.md`).

# References {#sec.references .unnumbered}

- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Polya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), 129--169, doi:10.1007/s00222-023-01198-1.
- **[Li26a]** Y. Li, *Polya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, preprint, arXiv:2610.27707v1 (20 October 2026).
- **[Pol61]** G. Polya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419--433, doi:10.1112/plms/s3-11.1.419.
