---
title: "Explicit Uniform Two-Term Dirichlet Polya Inequalities for Spherical Shells and Aharonov-Bohm Annuli"
description: "We prove an explicit, uniform two-term Dirichlet Polya inequality for concentric spherical shells in every dimension d >= 2 and radius ratio 0 < r/R < 1, quantifying Yutian Li (arXiv:2610.27707) with effective constants, Aharonov-Bohm and perforation corollaries, a low-frequency elliptic-annulus window, 50-digit interval checks, and Lean 4 algebraic-core verification."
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
header_title: "Uniform Two-Term Dirichlet Polya Bounds for Shells"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We prove an explicit, non-asymptotic, uniform two-term Dirichlet Polya inequality for concentric spherical shells $A_{r,R}^d = \{x \in \mathbb{R}^d : r < |x| < R\}$ in every dimension $d \ge 2$ and radius ratio $\rho = r/R \in (0, 1)$, quantifying Section 7.4 of Yutian Li's October 2026 preprint [Li26a]. Specifically, $N_D(A_{r,R}^d, \Lambda) \le L_{0,d} |A_{r,R}^d| \Lambda^{(d-1)/2} (\sqrt{\Lambda} - C(d,r,R))_+$ for all $\Lambda \ge 0$ with $C(d,r,R) = \kappa_d / (R(1 - (r/R)^d))$, where $\kappa_2^{\mathrm{dir}} = 2/225$, $\kappa_d > 1/115$ uniformly, and $\kappa_d \to 3\pi/4$ as $d \to \infty$. These constants are effective rather than sharp (cf. $c_{\mathrm{Weyl}}(B_1^2) = 2$), yet capture the exact $(R - r)^{-1}$ thin-shell scaling and positive ball limit $\kappa_d/R$. The proof is conditional on the spectral reduction, angular lifting, and translated-tail lemmas of [Li26a], adding outer-branch pinching, inner-branch Choquet quadrature ($D_A(a,\alpha) > \frac{1}{450}(K - a)$), a four-line pointwise stretch bound, and truncated angular lifting. Consequences include uniform Aharonov-Bohm annulus bounds, individual eigenvalue surpluses, a radius-ratio-independent cubical perforation threshold, and a low-frequency Polya window for near-circular confocal elliptic annuli. Standalone Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`) certifies 17 discrete algebraic, combinatorial, and polynomial core lemmas, while the continuous analysis and [Li26a] imports are proved on paper and corroborated by 50-digit interval arithmetic.

**Keywords.** Polya's conjecture; Dirichlet eigenvalues; spherical shells; two-term spectral inequalities; Aharonov-Bohm annuli; inverse-action quadrature; Lean 4.

*Version 1.1, 2026-12-20. Concept DOI: https://doi.org/10.5281/zenodo.24991178. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded open set with finite $d$-dimensional Lebesgue measure $|\Omega|$, and let $0 < \lambda_1^D(\Omega) \le \lambda_2^D(\Omega) \le \cdots$ be the eigenvalues of the Dirichlet Laplacian $-\Delta_\Omega^D$, repeated with multiplicity. The inclusive eigenvalue counting function is
$$
N_D(\Omega, \Lambda) := \#\{j \ge 1 : \lambda_j^D(\Omega) \le \Lambda\} \qquad (\Lambda \ge 0).
$$
Polya's conjecture [Pol61] asserts that for every bounded open set $\Omega \subset \mathbb{R}^d$ and every $\Lambda \ge 0$,
$$
N_D(\Omega, \Lambda) \le L_{0,d} \, |\Omega| \, \Lambda^{d/2}, \qquad L_{0,d} := \frac{\omega_d}{(2\pi)^d},
$$
where $\omega_d = \pi^{d/2} / \Gamma(d/2 + 1)$ is the volume of the unit ball $B_1^d \subset \mathbb{R}^d$. Equivalently, $\lambda_k^D(\Omega) \ge (k / (L_{0,d} |\Omega|))^{2/d}$ for all $k \ge 1$.

For decades, Polya's conjecture remained open even for disks and balls, until Filonov, Levitin, Polterovich, and Sher [FLPS23] proved the conjecture for Euclidean balls in all dimensions $d \ge 2$ and subsequently [FLPS26] established the Dirichlet inequality for planar circular annuli. In October 2026, Yutian Li [Li26a] gave a fully analytic proof of the strict Dirichlet Polya inequality for concentric spherical shells
$$
A_{r,R}^d := \{x \in \mathbb{R}^d : r < |x| < R\} \qquad (0 < r < R)
$$
in every dimension $d \ge 2$ and for every radius ratio $\rho := r/R \in (0, 1)$, as well as for the magnetic Aharonov-Bohm operator $H_\alpha$ on planar annuli $A_{r,R}^2$ at arbitrary magnetic flux $\alpha \in \mathbb{R}$. By combining strict Polya positivity with the two-term shell asymptotics of Guo, Jiang, Wang, and Yang [GJWY26] (and [GMWW21] for $d = 2$), Li also deduced [Li26a, Corollary 7.2] that for each fixed shell $\Omega = A_{r,R}^d$ there exists a constant $C_\Omega > 0$ such that
$$
N_D(\Omega, \Lambda) \le L_{0,d} \, |\Omega| \, \Lambda^{(d-1)/2} (\sqrt{\Lambda} - C_\Omega)_+ \qquad (\Lambda \ge 0),
$$
and used this to allow finite cubical perforations of total $(d-1)$-volume bounded by $C_\Omega |\Omega| / (d^{3/2} \pi)$ [Li26a, Corollary 7.3].

Because Corollary 7.2 of [Li26a] relies on an unspecified asymptotic energy threshold $\Lambda_0$ and a finite list of low-lying eigenvalues, its constant $C_\Omega$ is neither explicit nor uniform across radius ratios $\rho = r/R \in (0, 1)$ or dimensions $d \ge 2$. In Section 7.4 of [Li26a], Li explicitly highlighted this gap as an open problem:

> *An explicit lower bound for $C_\Omega$ in terms of $r$, $R$ and $d$ would quantify Corollary 7.2. The constant obtained here is positive, but its definition uses a finite part of the spectrum and an unspecified threshold in the two-term asymptotics. An effective bound would give an explicit correction to the individual eigenvalue inequalities and a geometric threshold for the cubical perforations in Corollary 7.3. Its dependence on the radius ratio in the thin-shell and small-hole limits is also of interest.*

An arXiv, OpenAlex, Crossref, and Zenodo search conducted on 9 December 2026 confirmed that this quantitative problem remained open, alongside recent one-term and ball/cylinder developments [GMWZ26, DS26, TW26, Li26b, Lap97].

In the present paper we quantify Section 7.4 of [Li26a] in every dimension $d \ge 2$ and for every radius ratio $\rho = r/R \in (0, 1)$ by an explicit analytic proof that uses no asymptotic threshold, no numerical eigenvalue list, and no computer-assisted domain subdivision. Because our proof structurally imports the radial spectral reduction, angular-lifting lemma, translated-tail reduction, and inner-branch estimates of Yutian Li's October 2026 preprint [Li26a] (specifically Section 2.2, Lemma 3.1, Lemma 4.1, Lemmas 5.1--5.7, Corollary 5.2, and Corollary 7.3), Theorems 1--3 and Corollaries 1--3 are conditional on [Li26a]. The constants obtained here ($1/450$, $\kappa_2^{\mathrm{dir}} = 2/225$, and $\kappa_d > 1/115$) are effective lower bounds rather than sharp Weyl boundary constants, and Corollary 3 provides a low-frequency geometric comparison window rather than an all-frequency theorem for confocal elliptic annuli.

## Main results {#sec.main-results}

Recall that after scaling the outer radius to $R = 1$, setting $K := R\sqrt{\Lambda} > 0$ and $\mu := r\sqrt{\Lambda} = \rho K$, the radial shell action on $[0, K]$ is
$$
A(z) := G_K(z) - G_\mu(z), \qquad G_L(z) := \frac{1}{\pi}\left(\sqrt{(L^2 - z^2)_+} - z \arccos\left(\min\left(\frac{z}{L}, 1\right)\right)\right),
$$
with $A(0) = T := (K - \mu)/\pi$ and $A(K) = 0$. Define the shell counting function $q(z) := \max(0, \lceil A(z) + 1/4 \rceil - 1)$ and the translated-tail deficit
$$
D_A(a, \alpha) := 2\int_a^K A(z)\,dz - \sum_{m \in \mathbb{Z}} q(a + |m + \alpha|) \qquad (a \ge 0,\; \alpha \in \mathbb{R}).
$$
Our core analytic engine upgrades Li's qualitative positivity $D_A(a, \alpha) > 0$ [Li26a, Theorem 2.1] to a uniform linear-in-$(K - a)$ lower bound.

**Theorem 1 (Quantitative uniform translated-tail estimate).** *For all $0 \le \mu < K$, every $a \in [0, K)$ with $q(a) \ge 1$, and every $\alpha \in \mathbb{R}$,*
$$
D_A(a, \alpha) > \frac{1}{450}\,(K - a).
$$

Feeding Theorem 1 into an exact truncation of the angular-lifting lemma yields our main spectral theorem in all dimensions. Define the sharp two-term Weyl boundary constant of the unit ball $B_1^d$,
$$
c_{\mathrm{Weyl}}(B_1^d) := \frac{\frac{1}{4} L_{0,d-1} |\partial B_1^d|}{L_{0,d} |B_1^d|} = \frac{\sqrt{\pi}}{2}\, d\, \frac{\Gamma(d/2 + 1)}{\Gamma((d+1)/2)},
$$
the normalized outer action $g(u) := \frac{1}{\pi}(\sqrt{1 - u^2} - u\arccos u)$ on $[0, 1]$, and for each integer $d \ge 2$ the explicit constant
$$
\kappa_d := 4\, c_{\mathrm{Weyl}}(B_1^d)\, (d - 1) \int_0^1 u^{d-2} \min\!\left(\frac{3}{4}\pi g(u),\; \frac{1}{900}\right) du.
$$

**Theorem 2 (Explicit uniform two-term Dirichlet Polya inequality for spherical shells).** *For every integer $d \ge 2$, all radii $0 < r < R$, and all $\Lambda \ge 0$,*
$$
N_D(A_{r,R}^d, \Lambda) \le L_{0,d}\, |A_{r,R}^d|\, \Lambda^{(d-1)/2} \left(\sqrt{\Lambda} - C(d, r, R)\right)_+,
$$
*with strict inequality whenever $N_D(A_{r,R}^d, \Lambda) \ge 1$, where*
$$
C(d, r, R) := \frac{\kappa_d}{R\bigl(1 - (r/R)^d\bigr)} \qquad (\text{and for } d = 2 \text{ one may take the direct constant } \kappa_2^{\mathrm{dir}} = \tfrac{2}{225}).
$$
*Moreover:*

1. *(Universal dimension-free floor.)* *For every $d \ge 2$, $\kappa_d > \frac{1}{115}$, and $\lim_{d \to \infty} \kappa_d = \frac{3\pi}{4} \approx 2.3562$.*
2. *(Thin-shell scaling.)* *As $\rho = r/R \to 1^-$, $C(d, r, R) \sim \frac{\kappa_d}{d\,(R - r)}$, matching the exact $(R - r)^{-1}$ blow-up rate of the two-term Weyl boundary constant $C_{\mathrm{Weyl}}(A_{r,R}^d) = c_{\mathrm{Weyl}}(B_1^d)(1 + \rho^{d-1})/(R(1 - \rho^d))$.*
3. *(Small-hole and ball limit.)* *As $\rho = r/R \to 0^+$, $C(d, r, R) \to \kappa_d / R > 0$; the same bound holds for the Euclidean ball $B_R^d$ ($\rho = 0$).*
4. *(Sub-ground-state margin.)* *For every $d \ge 2$ and $0 < r < R$, $C(d, r, R) < \frac{3\pi}{4(R - r)} < \sqrt{\lambda_1^D(A_{r,R}^d)}$.*

Because Theorem 1 is completely uniform in the translation $\alpha \in \mathbb{R}$, the magnetic planar annulus case follows immediately without truncation.

**Theorem 3 (Uniform two-term bound for Aharonov-Bohm planar annuli).** *Let $H_\alpha$ be the Dirichlet Aharonov-Bohm operator on $A_{r,R}^2$ with magnetic flux $\alpha \in \mathbb{R}$ [Li26a, Section 1.1]. Then for all $0 < r < R$, all $\alpha \in \mathbb{R}$, and all $\Lambda \ge 0$,*
$$
N(H_\alpha, \Lambda) \le \frac{|A_{r,R}^2|}{4\pi}\sqrt{\Lambda}\left(\sqrt{\Lambda} - \frac{2}{225\, R\bigl(1 - (r/R)^2\bigr)}\right)_+,
$$
*with strict inequality whenever $N(H_\alpha, \Lambda) \ge 1$.*

Theorem 2 immediately yields three explicit geometric and spectral corollaries.

**Corollary 1 (Explicit individual eigenvalue surplus).** *For every integer $d \ge 2$, all $0 < r < R$, and every $k \ge 1$,*
$$
\sqrt{\lambda_k^D(A_{r,R}^d)} > \left(\frac{k}{L_{0,d}\,|A_{r,R}^d|}\right)^{1/d} + \frac{C(d, r, R)}{d},
$$
*and analogously for the eigenvalues of $H_\alpha$ on $A_{r,R}^2$ with $C(2, r, R) = \frac{2}{225\,R(1 - (r/R)^2)}$.*

**Corollary 2 (Radius-ratio-independent cubical perforation threshold).** *Let $U_1, \dots, U_M \subset A_{r,R}^d$ ($d \ge 2$) be open cubes of side lengths $\ell_1, \dots, \ell_M$ with pairwise disjoint closures contained in $A_{r,R}^d$. If*
$$
\sum_{j=1}^M \ell_j^{d-1} < \frac{\kappa_d\, \omega_d}{d^{3/2}\,\pi}\, R^{d-1},
$$
*then the perforated shell $\Omega' := A_{r,R}^d \setminus \bigcup_{j=1}^M \overline{U_j}$ satisfies a strict two-term Dirichlet Polya inequality. The threshold depends only on $d$ and the outer radius $R$, and is completely independent of both the cube positions and the inner radius $r \in (0, R)$.*

**Corollary 3 (Non-asymptotic Polya spectral range for confocal elliptic annuli).** *Let $E_{\xi_1,\xi_2} \subset \mathbb{R}^2$ ($0 < \xi_1 < \xi_2$) be a confocal elliptic annulus with focal half-distance $f > 0$, outer semi-axes $a_2 = f\cosh\xi_2 > b_2 = f\sinh\xi_2$, inner semi-axes $a_1 = f\cosh\xi_1 > b_1 = f\sinh\xi_1$, and outer eccentricity $e_2 := f/a_2 = 1/\cosh\xi_2$. Then*
$$
N_D(E_{\xi_1,\xi_2}, \Lambda) < \frac{|E_{\xi_1,\xi_2}|}{4\pi}\,\Lambda \qquad \text{for all } 0 < \Lambda \le \frac{16}{450^2\, a_2^2\, e_2^4\, \bigl(1 - (b_1/b_2)^2\bigr)^2}.
$$
*In particular, Polya's inequality holds uniformly over all inner confocal holes $0 < \xi_1 < \xi_2$ throughout $0 < \Lambda \le \frac{4}{50625\, a_2^2\, e_2^4}$, and the certified energy range diverges as $(1 - (b_1/b_2)^2)^{-2} \to \infty$ in the thin-confocal-annulus limit $\xi_1 \to \xi_2^-$.*

## Overview of the method and organization {#sec.overview}

In [Li26a], positivity of $D_A(a, \alpha)$ is reduced via Lemma 4.1 to positivity of the inverse-action quadrature error
$$
Q_n := 2\int_0^n x(t)\,dt - 2\sum_{j=1}^n x(j - \tfrac{1}{4}) - n = \sum_{j=1}^n (2 E_j - 1),
$$
where $x = A^{-1}$ on $[0, T]$ (extended by $0$ on $(T, \infty)$) and $E_j := \int_{j-1}^j x(t)\,dt - x(j - \frac{1}{4})$. In [Li26a, Lemma 5.3], each regular cell is bounded below by the constant minimum slope $E_j > w_{\min}/4$ (where $w = -x'$ and $w_{\min} = \pi / \arccos\rho$), which discards the macroscopic $O(K)$ radial variation of $x(t)$.

Our proof unlocks the full $O(K)$ gain through three structural observations:

1. **Telescoping cell-drop ratios (Section 2).** On the outer branch $[0, c]$, the rescaled slope $u(t) = t^{1/3} w(t)$ varies by less than $8.92\%$ globally ($u(0^+)/u(K/\pi) = \pi/(2 \cdot 3^{1/3}) < 1.09$), yielding $E_j \ge \frac{1}{5}\Delta_j$ on every complete outer cell, where $\Delta_j := x(j-1) - x(\min(j, T))$. On the inner branch $[c, T]$, Li's Lemma 5.1 shows that $H(t) = \sqrt{T-t}\,w(t)$ is positive, increasing, and concave; by Choquet extreme-ray reduction and unimodality of the ramp derivative, every complete or terminal inner cell satisfies $E_j \ge \frac{9}{80}\Delta_j$ (exact at $l = 1$, $H(s) = s$). Splitting at the thin-shell threshold $\rho_0 = \frac{17}{20}$ handles thin shells cell-by-cell and moderate/small holes via an exact outer-surplus decomposition plus ball comparison for $0 \le \mu \le 1$, proving $Q_n \ge \frac{1}{220}(K - x(n))$ uniformly (Section 3).
2. **Pointwise stretch lemma and layer-cake remainder (Section 4).** Writing $A(z) = \frac{1}{\pi}\int_{\max(\mu,z)}^K \sqrt{1 - z^2/L^2}\,dL$ yields a four-line pointwise comparison proving that $A(z_2)/A(z_1) \le \lambda$ implies $K - z_2 \le 2\lambda^2(K - z_1)$. Combined with the positive layer-cake remainder $I_\delta = 2\int_n^{A(a)} (x(t) - a)\,dt$ dropped in [Li26a, eq. (4.3)], this converts $Q_n \ge \frac{1}{220}(K - x(n))$ into $D_A(a, \alpha) > \frac{1}{450}(K - a)$ with minimal loss.
3. **Truncated angular lifting (Section 5).** Applying Li's angular-lifting lemma directly to the decreasing truncated action $B(z) := (A(z) - \frac{1}{900})_+$ retains the entire discretization slack and isolates the exact integral $\frac{2}{(d-2)!}\int_0^K z^{d-2}\min(A(z), \frac{1}{900})\,dz$. Because $A(uK)/T$ is the tail average of an increasing function on $[\rho, 1]$, it is bounded below by its $\rho = 0$ value $\pi g(u)$ uniformly in $\rho$, factoring out $K^{d-1}$ identically.

Section 6 proves Corollaries 1, 2, and 3, and Section 7 summarizes the independent Lean 4 (v4.36.0) formalization and 50-digit interval arithmetic verification.

# Cell-Drop Quadrature Estimates {#sec.cell-bounds}

Throughout Sections 2--4 we fix $0 \le \mu < K$, write $\rho := \mu/K \in [0, 1)$, $\theta := \arccos\rho \in (0, \pi/2]$, $w_{\min} := \pi/\theta \ge 2$, $T := A(0) = (K - \mu)/\pi$, and $c := A(\mu) = K g(\rho)$ where $g(s) := \frac{1}{\pi}(\sqrt{1 - s^2} - s\arccos s)$. For $t \in (0, T)$, $x(t) := A^{-1}(t)$ is strictly decreasing with $x(0) = K$, $x(c) = \mu$, $x(T) = 0$, and $x(t) := 0$ for $t > T$. Its inverse slope $w(t) := -x'(t) > 0$ is strictly decreasing on $(0, c]$ (outer branch, where $A(z) = G_K(z)$) and strictly increasing on $[c, T)$ (inner branch, where $A(z) = G_K(z) - G_\mu(z)$), with global minimum $w(c) = w_{\min}$ [Li26a, Section 5.1].

For any integer $j \ge 1$ with $b := j - 1 < T - \frac{3}{4}$, set $l := T - b > \frac{3}{4}$, $L := \min(1, l) \in (\frac{3}{4}, 1]$, $\Delta_j := x(b) - x(b + L) = \int_0^L w(b + s)\,ds$, and $k(s) := s - \mathbf{1}_{\{s \ge 3/4\}}$. By Fubini's theorem [Li26a, eq. (5.7)],
$$
E_j := \int_{j-1}^j x(t)\,dt - x(j - \tfrac{1}{4}) = \int_0^L k(s)\,w(b + s)\,ds.
$$

The inverse action splits cleanly at the unique interface $t = c$ into a convex outer branch where $w$ decreases and a concave inner branch where $w$ increases. We analyze the outer branch, the inner branch, and the single crossing cell $k_0$ in turn, showing in each regime that $E_j$ captures a fixed fraction of the radial drop $\Delta_j$.

## Outer branch pinch and chord bound {#sec.outer-pinch}

**Lemma 2.1 (Global chord inequality).** *For all $0 \le \mu < K$ and all $t \in [0, T]$,*
$$
K - x(t) \ge \pi\, t.
$$
*Moreover, on the outer branch $[0, c]$, $K - x(t)$ is concave and satisfies $K - x(t) \ge \frac{3}{2} t\, w_{\min}$ for all $t \in [0, c]$ and $K - \mu \le \frac{\pi}{2} c\, w_{\min}$.*

*Proof.* Since $g''(s) = (\pi\sqrt{1 - s^2})^{-1} > 0$ on $[0, 1)$, $g$ is strictly convex with $g(0) = 1/\pi$ and $g(1) = 0$, so $g(s) \le \frac{1}{\pi}(1 - s)$ for all $s \in [0, 1]$. Hence $t = A(x(t)) \le G_K(x(t)) = K g(x(t)/K) \le \frac{1}{\pi}(K - x(t))$, giving $K - x(t) \ge \pi t$.

On $[0, c]$, $w = -x'$ is decreasing, so $K - x$ is concave with $K - x(0) = 0$. Therefore $(K - x(t))/t \ge (K - \mu)/c$ for all $t \in (0, c]$. Setting $\theta = \arccos\rho \in (0, \pi/2]$ gives
$$
\frac{K - \mu}{c\, w_{\min}} = \frac{(1 - \cos\theta)\theta}{\sin\theta - \theta\cos\theta}.
$$
Let $h(\theta) := 2\theta(1 - \cos\theta) - 3(\sin\theta - \theta\cos\theta) = \theta(2 + \cos\theta) - 3\sin\theta$. Then $h(0) = h'(0) = h''(0) = 0$ and $h'''(\theta) = \theta\sin\theta > 0$ on $(0, \pi/2]$, so $h(\theta) > 0$, proving $(K - \mu)/(c w_{\min}) > \frac{3}{2}$. Conversely, $\frac{K - \mu}{c w_{\min}} = \frac{\theta(1 - \cos\theta)}{\sin\theta - \theta\cos\theta} \le \frac{\pi}{2}$ because $p(\theta) := \pi(\sin\theta - \theta\cos\theta) - 2\theta(1 - \cos\theta)$ satisfies $p(0) = p(\pi/2) = 0$ and $p'(\theta) = 2\sin(\theta/2)[(\pi - 2)\theta\cos(\theta/2) - 2\sin(\theta/2)]$ changes sign once from positive to negative on $(0, \pi/2)$ (as $\theta\cot(\theta/2)$ decreases from $2$ to $\pi/2$ while $2/(\pi - 2) \approx 1.752 \in (\pi/2, 2)$). Thus $K - \mu \le \frac{\pi}{2} c w_{\min}$. $\square$

**Lemma 2.2 (Outer pinch and cell-drop bound).** *On the outer branch $(0, c]$, the function $u(t) := t^{1/3} w(t)$ is strictly decreasing and satisfies*
$$
\frac{2}{\pi^{1/3}} K^{1/3} \le u(t) \le \left(\frac{\pi^2}{3}\right)^{1/3} K^{1/3}, \qquad \frac{u(0^+)}{u(c)} \le \frac{\pi}{2\cdot 3^{1/3}} < \frac{109}{100}.
$$
*Consequently, every complete outer cell $[b, b + 1] \subset [0, c]$ ($b \in \mathbb{N}_0$) satisfies*
$$
E_{b+1} \ge \frac{1}{5}\,\Delta_{b+1}.
$$
*The same bound $E_{b+1}^K \ge \frac{1}{5}\Delta_{b+1}^K$ holds for every complete or terminal cell of the ball action $G_K$ ($\mu = 0$).*

*Proof.* Set $\phi := \arccos(x(t)/K) \in (0, \pi/2]$. Then $t = \frac{K}{\pi}(\sin\phi - \phi\cos\phi)$ and $w(t) = \pi/\phi$, so $u(t)^3 / K = \pi^2 (\sin\phi - \phi\cos\phi)/\phi^3$. Differentiating gives
$$
\frac{d}{d\phi}\left(\frac{\sin\phi - \phi\cos\phi}{\phi^3}\right) = \frac{(\phi^2 - 3)\sin\phi + 3\phi\cos\phi}{\phi^4} < 0 \qquad (\phi \in (0, \pi/2]),
$$
since the numerator vanishes at $0$ and has derivative $\phi(\phi\cos\phi - \sin\phi) < 0$. Because $\phi$ increases with $t$, $u(t)$ is strictly decreasing on $(0, c]$ with $u(0^+) = (\pi^2 K / 3)^{1/3}$ and $u(K/\pi) = 2(K/\pi)^{1/3}$, giving $u(0^+)/u(c) \le \pi/(2\cdot 3^{1/3}) = 1.089129\ldots < 109/100$.

For any complete outer cell $[b, b+1] \subset [0, c]$, since $k(s) > 0$ on $(0, 3/4)$ and $k(s) < 0$ on $(3/4, 1)$ while $u(b + s)$ is decreasing,
$$
E_{b+1} = \int_0^1 k(s)\, u(b + s)\,(b + s)^{-1/3}\,ds \ge u(b + \tfrac{3}{4}) \int_0^1 k(s)\,(b + s)^{-1/3}\,ds,
$$
while $\Delta_{b+1} \le u(0^+) \int_0^1 (b + s)^{-1/3}\,ds \le \frac{109}{100}\, u(b + \frac{3}{4}) \cdot \frac{3}{2}((b + 1)^{2/3} - b^{2/3})$.

- For $b = 0$: $\int_0^1 k(s) s^{-1/3}\,ds = \frac{3}{2}(\frac{3}{4})^{2/3} - \frac{9}{10} = 0.338222\ldots$ (cf. [Li26a, Lemma 5.3]), and $0.338222 / (\frac{3}{2}\cdot \frac{109}{100}) > 0.2068 > \frac{1}{5}$.
- For $b = 1$: since $(1 + s)^{-1/3}$ is decreasing, $\int_0^1 k(s)(1 + s)^{-1/3}\,ds \ge \frac{1}{4}(\frac{7}{4})^{-1/3}$, and $\frac{1}{4}(\frac{7}{4})^{-1/3} / (\frac{109}{100}\cdot \frac{3}{2}(2^{2/3} - 1)) > 0.2160 > \frac{1}{5}$.
- For $b \ge 2$: $\int_0^1 (b + s)^{-1/3}\,ds \le b^{-1/3}$, so the ratio is at least $\frac{1}{4}(\frac{b}{b + 3/4})^{1/3} / \frac{109}{100} \ge \frac{1}{4}(\frac{8}{11})^{1/3} / \frac{109}{100} > 0.2062 > \frac{1}{5}$.

Finally, for a terminal cell of the ball action $G_K$ ($L = K/\pi - b \in (\frac{3}{4}, 1)$), monotonicity of $u$ gives $w_K(b + s) \le u(b + \frac{3}{4})(b + s)^{-1/3}$ on $[\frac{3}{4}, L]$; extending the resulting nonpositive lower bound $-(1 - s)\,u(b + \frac{3}{4})(b + s)^{-1/3}$ from $[\frac{3}{4}, L]$ to $[\frac{3}{4}, 1]$ only decreases the integral, while $\Delta_{b+1}^K = \int_0^L w_K(b+s)\,ds \le u(0^+)\int_0^1 (b+s)^{-1/3}\,ds$. Hence $E_{b+1}^K \ge \frac{1}{5}\Delta_{b+1}^K$ holds on terminal ball cells as well. $\square$

## Inner branch Choquet extreme-ray bound {#sec.inner-choquet}

By [Li26a, Lemma 5.1], on the inner branch $[c, T]$ the normalized inverse slope $H(t) := \sqrt{T - t}\,w(t)$ extends continuously to a positive, strictly increasing, strictly concave function on $[c, T]$. For any cell $[b, b + L]$ ($L = \min(1, l)$, $l = T - b > \frac{3}{4}$) and any starting point $\tau \in [0, \frac{1}{2}]$ with $[b + \tau, b + L] \subset [c, T]$, define the constant-ray and full-ramp integrals
$$
E_{\mathrm{const}}(\tau, l) := \int_\tau^L \frac{k(s)}{\sqrt{l - s}}\,ds, \qquad \Delta_{\mathrm{const}}(\tau, l) := \int_\tau^L \frac{ds}{\sqrt{l - s}},
$$
$$
E_{\mathrm{ramp}}(\tau, l) := \int_\tau^L \frac{k(s)(s - \tau)}{\sqrt{l - s}}\,ds, \qquad \Delta_{\mathrm{ramp}}(\tau, l) := \int_\tau^L \frac{s - \tau}{\sqrt{l - s}}\,ds.
$$

**Lemma 2.3 (Choquet unimodality reduction).** *Fix $\tau \in [0, \frac{1}{2}]$, $l > \frac{3}{4}$, $L = \min(1, l)$, and $\gamma \in (0, \frac{1}{4}]$. Suppose that $E_{\mathrm{const}}(\tau, l) \ge \gamma\,\Delta_{\mathrm{const}}(\tau, l)$ and $E_{\mathrm{ramp}}(\tau, l) \ge \gamma\,\Delta_{\mathrm{ramp}}(\tau, l)$. Then for every nonnegative, increasing, concave function $H$ on $[\tau, L]$,*
$$
\int_\tau^L k(s)\,\frac{H(s)}{\sqrt{l - s}}\,ds \ge \gamma \int_\tau^L \frac{H(s)}{\sqrt{l - s}}\,ds.
$$

*Proof.* Every nonnegative, increasing, concave function $H$ on $[\tau, L]$ admits the Stieltjes representation
$$
H(s) = H(\tau) + H'(L^-)(s - \tau) + \int_{(\tau, L)} \min(s - \tau,\, r - \tau)\,d\nu(r),
$$
with $H(\tau) \ge 0$, $H'(L^-) \ge 0$, and a nonnegative Radon measure $\nu$ on $(\tau, L)$. It therefore suffices to show that $I(r) := \int_\tau^L (k(s) - \gamma)\frac{\min(s - \tau, r)}{\sqrt{l - s}}\,ds \ge 0$ for all $r \in [0, L - \tau]$. Clearly $I(0) = 0$ and $I(L - \tau) = E_{\mathrm{ramp}}(\tau, l) - \gamma\Delta_{\mathrm{ramp}}(\tau, l) \ge 0$. Differentiating gives
$$
I'(r) = \int_{\tau + r}^L \frac{k(s) - \gamma}{\sqrt{l - s}}\,ds, \qquad I''(r) = -\frac{k(\tau + r) - \gamma}{\sqrt{l - \tau - r}}.
$$
At $r = 0$, $I'(0) = E_{\mathrm{const}}(\tau, l) - \gamma\Delta_{\mathrm{const}}(\tau, l) \ge 0$. For $r \in (\frac{3}{4} - \tau, L - \tau)$, $k(\tau + r) - \gamma = \tau + r - 1 - \gamma < 0$, so $I'(r) < 0$. On $[0, \frac{3}{4} - \tau)$, $k(\tau + r) - \gamma = \tau + r - \gamma$ changes sign at most once (from negative to positive), so $I'(r)$ is at most unimodal on $[0, \frac{3}{4} - \tau)$ and hence changes sign at most once (from nonnegative to nonpositive) on $[0, L - \tau]$. Thus $I$ is unimodal on $[0, L - \tau]$, giving $I(r) \ge \min(I(0), I(L - \tau)) \ge 0$. $\square$

**Lemma 2.4 (Inner-cell exact Choquet bound).** *For every complete or terminal inner cell $[b, b + L] \subset [c, T]$ ($l = T - b > \frac{3}{4}$),*
$$
E_{b+1} \ge \frac{9}{80}\,\Delta_{b+1}.
$$

*Proof.* By Lemma 2.3 at $\tau = 0$, it suffices to show $E_{\mathrm{const}}(0, l) \ge \frac{1}{6}\Delta_{\mathrm{const}}(0, l)$ and $E_{\mathrm{ramp}}(0, l) \ge \frac{9}{80}\Delta_{\mathrm{ramp}}(0, l)$ for all $l > \frac{3}{4}$. Substituting $u = \sqrt{l - s}$ evaluates all integrals in closed algebraic form.

*Case 1: $l \in (\frac{3}{4}, 1]$ ($L = l$).* Set $x := l - \frac{3}{4} \in (0, \frac{1}{4}]$, $a := \sqrt{x + \frac{3}{4}} > 0$, $b_0 := \sqrt{x} > 0$. Direct integration gives $\Delta_{\mathrm{const}} = 2a$, $E_{\mathrm{const}} = \frac{4}{3}a^3 - 2b_0$, $\Delta_{\mathrm{ramp}} = \frac{4}{3}a^3$, and $E_{\mathrm{ramp}} = \frac{16}{15}a^5 - \frac{3}{2}b_0 - \frac{4}{3}b_0^3$.

- For the constant ray, $E_{\mathrm{const}} - \frac{1}{6}\Delta_{\mathrm{const}} = \frac{1}{3}(a(4a^2 - 1) - 6b_0) \ge 0$ is equivalent to $(x + \frac{3}{4})(4x + 2)^2 - 36x = (4x - 1)(4x^2 + 8x - 3) \ge 0$, which holds on $(0, \frac{1}{4}]$ since $4x - 1 \le 0$ and $4x^2 + 8x - 3 \le -\frac{3}{4} < 0$.
- For the full ramp, $60(E_{\mathrm{ramp}} - \frac{9}{80}\Delta_{\mathrm{ramp}}) = a^3(64a^2 - 9) - 10b_0(9 + 8b_0^2) \ge 0$ is equivalent to
  $$
  a^6(64a^2 - 9)^2 - 100x(9 + 8x)^2 = \frac{1}{64}(4x - 1)(65536x^4 + 243712x^3 + 273168x^2 + 55080x - 41067) \ge 0,
  $$
  which holds on $(0, \frac{1}{4}]$ because $4x - 1 \le 0$ and at $x = \frac{1}{4}$ the quartic factor equals $-6160 < 0$ (and all positive-degree coefficients are positive).

*Case 2: $l \ge 1$ ($L = 1$).* Set $c_0 := \sqrt{l - 1} \ge 0$, $a := \sqrt{c_0^2 + 1}$, $b_0 := \sqrt{c_0^2 + \frac{1}{4}}$.

- For the constant ray, $E_{\mathrm{const}}/\Delta_{\mathrm{const}} = \frac{1}{3}(2 - \frac{c_0}{a + c_0}) - \frac{a + c_0}{4(b_0 + c_0)} \ge \frac{1}{6}$ simplifies to $2(3a + c_0)b_0 \ge 4c_0^2 + 3$. Squaring and using $a > c_0$ gives $4(3a + c_0)^2(c_0^2 + \frac{1}{4}) - (4c_0^2 + 3)^2 \ge 4(16c_0^2 + 9)(c_0^2 + \frac{1}{4}) - (4c_0^2 + 3)^2 = 4c_0^2(12c_0^2 + 7) \ge 0$.
- For the full ramp, $120(E_{\mathrm{ramp}} - \frac{9}{80}\Delta_{\mathrm{ramp}}) = a P_1(c_0) - b_0 Q(c_0) - P_2(c_0)$, where $P_1(c_0) = 128c_0^4 + 238c_0^2 + 110$, $Q(c_0) = 160c_0^2 + 220$, and $P_2(c_0) = c_0(128c_0^4 + 142c_0^2 - 27)$. Since $a > c_0$, $a P_1 - P_2 > 0$. Writing $(a P_1 - P_2)^2 - b_0^2 Q^2 = A_0(c_0) - 2 a P_1 P_2$ with $A_0(c_0) = 32768 c_0^{10} + 113664 c_0^8 + 133384 c_0^6 + 52696 c_0^4 - 811 c_0^2$:
  - If $c_0^2 \le \frac{1}{60}$: $128 c_0^4 + 142 c_0^2 - 27 \le \frac{128}{3600} + \frac{142}{60} - 27 < -24.59 < -24$, so $P_2 \le -24 c_0$ while $a \ge 1$ and $P_1 \ge 110$, hence $-2a P_1 P_2 \ge 5280 c_0 > 811 c_0^2$ (as $811/\sqrt{60} < 105 < 5280$), giving $A_0 - 2a P_1 P_2 > 0$.
  - If $\frac{1}{60} \le c_0^2 \le u_0$ (where $u_0 \approx 0.1655 > \frac{1}{7}$ is the unique positive root of $128u^2 + 142u - 27 = 0$): $52696 c_0^4 - 811 c_0^2 \ge c_0^2(\frac{52696}{60} - 811) > 67 c_0^2 > 0$ (and all higher coefficients of $A_0$ are positive), so $A_0(c_0) > 0$ and $-2a P_1 P_2 \ge 0$.
  - If $c_0^2 \ge u_0 > \frac{1}{7}$: $A_0(c_0) > 0$ and the exact resultant satisfies
    $$
    A_0^2 - 4(c_0^2 + 1)P_1^2 P_2^2 = c_0^2\bigl(146800640 u^5 + 680919040 u^4 + 1166326784 u^3 + 850277184 u^2 + 183823561 u - 35283600\bigr) > 0
    $$
    for $u = c_0^2 \ge \frac{1}{7}$ (already $850277184/49 + 183823561/7 > 43.6 \times 10^6 > 35.3 \times 10^6$).

This proves $E_{\mathrm{ramp}} \ge \frac{9}{80}\Delta_{\mathrm{ramp}}$ for all $l > \frac{3}{4}$ and completes the lemma. $\square$

## Crossing-cell estimates for thin shells ($\rho \ge 17/20$) {#sec.crossing-thin}

For the unique crossing cell $k_0 = b + 1$ with $c = b + \tau$, $\tau \in (0, L)$, split at $\tau = \frac{1}{2}$.

**Lemma 2.5 (Unconstrained Choquet crossing bound for $\tau \in (0, 1/2]$).** *For all $\tau \in [0, \frac{1}{2}]$ and all $l > \frac{3}{4}$ ($L = \min(1, l)$):*

1. $E_{\mathrm{const}}(\tau, l) \ge \frac{1}{8}\Delta_{\mathrm{const}}(\tau, l)$,
2. $E_{\mathrm{ramp}}(\tau, l) \ge \frac{1}{160}\Delta_{\mathrm{ramp}}(\tau, l)$,
3. $W(\tau, l) := \frac{\tau^2}{2} + \sqrt{l - \tau}\, E_{\mathrm{const}}(\tau, l) \ge \frac{1}{5}$.

*Proof.* Fix $l > \frac{3}{4}$ and $\gamma \in \{\frac{1}{8}, \frac{1}{160}\}$, and set $K_\gamma(\tau) := E_{\mathrm{const}}(\tau, l) - \gamma\Delta_{\mathrm{const}}(\tau, l)$. Then $K'_\gamma(\tau) = -(\tau - \gamma)/\sqrt{l - \tau}$ is nonnegative on $[0, \gamma]$ and nonpositive on $[\gamma, \frac{1}{2}]$, so $\min_{\tau \in [0, 1/2]} K_\gamma(\tau) = \min(K_\gamma(0), K_\gamma(\frac{1}{2}))$. Since $K_{1/8}(0) \ge 0$ by Lemma 2.4, verifying $K_{1/8}(\frac{1}{2}) \ge 0$ proves claim (1) for all $\tau \in [0, \frac{1}{2}]$, and in particular implies both $K_{1/160}(\tau) \ge K_{1/8}(\tau) \ge 0$ and $E_{\mathrm{const}}(\tau, l) \ge \frac{1}{8}\Delta_{\mathrm{const}}(\tau, l) > 0$ throughout $[0, \frac{1}{2}]$.

We first establish $K_{1/8}(\frac{1}{2}) \ge 0$ for all $l > \frac{3}{4}$:

- *For $l \in (\frac{3}{4}, 1]$ ($x = l - \frac{3}{4} \in (0, \frac{1}{4}]$):* Direct integration gives $E_{\mathrm{const}}(\frac{1}{2}, l) = \frac{4}{3}(x + 1)\sqrt{x + \frac{1}{4}} - 2\sqrt{x}$ and $\Delta_{\mathrm{const}}(\frac{1}{2}, l) = 2\sqrt{x + \frac{1}{4}}$. Clearing square roots reduces $K_{1/8}(\frac{1}{2}) > 0$ to $(1024x^3 + 1920x^2 - 1212x + 169)/576 > 0$ on $[0, \frac{1}{4}]$ (certified over 1000 intervals in `code/verify_all.py`).
- *For $l \ge 1$ ($c_0 = \sqrt{l - 1} \ge 0$, $a_1 = \sqrt{c_0^2 + \frac{1}{2}}$, $b_0 = \sqrt{c_0^2 + \frac{1}{4}}$):* Direct integration gives $12 K_{1/8}(\frac{1}{2}) = U_1 a_1 - 24 b_0 - W_1$, where $U_1 = 16 c_0^2 + 17$ and $W_1 = c_0(16 c_0^2 - 3)$. Since $a_1 > c_0 \ge 0$ and $U_1 c_0 - W_1 = 20 c_0 \ge 0$, we have $U_1 a_1 - W_1 > 0$. Squaring yields $(U_1 a_1 - W_1)^2 - 576 b_0^2 = R_1 - a_1 S_1$, where $S_1 = 2 U_1 W_1 = 2 c_0(16 c_0^2 + 17)(16 c_0^2 - 3)$ and $2 R_1 = 1024 c_0^6 + 1116 c_0^4 + (6 c_0^2 - 1)^2 > 0$ for all $c_0 \ge 0$. If $16 c_0^2 \le 3$, then $S_1 \le 0$ and $R_1 - a_1 S_1 \ge R_1 > 0$ immediately. If $16 c_0^2 > 3$, squaring again gives $4(R_1^2 - (c_0^2 + \frac{1}{2}) S_1^2) = 147456 c_0^6 + 143616 c_0^4 - 20832 c_0^2 + 1 > 0$, since $143616 c_0^2 - 20832 > 143616\cdot\frac{3}{16} - 20832 = 6096 > 0$ (homogenized in Lean 4 as `lemmaBprime_const_ge1`).

Claim (1) is therefore proved for all $\tau \in [0, \frac{1}{2}]$ and all $l > \frac{3}{4}$. Now set $J(\tau) := E_{\mathrm{ramp}}(\tau, l) - \frac{1}{160}\Delta_{\mathrm{ramp}}(\tau, l)$. Since $K_{1/160}(\tau) \ge 0$ and $E_{\mathrm{const}}(\tau, l) > 0$ on $[0, \frac{1}{2}]$, we have $J'(\tau) = -K_{1/160}(\tau) \le 0$ and
$$
\frac{\partial W}{\partial \tau} = \tau - \sqrt{l - \tau}\,\frac{k(\tau)}{\sqrt{l - \tau}} - \frac{E_{\mathrm{const}}(\tau, l)}{2\sqrt{l - \tau}} = -\frac{E_{\mathrm{const}}(\tau, l)}{2\sqrt{l - \tau}} < 0
$$
on $[0, \frac{1}{2}]$ (as $k(\tau) = \tau$). Thus claims (2) and (3) both reduce to $\tau = \frac{1}{2}$:

- *For $l \in (\frac{3}{4}, 1]$ ($x = l - \frac{3}{4} \in (0, \frac{1}{4}]$):* Clearing radicals reduces $W(\frac{1}{2}, l) > \frac{1}{5}$ to $(25600x^4 + 64000x^3 - 7680x^2 - 2000x + 961)/14400 > 0$, and reduces $J(\frac{1}{2}) > 0$ to $(4x + 1)(\frac{8}{15}x^2 + \frac{3}{5}x + \frac{7}{60} - \frac{1}{160}(\frac{2}{3}x + \frac{1}{6}))^2 - x(\frac{4}{3}x + \frac{1}{2})^2 > 0$ on $[0, \frac{1}{4}]$ (both certified over 1000 outward-rounded intervals in `code/verify_all.py`).
- *For $l \ge 1$ ($c_0 = \sqrt{l - 1} \ge 0$):* For $W(\frac{1}{2}, l) > \frac{1}{4} > \frac{1}{5}$, substituting $E_{\mathrm{const}}(\frac{1}{2}, l) = (\frac{4}{3}c_0^2 + \frac{5}{3}) a_1 - 2 b_0 - \frac{4}{3} c_0^3$ gives $24(W(\frac{1}{2}, l) - \frac{1}{4}) = A_w - 32 c_0^3 a_1 - 48 a_1 b_0$ with $A_w := 32 c_0^4 + 56 c_0^2 + 17$. First, $A_w - 32 c_0^3 a_1 > 0$ since $A_w^2 - 1024 c_0^6(c_0^2 + \frac{1}{2}) = 3072 c_0^6 + 4224 c_0^4 + 1904 c_0^2 + 289 > 0$. Next, $(A_w - 32 c_0^3 a_1)^2 - 2304 a_1^2 b_0^2 = R_w - 64 c_0^3 A_w a_1$, where $R_w = 2048 c_0^8 + 4096 c_0^6 + 1920 c_0^4 + 176 c_0^2 + 1 > 0$, and squaring once more yields $R_w^2 - (c_0^2 + \frac{1}{2})(64 c_0^3 A_w)^2 = 49152 c_0^8 + 92160 c_0^6 + 34816 c_0^4 + 352 c_0^2 + 1 > 0$ (all coefficients positive; homogenized in Lean 4 as `lemmaBprime_W_ge1`). For $J(\frac{1}{2})$, clearing denominators yields $480 J(\frac{1}{2}) = a_1 P_1 - b_0 Q - P_2$ with $P_1 = 2(2c_0^2 + 1)(128c_0^2 + 143)$, $Q = 80(8c_0^2 + 5)$, and $P_2 = c_0(512c_0^4 + 316c_0^2 - 3)$. Here $a_1 P_1 - P_2 > 0$ because $a_1 > c_0 \ge 0$, $P_1 > 0$, and $P_1 c_0 - P_2 = c_0(512 c_0^2 + 289) \ge 0$. Writing $4((a_1 P_1 - P_2)^2 - b_0^2 Q^2) = A_4 - a_1 B_4$ with $A_4 := (4c_0^2 + 2)P_1^2 + 4P_2^2 - (4c_0^2 + 1)Q^2$ and $B_4 := 8P_1 P_2$, we have $A_4 = 2097152 c_0^{10} + 5210112 c_0^8 + 4358272 c_0^6 + 1386176 c_0^4 + 122452 c_0^2 + 3592 > 0$ and the exact resultant
  $$
  2A_4^2 - (2c_0^2 + 1)B_4^2 = 198642237440 c_0^{12} + 590138572800 c_0^{10} + 643674734592 c_0^8 + 311133102080 c_0^6 + 59463983392 c_0^4 + 1712275840 c_0^2 + 25804928 > 0
  $$
  for all $c_0 \ge 0$ (all coefficients strictly positive; homogenized with prefactors in Lean 4 as `lemmaBprime_ge1_resultant`).

Combining both regimes establishes claims (2) and (3) for all $l > \frac{3}{4}$ and completes the proof of Lemma 2.5. $\square$

**Lemma 2.6 (Thin-shell inner slope cap for $\tau \in (1/2, 1)$).** *If $\rho \ge \frac{17}{20}$, then $2c < T$ and $w(2c) < \frac{9}{2}\, w_{\min}$.*

*Proof.* Set $\theta = \arccos\rho \in (0, \theta_0]$ where $\theta_0 = \arccos(\frac{17}{20}) = 0.55481\ldots < \frac{5}{9}$. Define $z_* := K\cos(\frac{7}{4}\theta) \in (0, \mu)$ and $\beta(\theta) := \arccos(\cos(\frac{7}{4}\theta)/\cos\theta) \in (0, \frac{7}{4}\theta)$. Let $\beta_{\mathrm{hi}}(\theta) := (\frac{29}{20} + \frac{1}{4}\theta^2)\theta$. Using the alternating Maclaurin bounds $\cos u \in [1 - \frac{u^2}{2} + \frac{u^4}{24} - \frac{u^6}{720},\, 1 - \frac{u^2}{2} + \frac{u^4}{24} - \frac{u^6}{720} + \frac{u^8}{40320}]$ and $f_0(u) := \sin u - u\cos u \in [\frac{u^3}{3} - \frac{u^5}{30},\, \frac{u^3}{3} - \frac{u^5}{30} + \frac{u^7}{840}]$ on $(0, \frac{5}{9}]$ (certified over 200 outward-rounded intervals in `code/verify_all.py`), we have:

1. $\cos(\frac{7}{4}\theta) > \cos\theta \cos(\beta_{\mathrm{hi}}(\theta))$, so $\beta(\theta) < \beta_{\mathrm{hi}}(\theta) \le (\frac{29}{20} + \frac{25}{324})\theta < \frac{55}{36}\theta$;
2. $f_0(\frac{7}{4}\theta) - \cos\theta\, f_0(\beta_{\mathrm{hi}}(\theta)) > 2 f_0(\theta)$, hence $A(z_*) = \frac{K}{\pi}(f_0(\frac{7}{4}\theta) - \cos\theta\, f_0(\beta(\theta))) > 2c$.

Since $A$ is decreasing and $w$ is increasing on $[c, T)$, $A(z_*) > 2c$ implies $2c < T$, $x(2c) > z_*$, and
$$
\frac{w(2c)}{w_{\min}} \le \frac{w(A(z_*))}{w_{\min}} = \frac{\theta}{\frac{7}{4}\theta - \beta(\theta)} < \frac{\theta}{\frac{7}{4}\theta - \frac{55}{36}\theta} = \frac{36}{8} = \frac{9}{2}. \qquad \square
$$

# Uniform Quadrature Deficit $Q_n \ge \frac{1}{220}(K - x(n))$ {#sec.qn-bound}

We now assemble the cell bounds of Section 2 into a uniform lower bound on $Q_n = \sum_{j=1}^n (2 E_j - 1)$ for all $\mu > 1$, and pair it with the direct ball comparison for $0 \le \mu \le 1$. Figure 1 summarizes both the branch decomposition across the interface $t = c$ and the uniform normalized deficit across all radius ratios $\rho \in [0, 0.99]$.

```{=latex}
\makeatletter\let\shsavedfps\fps@figure\def\fps@figure{H}\makeatother
```

![Left: Inverse action $x(t) = A^{-1}(t)$ for $\rho = 0.65, T = 5.2$, showing the convex outer branch ($t \le c$), the concave inner branch ($t \ge c$), the unique crossing cell $k_0$, and the three-quarter quadrature nodes $t_j = j - 1/4$. Right: Empirical infimum of $Q_n/(K - x(n))$ across radius ratios $\rho \in [0, 0.99]$ versus our analytic uniform lower bound $c_0 = 1/220$ and the regime split at $\rho_0 = 17/20$.](figures/fig1_telescoping_quadrature.png)

```{=latex}
\makeatletter\let\fps@figure\shsavedfps\makeatother
```

As Figure 1 illustrates, the convex outer branch and the concave inner branch meet at a single crossing cell $k_0$, while the empirical normalized deficit stays well above the analytic floor $c_0 = 1/220$ across both sides of the thin-shell split $\rho_0 = 17/20$. We now state and prove this uniform lower bound for all $\mu > 1$.

**Proposition 3.1 (Uniform quadrature deficit for $\mu > 1$).** *For all $1 < \mu < K$ with $T = (K - \mu)/\pi > \frac{3}{4}$ and every integer $n$ with $1 \le n < T + \frac{1}{4}$,*
$$
Q_n \ge \frac{1}{220}\,\bigl(K - x(n)\bigr).
$$

*Proof.* Let $k_0 := \lfloor c \rfloor + 1$ be the unique index whose cell $[k_0 - 1, k_0]$ contains $c$, and set $m := k_0 - 1 = \lfloor c \rfloor$. We partition all $(K, \mu, n)$ with $\mu > 1$ into four exhaustive cases.

**Case A ($n \le m$, all cells complete outer).** By Lemmas 2.2 and 2.1, $2\sum_{j=1}^n E_j \ge \frac{2}{5}(K - x(n))$ and $n \le \frac{1}{\pi}(K - x(n))$, so
$$
Q_n \ge \left(\frac{2}{5} - \frac{1}{\pi}\right)(K - x(n)) > \frac{1}{13}\,(K - x(n)).
$$

**Case B ($\rho \ge \frac{17}{20}$ and $n \ge k_0$, thin-shell regime).** Here $\theta \le \arccos(\frac{17}{20}) < \frac{5}{9}$, so $w_{\min} = \pi/\theta > \frac{28}{5} = 5.6$. We verify $2 E_j - 1 \ge \frac{1}{165}\Delta_j$ on every cell $j \in \{1, \dots, n\}$:

- *Complete outer cell ($j < k_0$):* $E_j \ge \frac{1}{5}\Delta_j$ (Lemma 2.2) and $E_j > \frac{1}{4} w_{\min} > \frac{7}{5} > 1$ ([Li26a, Lemma 5.3]), so $2 E_j - 1 = E_j + (E_j - 1) > \frac{1}{5}\Delta_j$.
- *Complete or terminal inner cell ($j > k_0$):* $E_j \ge \frac{9}{80}\Delta_j$ (Lemma 2.4) and $E_j > \frac{1}{4} w_{\min} > \frac{7}{5} > 1$ ([Li26a, Lemma 5.3]), so $2 E_j - 1 > \frac{9}{80}\Delta_j$.
- *Crossing cell ($j = k_0 = b + 1$, $c = b + \tau$, $\tau \in (0, L)$):*
  - *Subcase B.1 ($\tau \le \frac{1}{2}$):* Write $E_{k_0} = E_{\mathrm{out}} + E_{\mathrm{in}}$ and $\Delta_{k_0} = \Delta_{\mathrm{out}} + \Delta_{\mathrm{in}}$. Since $k(s) = s \ge 0$ and $w \ge w_{\min}$ on $[0, \tau]$, we have $E_{\mathrm{out}} \ge \frac{\tau^2}{2} w_{\min}$. Writing $H(b + s) = w_{\min}\sqrt{l - \tau} + U(s - \tau)$ with $U \ge 0$ increasing concave on $[0, L - \tau]$, Lemmas 2.5 and 2.3 give both $E_{\mathrm{in}} \ge \frac{1}{160}\Delta_{\mathrm{in}}$ and $E_{k_0} \ge W(\tau, l)\, w_{\min} \ge \frac{1}{5} w_{\min} > \frac{28}{25} > 1$. Meanwhile, since $u(b + s) \le u(0^+) < \frac{109}{100}(b + \tau)^{1/3} w_{\min}$ (Lemma 2.2) and $(b + \tau)^{1/3}((b + \tau)^{2/3} - b^{2/3}) = b + \tau - (b + \tau)^{1/3} b^{2/3} \le \tau$ for all $b \ge 0$, we have $\Delta_{\mathrm{out}} = \int_0^\tau w(b + s)\,ds < \frac{109}{100}\cdot \frac{3}{2}\tau w_{\min} \le \frac{327}{400} w_{\min} \le \frac{327}{80} E_{k_0}$. Hence $\Delta_{k_0} = \Delta_{\mathrm{out}} + \Delta_{\mathrm{in}} \le (\frac{327}{80} + 160) E_{k_0} < 165 E_{k_0}$, so $2 E_{k_0} - 1 = E_{k_0} + (E_{k_0} - 1) > E_{k_0} > \frac{1}{165}\Delta_{k_0}$.
  - *Subcase B.2 ($\tau > \frac{1}{2}$):* Here $c = b + \tau > \frac{1}{2}$ and $1 - \tau < \frac{1}{2} < c$, so $b + 1 = c + (1 - \tau) < 2c < T$ by Lemma 2.6, and $w(b + s) \le w(2c) < \frac{9}{2} w_{\min}$ on $[\tau, 1]$. Moreover, if $\tau \in (\frac{3}{4}, 1)$, then on the outer subinterval $[\frac{3}{4}, \tau)$ Lemma 2.2 gives $w(b + s) < \frac{109}{100}(\frac{b + \tau}{b + s})^{1/3} w_{\min} \le \frac{109}{100}(\frac{4}{3})^{1/3} w_{\min} < \frac{9}{2} w_{\min}$ as well. Thus $w(b + s) < \frac{9}{2} w_{\min}$ throughout $[\frac{3}{4}, 1]$, giving
    $$
    E_{k_0} = \int_0^{3/4} s\,w(b+s)\,ds - \int_{3/4}^1 (1 - s)\,w(b+s)\,ds > \left(\frac{9}{32} - \frac{9}{64}\right) w_{\min} = \frac{9}{64}\,w_{\min},
    $$
    while the same $\Delta_{\mathrm{out}}$ bound ($\tau < 1$) gives $\Delta_{k_0} = \Delta_{\mathrm{out}} + \Delta_{\mathrm{in}} < (\frac{3}{2}\cdot\frac{109}{100} + \frac{1}{2}\cdot\frac{9}{2}) w_{\min} = \frac{777}{200} w_{\min}$. Since $w_{\min} > \frac{28}{5}$, $2 E_{k_0} - 1 > (\frac{9}{32} - \frac{5}{28}) w_{\min} = \frac{23}{224} w_{\min} > \frac{1}{40}\Delta_{k_0}$.

Summing $2 E_j - 1 \ge \frac{1}{165}\Delta_j$ over $j = 1, \dots, n$ telescopes identically to $Q_n \ge \frac{1}{165}(K - x(n))$ (formalized as `telescoping_quadrature_assembly` in Lean 4).

**Case C ($\rho < \frac{17}{20}$, $c \ge 1$, and $n \ge k_0 \ge 2$).** Write the exact surplus decomposition of $Q_n$ around Li's Section 6.1 lower bound $Q_n^{\mathrm{Li}} := (\frac{2}{3} w_{\min} - 1) + (n - 2)(\frac{1}{2} w_{\min} - 1) + (2 E_{k_0} - 1)$:
$$
Q_n = Q_n^{\mathrm{Li}} + \left(2\sum_{j=1}^m E_j - \frac{m}{2} w_{\min} - \frac{1}{6} w_{\min}\right) + 2\sum_{j=k_0 + 1}^n \left(E_j - \frac{1}{4} w_{\min}\right).
$$
By [Li26a, Lemma 5.3 and Section 6.1], $Q_n^{\mathrm{Li}} > 0$, the middle bracket is strictly positive (since $m \ge 1$, $E_1 > \frac{1}{3} w_{\min}$, and $E_j > \frac{1}{4} w_{\min}$ for $j \ge 2$), and the final sum is nonnegative.

- *Subcase C.1 ($m \ge 4$):* By Lemmas 2.2 and 2.1, $2\sum_{j=1}^m E_j \ge \frac{2}{5}(K - x(m))$ and $m w_{\min} \le \frac{2}{3}(K - x(m))$. Since $m \ge 4$, $K - x(m) \ge \frac{3}{2} m w_{\min} \ge 6 w_{\min}$, so $\frac{1}{6} w_{\min} \le \frac{1}{36}(K - x(m))$. Concavity of $K - x$ on $[0, c]$ gives $K - x(m) \ge \frac{m}{c}(K - \mu) \ge \frac{4}{5}(1 - \rho) K > \frac{4}{5}\cdot\frac{3}{20} K$. Therefore
  $$
  Q_n > \left(\frac{2}{5} - \frac{1}{3} - \frac{1}{36}\right)(K - x(m)) = \frac{7}{180}(K - x(m)) > \frac{7}{180}\cdot\frac{4}{5}\cdot\frac{3}{20}\,K = \frac{7}{1500}\,K > \frac{1}{220}\,K.
  $$
- *Subcase C.2 ($m \in \{1, 2, 3\}$, so $1 \le c < 4$):* Here $Q_n > Q_n^{\mathrm{Li}}$ and Lemma 2.1 gives $K - \mu \le \frac{\pi}{2} c w_{\min} < 2\pi w_{\min}$, so $K < \frac{2\pi}{1 - \rho} w_{\min}$. Let $\varepsilon := \frac{\pi}{2} - \theta$, $q_* := n\varepsilon/\pi$, and $C := P/w_{\min} = \sqrt{\frac{K\cos\theta\,\theta^2}{2\pi(1 - \cos\theta)}}$, and recall the exact identity [Li26a, eq. (6.1)] $Q_n^{\mathrm{Li}}/w_{\min} = q_* + 2E_{k_0}/w_{\min} - \frac{1}{3}$.
  - *If $\rho < \frac{1}{2}$ ($\theta > \frac{\pi}{3}$):* Since $f_0(\theta) \ge f_0(\frac{\pi}{3}) = \frac{\sqrt{3}}{2} - \frac{\pi}{6} > \frac{1}{3}$, complete crossings satisfy $K = \pi c / f_0(\theta) < 3\pi n$, and terminal crossings satisfy $K = \pi T / (1 - \rho) < 2\pi n < 3\pi n$. Thus $C^2/q_* < (3\pi)(\pi^2/8) = 3\pi^3/8 < 12$. Both [Li26a, Lemma 5.5] ($\ge \frac{9}{32} - C/12$) and [Li26a, Lemma 5.6] ($\ge \frac{9}{32} - C/(6\sqrt{2})$) yield $E_{k_0}/w_{\min} \ge \frac{9}{32} - C/(6\sqrt{2})$, so completing the square gives $Q_n^{\mathrm{Li}}/w_{\min} > q_* + \frac{11}{48} - \sqrt{\frac{12}{18} q_*} \ge \frac{11}{48} - \frac{1}{6} = \frac{1}{16}$. With $K < 4\pi w_{\min}$, this yields $Q_n > \frac{1}{64\pi} K > \frac{1}{220} K$.
  - *If $\rho \in [\frac{1}{2}, \frac{17}{20})$ and the crossing is complete:* Since $\theta \le \frac{\pi}{3}$ and $c \ge 1$, [Li26a, Lemma 5.5] gives $E_{k_0} > \frac{1}{8} w_{\min}$ while $q_* \ge n/6 \ge \frac{1}{3}$, so $Q_n^{\mathrm{Li}}/w_{\min} > \frac{1}{3} + \frac{1}{4} - \frac{1}{3} = \frac{1}{4}$. With $K < \frac{2\pi}{3/20} w_{\min} = \frac{40\pi}{3} w_{\min}$, this yields $Q_n > \frac{3}{160\pi} K > \frac{1}{220} K$.
  - *If $\rho \in [\frac{1}{2}, \frac{17}{20})$ and the crossing is terminal ($n \ge 2$):* By [Li26a, Lemma 5.6], $\theta > \frac{3}{4}$ and $\rho = \cos\theta < \frac{1499}{2048}$, so $1 - \rho > \frac{549}{2048}$ and $K < \frac{4096\pi}{549} w_{\min}$. On $\theta \in [\frac{3}{4}, \frac{\pi}{3}]$, $C^2/q_* < \frac{\pi\cos\theta\,\theta^2}{2\varepsilon(1-\cos\theta)^2} < 11$ (certified over 400 intervals in `code/verify_all.py`). Since $q_* \ge n/6 \ge \frac{1}{3}$ and $q_* \mapsto q_* + \frac{11}{48} - \sqrt{\frac{11}{18} q_*}$ increases for $q_* \ge \frac{11}{72}$, evaluating at $q_* = \frac{1}{3}$ yields $Q_n^{\mathrm{Li}}/w_{\min} > \frac{1}{3} + \frac{11}{48} - \sqrt{\frac{11}{54}} > \frac{11}{100}$, hence $Q_n > \frac{11}{100}\cdot\frac{549}{4096\pi} K > \frac{1}{220} K$.

**Case D ($\rho < \frac{17}{20}$ and $c < 1$, so $k_0 = 1$).** Every cell $j \ge 2$ is wholly inner (complete or terminal) and satisfies $E_j \ge \sqrt{l_j}\, E_{\mathrm{const}}(0, l_j)\, w_{\min} > \frac{1}{4} w_{\min} > \frac{1}{2}$ ([Li26a, Lemma 5.3] and Lemma 2.4), so $2 E_j - 1 > 0$ and $Q_n \ge Q_1$. Because $\frac{d}{d\theta}\frac{1 - \cos\theta}{\sin\theta - \theta\cos\theta} = \frac{(\sin\theta - \theta)\sin\theta}{(\sin\theta - \theta\cos\theta)^2} < 0$ on $(0, \frac{\pi}{2}]$, the ratio $T/c = \frac{1 - \rho}{\pi g(\rho)}$ increases strictly with $\rho$, giving $T < \frac{3/20}{\pi g(17/20)} < \frac{11}{4}$. Put $C_0 := \sqrt{\mu K}$ and $b_1 := \frac{\pi T}{2}$, so $K = \sqrt{C_0^2 + b_1^2} + b_1$ and $\frac{K^2 - \mu^2}{4} = b_1\sqrt{C_0^2 + b_1^2}$.

- *Subcase D.1 ($c \le \frac{3}{4}$ and $T \in (\frac{3}{4}, 1]$):* Since $x$ vanishes on $[T, 1]$ and $x(\frac{3}{4}) \le C_0\sqrt{1 - (\frac{3}{4T})^2}$ by Cauchy-Schwarz ([Li26a, Lemma 5.7]),
  $$
  Q_1 = \frac{K^2 - \mu^2}{4} - 2x(\tfrac{3}{4}) - 1 \ge b_1\sqrt{C_0^2 + b_1^2} - \alpha_T C_0 - 1, \qquad \alpha_T := 2\sqrt{1 - \left(\frac{3}{4T}\right)^2}.
  $$
  Minimizing $(b_1 - \frac{1}{20})\sqrt{u^2 + b_1^2} - \alpha_T u$ over $u \ge 0$ gives $b_1\sqrt{(b_1 - \frac{1}{20})^2 - \alpha_T^2} > 1 + \frac{b_1}{20}$ for all $T \in (\frac{3}{4}, 1]$, proving $Q_1 > \frac{1}{20} K$.
- *Subcase D.2 ($c \le \frac{3}{4}$ and $T \in (1, \frac{11}{4})$):* By [Li26a, Lemma 5.7], $Q_1 \ge \zeta C_0 + b_1(\sqrt{C_0^2 + b_1^2} - C_0) - 1$ with $\zeta := \frac{11}{48 T^2} > \frac{1}{33} > \frac{1}{60}$. Minimizing $(b_1 - \frac{1}{60})\sqrt{u^2 + b_1^2} - (b_1 - \zeta) u$ over $u \ge 0$ gives $b_1\sqrt{(\zeta - \frac{1}{60})(2b_1 - \zeta - \frac{1}{60})} > 1 + \frac{b_1}{60}$ for all $T \in [1, \frac{11}{4}]$, proving $Q_1 > \frac{1}{60} K$.
- *Subcase D.3 ($\frac{3}{4} < c < 1$):* Because $\mu > 1 > c$, we have $\rho > g(\rho)$; since $g(\frac{1}{5}) > \frac{1}{5}$ and $\rho - g(\rho)$ increases, $\rho > \frac{1}{5}$. Moreover $K = c/g(\rho) < 1/g(\rho)$. On the outer segment $[0, c]$, the outer-slope comparison of [Li26a, Lemma 5.7] (which depends only on $c \in (\frac{3}{4}, 1)$) gives $\frac{1}{w_{\min}}\int_0^c k(t) w(t)\,dt \ge F(c) := \frac{3}{5} c^2 - \frac{3}{2} c + \frac{3}{2}(\frac{3}{4})^{2/3} c^{1/3}$.
  - *If $T > 1$:* [Li26a, Lemma 5.7] applies verbatim, bounding the inner tail by $\frac{4}{3}(1 - c)^2$ and giving $E_1 > \frac{61}{240} w_{\min}$, hence $Q_1 > \frac{61}{120} w_{\min} - 1$. Splitting at $\rho = \frac{1}{2}$ (using monotonicity of $w_{\min}$ and $g$) gives $Q_1/K > (\frac{61}{120} w_{\min}(\frac{1}{5}) - 1) g(\frac{1}{2}) > \frac{1}{60}$ for $\rho \in (\frac{1}{5}, \frac{1}{2}]$ and $Q_1/K > (\frac{61}{120}\cdot 3 - 1) g(\frac{17}{20}) > \frac{1}{110}$ for $\rho \in [\frac{1}{2}, \frac{17}{20})$.
  - *If $T \in (\frac{3}{4}, 1]$:* Since $T/c = \frac{1 - \rho}{\pi g(\rho)}$ increases with $\rho$ and equals $\frac{1/2}{\pi g(1/2)} > \frac{4}{3}$ at $\rho = \frac{1}{2}$, having $c > \frac{3}{4}$ and $T \le 1$ forces $\rho < \frac{1}{2}$ ($\theta > \frac{\pi}{3}$). Put $y := T - c \in (0, h]$ and $h := 1 - c \in (0, \frac{1}{4})$. By [Li26a, Corollary 5.2, eqs. (5.3) and (5.5)], $w(c + v)/w_{\min} < 2\sqrt{y}/\sqrt{y - v}$ on $[0, y)$, so substituting $u = \sqrt{y - v}$ yields
    $$
    \frac{1}{w_{\min}}\int_c^T (1 - t)\,w(t)\,dt < 2\sqrt{y}\int_0^y \frac{h - v}{\sqrt{y - v}}\,dv = 4y\left(h - \frac{2}{3} y\right) \le \frac{3}{2} h^2 = \frac{3}{2}(1 - c)^2,
    $$
    where the maximum over $y \in [0, h]$ occurs at $y = \frac{3}{4} h$. Hence $E_1/w_{\min} > F(c) - \frac{3}{2}(1 - c)^2$. On $[\frac{3}{4}, 1]$, $\frac{d}{dc}\{F(c) - \frac{3}{2}(1 - c)^2\} = \frac{1}{2}(\frac{3}{4c})^{2/3} + \frac{3}{2} - \frac{9}{5} c \ge \frac{1}{2}(\frac{3}{4})^{2/3} - \frac{3}{10} > \frac{1}{10} > 0$, so $E_1/w_{\min} > F(\frac{3}{4}) - \frac{3}{2}(\frac{1}{4})^2 = \frac{61}{240} - \frac{1}{96} = \frac{39}{160}$. Since $\rho \in (\frac{1}{5}, \frac{1}{2})$, we obtain $Q_1/K > (\frac{39}{80} w_{\min}(\frac{1}{5}) - 1) g(\frac{1}{2}) > \frac{1}{80} > \frac{1}{220}$.

In every case $Q_n \ge \frac{1}{220}(K - x(n))$, completing the proof of Proposition 3.1. $\square$

# Pointwise Stretch Lemma and Proof of Theorem 1 {#sec.thm1}

We now convert Proposition 3.1 into Theorem 1 ($D_A(a, \alpha) > \frac{1}{450}(K - a)$) for all $0 \le \mu < K$.

## Small-hole regime ($0 \le \mu \le 1$) {#sec.small-hole}

**Lemma 4.1 (Quantitative ball tail bound).** *Let $D_K, q_K, x_K, Q_n^K$ denote the quantities of Section 1 for the ball action $G_K$ ($\mu = 0$). For all $K > \frac{3\pi}{4}$ and all integers $n$ with $1 \le n < \frac{K}{\pi} + \frac{1}{4}$,*
$$
Q_n^K > \frac{7}{20} \qquad \text{and} \qquad Q_n^K \ge \frac{1}{28}\,\bigl(K - x_K(n)\bigr).
$$

*Proof.* For $K > \pi$, [Li26a, Lemma 5.3] gives $E_1^K > 2 I_0 = 2(\frac{3}{2}(\frac{3}{4})^{2/3} - \frac{9}{10})$ and for every $j \ge 2$ (complete or terminal, with $L_j = \min(1, K/\pi - j + 1) \in (\frac{3}{4}, 1]$) monotonicity of $w_K > 2$ gives $E_j^K > 2\int_0^{L_j} k(s)\,ds \ge \frac{1}{2}$, hence $Q_n^K \ge Q_1^K > 4 I_0 - 1 > \frac{7}{20}$. For $\frac{3\pi}{4} < K \le \pi$, we have $n = 1$ and $G_K(K/5) = K g(1/5) \le \pi g(1/5) < \frac{3}{4}$, so $z := x_K(\frac{3}{4}) < K/5$. By convexity of $g$ on $[0, \frac{1}{5}]$ and $g(0) - g(\frac{1}{5}) > \frac{7}{15}\cdot\frac{1}{5}$, we have $\frac{3}{4} = G_K(z) \le \frac{K}{\pi} - \frac{7}{15} z$, whence $z \le \frac{15}{7}(\frac{K}{\pi} - \frac{3}{4})$ and
$$
Q_1^K = \frac{K^2}{4} - 2z - 1 \ge \frac{K^2}{4} - \frac{30}{7\pi} K + \frac{31}{14} \ge \frac{31}{14} - \left(\frac{30}{7\pi}\right)^2 > \frac{7}{20}.
$$
For the linear-in-$(K - x_K(n))$ bound: if $n \le K/\pi$, Lemmas 2.2 and 2.1 give $Q_n^K \ge (\frac{2}{5} - \frac{1}{\pi})(K - x_K(n)) > \frac{1}{13}(K - x_K(n))$. If $n > K/\pi$ (terminal cell, $x_K(n) = 0$): for $n = 1$ ($K \le \pi$), $Q_1^K > \frac{7}{20} \ge \frac{7}{20\pi} K > \frac{1}{20} K$; for $n \ge 2$ ($K > \frac{7\pi}{4}$), Lemma 2.2 gives $E_j^K \ge \frac{1}{5}\Delta_j^K$ on all $n$ cells (including the terminal cell), so $Q_n^K \ge \frac{2}{5} K - (\frac{K}{\pi} + \frac{1}{4}) \ge (\frac{2}{5} - \frac{1}{\pi} - \frac{1}{7\pi}) K > \frac{1}{28} K$. $\square$

## Pointwise stretch lemma and proof of Theorem 1 {#sec.stretch}

**Lemma 4.2 (Pointwise stretch lemma).** *For all $0 \le \mu < K$, all $0 \le z_2 < z_1 < K$, and every $\lambda \ge 1$,*
$$
A(z_2) \le \lambda\, A(z_1) \quad \Longrightarrow \quad K - z_2 \le 2\lambda^2\,(K - z_1).
$$

*Proof.* Differentiating $G_L(z)$ in $L$ gives $\partial_L G_L(z) = \frac{1}{\pi}\sqrt{(1 - z^2/L^2)_+}$, and therefore
$$
A(z) = G_K(z) - G_\mu(z) = \frac{K}{\pi}\int_\rho^1 \sqrt{\left(1 - \frac{(z/K)^2}{s^2}\right)_+}\,ds.
$$
Put $v_i := 1 - z_i/K \in (0, 1]$ ($i = 1, 2$), and suppose $v_2 \ge M v_1$ with $M := 2\lambda^2 > 1$. For every $s \in [\rho, 1] \setminus \{0\}$, define $h_s(v) := \sqrt{(1 - (1 - v)^2/s^2)_+}$. If $v_1 \le 1 - s$, then $h_s(v_1) = 0 \le \lambda^{-1} h_s(v_2)$. If $v_1 > 1 - s$, put $w_i := (v_i - (1 - s))/s \in (0, 1]$, so $h_s(v_i) = \sqrt{2w_i - w_i^2}$ and $w_2 - M w_1 = \frac{(M - 1)(1 - s)}{s} \ge 0$, hence $w_2 \ge M w_1$. Because $w \le 2w - w^2 \le 2w$ on $(0, 1]$ (formalized as `pointwise_stretch_core` in Lean 4),
$$
h_s(v_2)^2 = 2w_2 - w_2^2 \ge w_2 \ge M w_1 = \lambda^2 (2w_1) \ge \lambda^2 (2w_1 - w_1^2) = \lambda^2 h_s(v_1)^2.
$$
Taking square roots and integrating over $s \in [\rho, 1]$ gives $A(z_2) \ge \lambda A(z_1)$, with strict inequality whenever $v_2 > M v_1$ because $s$ near $1$ has $w_1 > 0$. Taking the contrapositive yields $v_2 \le 2\lambda^2 v_1$, i.e. $K - z_2 \le 2\lambda^2(K - z_1)$. $\square$

*Proof of Theorem 1.* Let $a \in [0, K)$ satisfy $n := q(a) \ge 1$ and $\alpha \in \mathbb{R}$.

*Case 1: $0 \le \mu \le 1$.* Since $q \le q_K$, $n_K := q_K(a) \ge n \ge 1$ and $K > \frac{3\pi}{4}$. As in [Li26a, Section 6.2], $D_A(a, \alpha) \ge D_K(a, \alpha) - 2\int_a^\infty G_\mu(z)\,dz \ge D_K(a, \alpha) - \frac{\mu^2}{4} \ge D_K(a, \alpha) - \frac{1}{4}$. By [Li26a, Lemma 4.1] and Lemma 4.1, $D_K(a, \alpha) > Q_{n_K}^K > \frac{7}{20}$ and $D_K(a, \alpha) > \frac{1}{28}(K - x_K(n_K))$. Splitting $D_K = \frac{2}{7} D_K + \frac{5}{7} D_K$ gives $\frac{5}{7} D_K - \frac{1}{4} > 0$, hence $D_A(a, \alpha) > \frac{2}{7} D_K(a, \alpha) > \frac{1}{98}(K - x_K(n_K))$. Since $G_K(a) \le n_K + \frac{3}{4} \le \frac{7}{4} n_K$ and $K - x_K$ is concave with $K - x_K(0) = 0$, we have $K - a \le \frac{7}{4}(K - x_K(n_K))$. Thus $D_A(a, \alpha) > \frac{4}{7\cdot 98}(K - a) = \frac{2}{343}(K - a) > \frac{1}{450}(K - a)$ (formalized in Lean 4 as `case1_ball_comparison_assembly`).

*Case 2: $\mu > 1$.* Put $t_a := A(a) \in (n - \frac{1}{4}, n + \frac{3}{4}]$ and $c_0 := \frac{1}{220}$. By Proposition 3.1, $Q_n \ge c_0(K - x(n))$.

- *If $t_a \le n$:* Then $a = x(t_a) \ge x(n)$, so [Li26a, Lemma 4.1] gives $D_A(a, \alpha) > Q_n \ge c_0(K - x(n)) \ge c_0(K - a) > \frac{1}{450}(K - a)$.
- *If $t_a = n + \delta$ with $\delta \in (0, \frac{3}{4}]$:* Retaining the integral over $[n, t_a]$ in the layer-cake identity [Li26a, eq. (4.3)] gives
  $$
  D_A(a, \alpha) > Q_n + I_\delta, \qquad I_\delta := 2\int_n^{t_a} (x(t) - a)\,dt.
  $$
  - *If $t_a \le c$:* $K - x$ is concave on $[0, t_a]$, so $K - a \le \frac{t_a}{n}(K - x(n)) \le \frac{7}{4}(K - x(n))$, giving $D_A(a, \alpha) > Q_n \ge \frac{4}{7} c_0(K - a) = \frac{1}{385}(K - a) > \frac{1}{450}(K - a)$.
  - *If $t_a > c$ and $\delta \ge \frac{4}{7} c_0$:* Set $t_* := \max(n, c) \in [n, t_a)$. On $[n, t_*]$ we have $x(t) \ge x(t_*)$, and on $[t_*, t_a]$ the function $x$ is concave, so the trapezoid inequality gives
    $$
    I_\delta \ge 2(t_* - n)(x(t_*) - a) + (t_a - t_*)(x(t_*) - a) \ge \delta\,(x(t_*) - a) \ge \frac{4}{7} c_0\,(x(t_*) - a).
    $$
    Meanwhile, $K - x(t_*) \le \frac{t_*}{n}(K - x(n)) \le \frac{7}{4}(K - x(n))$ (trivially if $t_* = n$, and by outer concavity if $t_* = c > n$), so $Q_n \ge \frac{4}{7} c_0(K - x(t_*))$. Adding the two bounds yields $D_A(a, \alpha) > \frac{4}{7} c_0(K - a) > \frac{1}{450}(K - a)$.
  - *If $t_a > c$ and $\delta < \frac{4}{7} c_0$:* Since $n \ge 1$, $A(a)/A(x(n)) = 1 + \delta/n < 1 + \frac{4}{7} c_0$. Lemma 4.2 therefore gives $K - a \le 2(1 + \frac{4}{7} c_0)^2 (K - x(n))$, whence
    $$
    D_A(a, \alpha) > Q_n \ge \frac{c_0}{2(1 + \frac{4}{7} c_0)^2}\,(K - a) = \frac{1}{442.29\ldots}(K - a) > \frac{1}{450}\,(K - a).
    $$

This inequality establishes the required lower bound for $D_A(a, \alpha)$ across all subcases of Case 2. Combining Cases 1 and 2 completes the proof of Theorem 1. $\square$

# Truncated Angular Lifting and Proofs of Theorems 2 and 3 {#sec.thm2}

We now lift Theorem 1 to every dimension $d \ge 2$ without losing any discretization margin.

**Lemma 5.1 (Uniform tail-average lower bound on $A$).** *For all $0 \le \mu < K$ and all $u \in [0, 1]$,*
$$
A(u K) \ge T\, \pi g(u) = T\,\bigl(\sqrt{1 - u^2} - u\arccos u\bigr).
$$

*Proof.* From the integral representation in Lemma 4.2,
$$
\frac{A(u K)}{T} = \frac{1}{1 - \rho}\int_\rho^1 \sqrt{\left(1 - \frac{u^2}{s^2}\right)_+}\,ds.
$$
Because $s \mapsto \sqrt{(1 - u^2/s^2)_+}$ is nondecreasing on $[0, 1]$, its average over $[\rho, 1]$ is nondecreasing in $\rho \in [0, 1)$. Setting $\rho = 0$ gives $A(u K)/T \ge \int_0^1 \sqrt{(1 - u^2/s^2)_+}\,ds = \pi g(u)$. $\square$

*Proof of Theorem 2.* By homogeneity of the Dirichlet Laplacian under dilation $A_{r,R}^d = R\, A_{\rho, 1}^d$ ($\rho = r/R$), it suffices to set $R = 1$ and $K = \sqrt{\Lambda} > 0$, $\mu = \rho K$. Put $b := (d - 2)/2$. By the spectral reduction of [Li26a, Section 2.2],
$$
N_D(A_{\rho,1}^d, K^2) \le \sum_{\ell \ge 0} \kappa_{d,\ell}\, q(\ell + b),
$$
where $\kappa_{d,\ell}$ is the multiplicity of degree-$\ell$ spherical harmonics on $S^{d-1}$ (with $\kappa_{2,0} = 1$, $\kappa_{2,\ell} = 2$ for $\ell \ge 1$). If $A(b) \le \frac{3}{4}$, then $q(\ell + b) = 0$ for all $\ell \ge 0$, so $N_D(A_{\rho,1}^d, K^2) = 0$, and the claimed inequality holds trivially since the right-hand side is nonnegative.

Assume now that $A(b) > \frac{3}{4}$, so $T = A(0) \ge A(b) > \frac{3}{4}$ and $q(b) \ge 1$. Define the truncated action
$$
\tilde{A}(z) := \min\!\left(A(z),\; \frac{1}{900}\right), \qquad B(z) := A(z) - \tilde{A}(z) = \left(A(z) - \frac{1}{900}\right)_+ \qquad (z \in [0, K]).
$$
Clearly $B$ is nonnegative, decreasing, and absolutely continuous on $[0, K]$ with $B(K) = 0$. For every $a \in [0, K)$:

- If $q(a) \ge 1$, Theorem 1 gives $D_A(a, 0) > \frac{1}{450}(K - a) \ge 2\int_a^K \tilde{A}(z)\,dz$, so
  $$
  q(a) + 2\sum_{j \ge 1} q(a + j) = 2\int_a^K A(z)\,dz - D_A(a, 0) < 2\int_a^K B(z)\,dz.
  $$
- If $q(a) = 0$, then $q(a + j) = 0$ for all $j \ge 0$, so $0 \le 2\int_a^K B(z)\,dz$.

Applying the angular-lifting lemma [Li26a, Lemma 3.1] directly to $B$ (with strict inequality because $q(b) \ge 1$ gives strictness at $a = b < K$; the combinatorial multiplicity identity and paired AM-GM kernel bound are independently formalized in Lean 4 in `Combinatorics.lean`) yields
$$
N_D(A_{\rho,1}^d, K^2) < \frac{2}{(d - 2)!}\int_0^K z^{d-2} B(z)\,dz = \frac{2}{(d - 2)!}\int_0^K z^{d-2} A(z)\,dz - \frac{2}{(d - 2)!}\int_0^K z^{d-2} \tilde{A}(z)\,dz.
$$
By the exact polar-coordinate Weyl identity $\frac{2}{(d - 2)!}\int_0^K z^{d-2} A(z)\,dz = L_{0,d} |A_{\rho,1}^d| K^d$ (cf. [Li26a, eq. (3.3)]), the change of variable $z = u K$, and Lemma 5.1 (using $T > \frac{3}{4}$),
$$
L_{0,d} |A_{\rho,1}^d| K^d - N_D(A_{\rho,1}^d, K^2) > \frac{2 K^{d-1}}{(d - 2)!}\int_0^1 u^{d-2} \min\!\left(\frac{3}{4}\pi g(u),\; \frac{1}{900}\right) du.
$$
By Legendre's duplication formula, $\frac{1/(d - 1)!}{L_{0,d}|B_1^d|} = \frac{\sqrt{\pi}\,d\,\Gamma(d/2 + 1)}{\Gamma((d + 1)/2)} = 2 c_{\mathrm{Weyl}}(B_1^d)$, so dividing by $L_{0,d} |A_{\rho,1}^d| K^{d-1} = (1 - \rho^d) L_{0,d}|B_1^d| K^{d-1}$ yields
$$
N_D(A_{\rho,1}^d, K^2) < L_{0,d} |A_{\rho,1}^d| K^{d-1}\left(K - \frac{\kappa_d}{1 - \rho^d}\right),
$$
with $\kappa_d$ as defined in Section 1. For $d = 2$, $b = 0$ and $N_D(A_{\rho,1}^2, K^2) \le q(0) + 2\sum_{j \ge 1} q(j) = 2\int_0^K A(z)\,dz - D_A(0, 0) < \frac{1 - \rho^2}{4} K^2 - \frac{1}{450} K$, giving directly $\kappa_2^{\mathrm{dir}} = 4 \cdot \frac{1}{450} = \frac{2}{225}$ without truncation.

We verify properties (1)--(4) of Theorem 2:

1. *Universal floor and asymptotic ceiling:* Since $\min(\frac{3}{4}\pi g(u), \frac{1}{900}) < \frac{3}{4}\pi g(u)$ on $(0, 1)$ and $\frac{2}{(d-2)!}\int_0^1 u^{d-2}(\frac{3}{4}\pi g(u))\,du = \frac{3\pi}{4} L_{0,d}|B_1^d|$, we have $\kappa_d < \frac{3\pi}{4}$ for every $d \ge 2$. As $d \to \infty$, the density $(d-1)u^{d-2}$ concentrates on $1 - u = O(1/d)$ where $\frac{3}{4}\pi g(u) = O(d^{-3/2}) < \frac{1}{900}$, so $\lim_{d \to \infty} \kappa_d = \frac{3\pi}{4}$. For the universal floor $\kappa_d > \frac{1}{115}$: for $d = 2, 3, 4$, 50-digit outward-rounded Riemann lower sums give $\kappa_2 > 0.008814 > \frac{1}{115}$, $\kappa_3 > 0.01544$, $\kappa_4 > 0.02311$. For every $d \ge 5$, log-convexity of $\Gamma$ gives $\Gamma(\frac{d+1}{2})^2 \le \Gamma(\frac{d}{2})\Gamma(\frac{d}{2}+1) = \frac{2}{d}\Gamma(\frac{d}{2}+1)^2$, hence $c_{\mathrm{Weyl}}(B_1^d) \ge \sqrt{\frac{\pi}{8}}\, d^{3/2}$. Setting $u_d := 1 - \frac{1}{d}$, monotonicity of $f(u) := \min(\frac{3}{4}\pi g(u), \frac{1}{900})$ and $(1 - \frac{1}{d})^{d-1} > e^{-1}$ yield
   $$
   \kappa_d \ge \frac{4}{e}\, c_{\mathrm{Weyl}}(B_1^d)\, f\!\left(1 - \frac{1}{d}\right) \ge \frac{4}{e}\sqrt{\frac{\pi}{8}}\, d^{3/2} \min\!\left(\frac{3}{4}\pi g\!\left(1 - \frac{1}{d}\right),\; \frac{1}{900}\right).
   $$
   If the minimum is $\frac{1}{900}$, then for $d \ge 5$ this is at least $\frac{4}{900 e}\sqrt{\frac{\pi}{8}}\, 5^{3/2} > 0.0114 > \frac{1}{115}$. If the minimum is $\frac{3}{4}\pi g(1 - \frac{1}{d})$, using $\pi g(1 - t) \ge \frac{2}{3} t^{3/2}$ on $(0, 1]$ (since $\pi g(1 - t) = \int_0^t \arccos(1 - s)\,ds \ge \int_0^t \sqrt{s}\,ds = \frac{2}{3} t^{3/2}$, as $\arccos(1 - s) \ge \sqrt{2s} > \sqrt{s}$ on $(0, 1]$) gives $\kappa_d \ge \frac{4}{e}\sqrt{\frac{\pi}{8}}\cdot\frac{1}{2} = \frac{\sqrt{\pi}}{e\sqrt{2}} > 0.46 > \frac{1}{115}$.
2. *Thin-shell limit:* $1 - \rho^d = (1 - \rho)\sum_{j=0}^{d-1} \rho^j \sim d(1 - \rho)$ as $\rho \to 1^-$, so $C(d, r, R) \sim \frac{\kappa_d}{d(R - r)}$.
3. *Small-hole and ball limit:* Setting $\rho \to 0^+$ gives $C(d, r, R) \to \kappa_d / R$. Since Theorem 1 and Lemma 5.1 hold verbatim at $\mu = 0$ ($\rho = 0$), and the radial Bessel reduction holds for the Euclidean ball $B_R^d$ by [FLPS23] (cf. [Li26a, Section 2.2]), the proof applies identically to $B_R^d$.
4. *Sub-ground-state margin:* Every eigenvalue $\lambda = K^2 / R^2$ satisfies $T = (1 - \rho)K/\pi \ge A(b) > \frac{3}{4}$, hence $\sqrt{\lambda_1^D(A_{r,R}^d)} > \frac{3\pi}{4(R - r)} \ge \frac{3\pi}{4 R(1 - \rho^d)} > \frac{\kappa_d}{R(1 - \rho^d)} = C(d, r, R)$.

Together, properties (1)--(4) complete the proof of Theorem 2. $\square$

Figure 2 displays the resulting dimensionless shift $R \cdot C(d, r, R) = \kappa_d / (1 - \rho^d)$ across shell aspect ratios and the certified growth of $\kappa_d$ across dimensions $d = 2$ to $d = 50$.

```{=latex}
\makeatletter\let\shsavedfps\fps@figure\def\fps@figure{!h}\makeatother
```

![Left: Dimensionless two-term constant $R \cdot C(d, r, R) = \kappa_d / (1 - \rho^d)$ for $d = 2, 3, 4, 5$, displaying both the positive full-ball limit as $\rho \to 0^+$ and the exact $(R - r)^{-1}$ thin-shell blow-up as $\rho \to 1^-$. Right: Certified lower enclosures of $\kappa_d$ from $d = 2$ to $d = 50$, bounded uniformly below by $1/115$ and converging toward the asymptotic ceiling $3\pi/4 \approx 2.3562$.](figures/fig2_uniform_two_term_dimensions.png)

```{=latex}
\makeatletter\let\fps@figure\shsavedfps\makeatother
```

Having established Theorem 2 for spherical shells in all dimensions, we turn to the magnetic planar annulus case of Theorem 3, which uses the $\alpha$-uniformity of Theorem 1 directly at $a = 0$.

*Proof of Theorem 3.* After rescaling to $R = 1$ with $K = R\sqrt{\Lambda}$ and $\mu = \rho K$, the spectral reduction of [Li26a, Section 2.2] gives $N(H_\alpha, K^2) \le \sum_{m \in \mathbb{Z}} q(|m + \alpha|)$. If $T = A(0) \le \frac{3}{4}$, then $q(|m + \alpha|) = 0$ for all $m \in \mathbb{Z}$, so $N(H_\alpha, K^2) = 0$. If $T > \frac{3}{4}$, then $q(0) \ge 1$ and Theorem 1 at $a = 0$ gives
$$
\frac{|A_{\rho,1}^2|}{4\pi} K^2 - N(H_\alpha, K^2) \ge 2\int_0^K A(z)\,dz - \sum_{m \in \mathbb{Z}} q(|m + \alpha|) = D_A(0, \alpha) > \frac{1}{450} K = \frac{|A_{\rho,1}^2|}{4\pi} K \cdot \frac{2}{225(1 - \rho^2)}.
$$
Rescaling back to outer radius $R$ proves Theorem 3. $\square$

Table 1 records the outward-rounded 50-digit enclosures for $\kappa_d$ alongside the sharp two-term Weyl boundary constant $c_{\mathrm{Weyl}}(B_1^d)$ and the cubical perforation constant of Corollary 2.

| $d$ | Certified $\kappa_d$ | $c_{\mathrm{Weyl}}(B_1^d)$ | Perforation $\kappa_d \omega_d / (d^{3/2}\pi)$ |
|----:|--------------------:|----------:|----------------:|
| 2 | $[0.00881462,\, 0.00881907]^*$ | $2.0000$ | $> 3.142 \times 10^{-3,*}$ |
| 3 | $[0.01544678,\, 0.01546236]$ | $3.5343$ | $> 3.963 \times 10^{-3}$ |
| 4 | $[0.02311540,\, 0.02315038]$ | $5.3333$ | $> 4.538 \times 10^{-3}$ |
| 5 | $[0.03164730,\, 0.03171117]$ | $7.3631$ | $> 4.742 \times 10^{-3}$ |
| 6 | $[0.04091901,\, 0.04102227]$ | $9.6000$ | $> 4.579 \times 10^{-3}$ |
| 8 | $[0.06132381,\, 0.06154056]$ | $14.6286$ | $> 3.501 \times 10^{-3}$ |
| 10 | $[0.08377072,\, 0.08415159]$ | $20.3175$ | $> 2.150 \times 10^{-3}$ |
| 20 | $[0.21554491,\, 0.21761876]$ | $56.7546$ | $> 1.979 \times 10^{-5}$ |
| 50 | $[0.66608759,\, 0.68273443]$ | $222.6672$ | $> 1.037 \times 10^{-16}$ |

: Outward-rounded 50-digit enclosures for $\kappa_d$ (`code/verify_all.py`), alongside the sharp Weyl boundary constant $c_{\mathrm{Weyl}}(B_1^d)$ and the explicit radius-ratio-independent cubical perforation constant of Corollary 2. Asterisks ($*$) at $d = 2$ denote the direct untruncated constant $\kappa_2^{\mathrm{dir}} = \frac{2}{225}$ (the truncated enclosure gives $> 3.116 \times 10^{-3}$).

Table 1 makes explicit the gap between our effective lower bound $\kappa_d$ and the sharp two-term Weyl boundary constant $c_{\mathrm{Weyl}}(B_1^d)$: at $d = 2$ the direct constant $\kappa_2^{\mathrm{dir}} = 2/225 \approx 0.00889$ sits roughly two orders of magnitude below $c_{\mathrm{Weyl}}(B_1^2) = 2$, and as $d \to \infty$ the bounded limit $3\pi/4$ trails the $O(d^{3/2})$ growth of $c_{\mathrm{Weyl}}(B_1^d)$, while the perforation constant decays rapidly with $\omega_d$. These numbers confirm that Theorem 2 provides an effective, non-asymptotic uniform margin rather than a sharp two-term constant.

# Proofs of Corollaries 1, 2, and 3 {#sec.corollaries}

*Proof of Corollary 1.* Put $a := L_{0,d} |A_{r,R}^d|$, $C := C(d, r, R)$, and $x_0 := (k/a)^{1/d} > 0$. Setting $\Lambda = \lambda_k^D(A_{r,R}^d)$ in Theorem 2 (with $N_D(A_{r,R}^d, \lambda_k^D) \ge k \ge 1$) gives
$$
x_0^d = \frac{k}{a} < \lambda_k^{(d-1)/2}\bigl(\sqrt{\lambda_k} - C\bigr).
$$
In particular $\sqrt{\lambda_k} > C$. If $x_0 + \frac{C}{d} \le C$, then $\sqrt{\lambda_k} > x_0 + \frac{C}{d}$ immediately. Otherwise put $t := \frac{C}{d x_0} > 0$, so $x_0 + \frac{C}{d} = x_0(1 + t)$ and $(x_0 + \frac{C}{d}) - C = x_0(1 - (d - 1)t) > 0$. By induction on $d \ge 2$ (formalized in Lean 4 as `eigenvalue_surplus_core`),
$$
(1 + t)^{d-1}\bigl(1 - (d - 1)t\bigr) < 1 \qquad (\forall\, t > 0,\; \forall\, d \ge 2).
$$
Indeed, for $d = 2$ this is $1 - t^2 < 1$, and if it holds for $d$, then $(1 + t)(1 - d t) = 1 - (d - 1)t - d t^2 < 1 - (d - 1)t$, so multiplying by $(1 + t)^{d-1} > 0$ gives the $d + 1$ case. Hence
$$
\left(x_0 + \frac{C}{d}\right)^{d-1}\left(x_0 + \frac{C}{d} - C\right) = x_0^d (1 + t)^{d-1}(1 - (d - 1)t) < x_0^d < \lambda_k^{(d-1)/2}\bigl(\sqrt{\lambda_k} - C\bigr).
$$
Because $x \mapsto x^{d-1}(x - C)$ is strictly increasing on $[C, \infty)$, it follows that $\sqrt{\lambda_k^D(A_{r,R}^d)} > x_0 + \frac{C}{d}$. The magnetic case follows identically from Theorem 3. $\square$

*Proof of Corollary 2.* Substitute $C(d, r, R) = \kappa_d / (R(1 - (r/R)^d))$ and $|A_{r,R}^d| = \omega_d R^d (1 - (r/R)^d)$ into [Li26a, Corollary 7.3, eq. (7.2)]:
$$
\frac{C(d, r, R)\, |A_{r,R}^d|}{d^{3/2}\,\pi} = \frac{\kappa_d}{R(1 - (r/R)^d)} \cdot \frac{\omega_d R^d (1 - (r/R)^d)}{d^{3/2}\,\pi} = \frac{\kappa_d\, \omega_d}{d^{3/2}\,\pi}\, R^{d-1}.
$$
The volume factor $1 - (r/R)^d$ cancels identically. By Dirichlet bracketing [Li26a, Corollary 7.3], any disjoint family of cubes with $\sum_{j=1}^M \ell_j^{d-1}$ below this threshold leaves a strictly positive two-term margin for $\Lambda \ge C(d, r, R)^2$, while for $\Lambda < C(d, r, R)^2 < \lambda_1^D(A_{r,R}^d) \le \lambda_1^D(\Omega')$ we have $N_D(\Omega', \Lambda) = 0$. $\square$

*Proof of Corollary 3.* Write $\tilde{a}_j = f\cosh\xi_j$ and $\tilde{b}_j = f\sinh\xi_j$ for the physical semi-axes ($j = 1, 2$). By dilation invariance we first scale the focal half-distance to $f = 1$, working with the normalized semi-axes $a_j = \cosh\xi_j$, $b_j = \sinh\xi_j$, which satisfy $a_j^2 - b_j^2 = 1$, $\rho_2 := b_2 / a_2 = \tanh\xi_2 \in (0, 1)$, and $e_2 = 1/a_2$. Consider the vertical stretch $T(x, y) := (x, y/\rho_2)$. It maps the outer ellipse $(x/a_2)^2 + (y/b_2)^2 < 1$ onto the disk $x^2 + (y')^2 < a_2^2$, and maps the inner ellipse $(x/a_1)^2 + (y/b_1)^2 = 1$ onto $(x/a_1)^2 + (y'/b_1')^2 = 1$ where $b_1' := b_1/\rho_2$. Since $\xi_1 < \xi_2$, we have $\tanh\xi_1 < \tanh\xi_2$, so $b_1' = a_1 \tanh\xi_1/\tanh\xi_2 < a_1$. Hence $(x/a_1)^2 + (y'/b_1')^2 > 1$ implies $x^2 + (y')^2 > (b_1')^2$, i.e., $T(E_{\xi_1,\xi_2}) \subset A_{b_1', a_2}^2$.

For any $u \in H_0^1(E_{\xi_1,\xi_2})$ with $v(x, y') := u(x, \rho_2 y') \in H_0^1(T(E_{\xi_1,\xi_2}))$, changing variables gives
$$
\frac{\int_{E_{\xi_1,\xi_2}} (u_x^2 + u_y^2)\,dx\,dy}{\int_{E_{\xi_1,\xi_2}} u^2\,dx\,dy} = \frac{\int_{T(E_{\xi_1,\xi_2})} (v_x^2 + \rho_2^{-2} v_{y'}^2)\,dx\,dy'}{\int_{T(E_{\xi_1,\xi_2})} v^2\,dx\,dy'} \ge \frac{\int_{T(E_{\xi_1,\xi_2})} |\nabla v|^2\,dx\,dy'}{\int_{T(E_{\xi_1,\xi_2})} v^2\,dx\,dy'},
$$
because $\rho_2 < 1$. By the min-max principle and domain monotonicity $T(E_{\xi_1,\xi_2}) \subset A_{b_1', a_2}^2$, we obtain $\lambda_k^D(E_{\xi_1,\xi_2}) \ge \lambda_k^D(A_{b_1', a_2}^2)$ for every $k \ge 1$, hence $N_D(E_{\xi_1,\xi_2}, \Lambda) \le N_D(A_{b_1', a_2}^2, \Lambda)$ for all $\Lambda \ge 0$.

Applying Theorem 2 ($d = 2$, direct constant $\kappa_2^{\mathrm{dir}} = \frac{2}{225}$) to $A := A_{b_1', a_2}^2$ (where the factor $1 - (b_1'/a_2)^2 = 1 - (b_1/b_2)^2$ cancels from $C(2, b_1', a_2) |A| / (4\pi) = \frac{a_2}{450}$) yields
$$
N_D(E_{\xi_1,\xi_2}, \Lambda) < \frac{|A|}{4\pi}\Lambda - \frac{a_2}{450}\sqrt{\Lambda} = \frac{|E_{\xi_1,\xi_2}|}{4\pi}\Lambda + \frac{|A| - |E_{\xi_1,\xi_2}|}{4\pi}\Lambda - \frac{a_2}{450}\sqrt{\Lambda}
$$
whenever $N_D(E_{\xi_1,\xi_2}, \Lambda) \ge 1$ (and trivially $0 < \frac{|E_{\xi_1,\xi_2}|}{4\pi}\Lambda$ when $N_D = 0, \Lambda > 0$). Finally, using $a_2^2 = b_2^2 + 1$ and $a_1^2 = b_1^2 + 1$, the exact area excess satisfies (formalized in Lean 4 as `confocal_annulus_area_excess_identity` and `confocal_monotone_gap`)
$$
\frac{|A| - |E_{\xi_1,\xi_2}|}{\pi} = \frac{a_2^2}{b_2^2}(b_2^2 - b_1^2) - (a_2 b_2 - a_1 b_1) = \left(1 - \frac{b_1^2}{b_2^2}\right) - \bigl(b_2(a_2 - b_2) - b_1(a_1 - b_1)\bigr) < 1 - \frac{b_1^2}{b_2^2},
$$
because multiplying $b_2(a_2 - b_2) - b_1(a_1 - b_1)$ by $(a_1 + b_1)(a_2 + b_2) > 0$ produces $b_2 a_1 - b_1 a_2 > 0$ (as $(b_2 a_1)^2 - (b_1 a_2)^2 = b_2^2 - b_1^2 > 0$). Therefore $\frac{|A| - |E_{\xi_1,\xi_2}|}{4\pi}\Lambda \le \frac{a_2}{450}\sqrt{\Lambda}$ whenever $\sqrt{\Lambda} \le \frac{4 a_2}{450(1 - (b_1/b_2)^2)}$. Restoring the physical scale $f > 0$ (so $\tilde{\Lambda} = \Lambda / f^2$ and $\tilde{a}_2 = f a_2$, giving $a_2 / f = 1/(\tilde{a}_2 e_2^2)$ and $\tilde{b}_1/\tilde{b}_2 = b_1/b_2$) yields $\tilde{\Lambda} \le \frac{16}{450^2 \tilde{a}_2^2 e_2^4 (1 - (\tilde{b}_1/\tilde{b}_2)^2)^2}$. $\square$

# Independent Formal and Interval Verification {#sec.verification}

Although every theorem in this paper has a complete, self-contained analytic proof, we independently verified its algebraic/combinatorial skeleton and all numerical constants using two complementary mechanical checks:

1. **Standalone Lean 4 formalization (`v4.36.0`, zero Mathlib, zero `sorry`).** The Lean 4 library `PolyaAnnuliTwoTerm` formalizes 17 core theorems across three modules (`Combinatorics.lean`, `PolynomialCerts.lean`, `Assembly.lean`): the hockey-stick identity and spherical-harmonic multiplicity decomposition for all $d \ge 3$ (`sphHarmMult_decomp`, `angular_lifting_fubini`), the paired AM-GM lattice bound (`paired_am_gm_nat`), the homogenized rational/integer polynomial certificates of Lemma 2.4 (`lemmaB_const_le1`, `lemmaB_ramp_le1`, `lemmaB_const_ge1`, `lemmaB_ramp_ge1_resultant`) and Lemma 2.5 for $l \ge 1$ (`lemmaBprime_const_ge1`, `lemmaBprime_W_ge1`, `lemmaBprime_ge1_resultant`, each homogenized over $p, q \in \mathbb{Z}$ with $q > 0$, including all prefactors), the pointwise stretch core (`pointwise_stretch_core`), the thin-shell telescoping quadrature assembly (`telescoping_quadrature_assembly`), the Case 1 ball-comparison assembly (`case1_ball_comparison_assembly`), and the Corollary 1 induction (`eigenvalue_surplus_core`). For Corollary 3, the library also proves the confocal-annulus monotonicity gap `confocal_monotone_gap` and the exact area-excess identity `confocal_annulus_area_excess_identity`. Running `lake build` and `lake env lean -DwarningAsError=true AxiomCheck.lean` succeeds cleanly with zero warnings, zero `sorry`, zero `native_decide`, and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
2. **Outward-rounded 50-digit interval arithmetic (`code/verify_all.py`).** Using `mpmath.iv` at 50 decimal digits of working precision (with zero floating-point comparisons in any certified assertion), `verify_all.py` independently certifies every rational and trigonometric inequality in Sections 2--5: the outer pinch ratio, the ball secant and vertex checks, the Lemma 2.4 ($c_0^2 \le \frac{1}{60}$ and $c_0^2 \ge \frac{1}{60}$) arithmetic bounds, Lemma 2.5 on $[0, \frac{1}{4}]$ (1000 subintervals) plus a 201-point radical cross-check for $l \ge 1$, Lemma 2.6 over 200 subintervals covering $(0, \frac{5}{9}]$, all Cases A--D rational and interval bounds (including both $T > 1$ and $T \in (\frac{3}{4}, 1]$ in Case D.3), the $c_0 = \frac{1}{220} \to c_1 = \frac{1}{450}$ conversion, the universal floor $\kappa_d > \frac{1}{115}$ for $d = 2, 3, 4$ and $d \ge 5$, and every $\kappa_d$ enclosure and cubical perforation constant in Table 1.

The verification architecture therefore partitions the proof into three distinct trust layers. Lean 4 (`v4.36.0`) formally certifies the 17 discrete algebraic, combinatorial, and homogenized polynomial core lemmas in `Combinatorics.lean`, `PolynomialCerts.lean`, and `Assembly.lean`, with zero reliance on Mathlib or `sorry`. The continuous calculus (including the Stieltjes Choquet representation and real-variable monotonicity checks) and the imported spectral reduction and translated-tail results from [Li26a] are proved analytically on paper, with every rational, polynomial, and trigonometric inequality corroborated by 50-digit outward-rounded interval arithmetic in `code/verify_all.py`.

# Concluding remarks {#sec.concluding}

This paper quantifies Section 7.4 of [Li26a] by establishing explicit, non-asymptotic, uniform two-term Dirichlet Polya inequalities for concentric spherical shells in every dimension $d \ge 2$ and every radius ratio $\rho \in (0, 1)$, together with uniform Aharonov-Bohm bounds and explicit eigenvalue and perforation corollaries. Because the proof structurally imports the radial spectral reduction, angular-lifting lemma, translated-tail reduction, inner-branch concavity, and perforation bracketing of Yutian Li's October 2026 preprint [Li26a], the validity of Theorems 1--3 and Corollaries 1--3 is conditional on the correctness of those imported results. The resulting constants ($1/450$, $\kappa_2^{\mathrm{dir}} = 2/225$, and $\kappa_d > 1/115$) are effective lower bounds rather than sharp Weyl boundary constants, trading sharpness for complete uniformity across radius ratios and dimensions while preserving the exact $(R - r)^{-1}$ thin-shell scaling and positive full-ball limit.

The scope of Corollary 3 is likewise narrower than the all-frequency theorems for circular shells and Aharonov-Bohm annuli: the circular-annulus vertical-stretch embedding certifies Polya's inequality on confocal elliptic annuli only across an explicit low-frequency spectral window scaling as $e_2^{-4}$ and $(1 - (b_1/b_2)^2)^{-2}$, not at arbitrarily large frequencies. Across the entire paper, Lean 4 certification covers the discrete algebraic, combinatorial, and polynomial cores, while the continuous analysis rests on the written proof and 50-digit interval arithmetic corroboration.

# Code and data {#sec.code .unnumbered}

All verification scripts (`code/verify_all.py`, `code/make_figures.py`), interval outputs (`results/verification_summary.json`), and the standalone Lean 4 (`v4.36.0`) formalization (`lean/PolyaAnnuliTwoTerm/`) accompany this manuscript.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.references .unnumbered}

- **[DS26]** G. Dai and Y. Sun, *Polya's conjecture for Neumann eigenvalues of annuli*, preprint, arXiv:2610.05146v2 (16 October 2026).
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Polya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), 129--169, doi:10.1007/s00222-023-01198-1.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Polya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. (2) **113** (2026), no. 2, e70425, doi:10.1112/jlms.70425 (arXiv:2505.21737v2).
- **[GJWY26]** J. Guo, T. Jiang, Z. Wang, and X. Yang, *Bessel functions and Weyl's law for balls and spherical shells*, Adv. Math. **484** (2026), 110715, doi:10.1016/j.aim.2025.110715 (arXiv:2412.14059v1).
- **[GMWW21]** J. Guo, W. Muller, W. Wang, and Z. Wang, *The Weyl formula for planar annuli*, J. Funct. Anal. **281** (2021), no. 4, 109063, doi:10.1016/j.jfa.2021.109063.
- **[GMWZ26]** J. Guo, C. Miao, W. Wang, and G. Zhan, *Improvement of Polya's conjecture for balls and cylinders*, Sci. China Math. (2026), doi:10.1007/s11425-026-2637-2 (arXiv:2511.17050v2).
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531--545, doi:10.1006/jfan.1997.3155.
- **[Li26a]** Y. Li, *Polya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, preprint, arXiv:2610.27707v1 (20 October 2026).
- **[Li26b]** Y. Li, *Polya's conjecture for Neumann eigenvalues of spherical shells*, preprint, arXiv:2610.31464v1 (22 October 2026).
- **[Pol61]** G. Polya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419--433, doi:10.1112/plms/s3-11.1.419.
- **[TW26]** Q. Tang and Z. Wang, *Strict Dirichlet Polya inequality for simply connected planar domains*, preprint, arXiv:2610.13139v1 (9 October 2026).

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (20 December 2026).** Clarified the structural dependence of Theorems 1--3 and Corollaries 1--3 on the October 2026 preprint [Li26a], explicitly framed the constants ($1/450$, $\kappa_2^{\mathrm{dir}} = 2/225$, $\kappa_d > 1/115$) as effective rather than sharp compared with $c_{\mathrm{Weyl}}(B_1^d)$, clarified the low-frequency scope of Corollary 3, and delineated the three-layer trust boundary between Lean 4 algebraic/combinatorial cores, 50-digit interval arithmetic, and the written analytic proof. Added the canonical Page-1 ORCID line, Pandoc caption and post-table discussion for Table 1, closing prose for Sections 4 and 7, Concluding remarks, and pinned figure placement; renamed local tactic binders in `lean/PolyaAnnuliTwoTerm/PolynomialCerts.lean` without altering any theorem statement, and rebuilt both PDFs. No theorem, constant, or interval certificate changed.

**Version 1.0.1 (9 December 2026).** Added the Zenodo Concept DOI (`10.5281/zenodo.24991178`) to the manuscript, metadata, and repository records.

**Version 1.0 (9 December 2026).** Initial public release.
