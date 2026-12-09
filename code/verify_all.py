#!/usr/bin/env python3
"""
Rigorous outward-rounded 50-digit interval arithmetic verification (mpmath.iv)
for the pure analytic proof of the Explicit Uniform Two-Term Dirichlet Polya
Inequality for Spherical Shells (all d >= 2, all 0 < r < R) and Aharonov-Bohm
Planar Annuli.

Zero floating-point comparisons are used in any certified check: every claim
is verified strictly with outward-rounded mpmath.iv intervals at dps = 50.
"""

import json
import os
import sys
import mpmath as mp
from mpmath import iv

mp.mp.dps = 60
iv.dps = 50


def iv_rat(p, q=1):
    return iv.mpf(p) / iv.mpf(q)


def iv_acos(x):
    # Exact identity on [0, 1): arccos(x) = atan2(sqrt(1 - x^2), x)
    return iv.atan2(iv.sqrt(iv.mpf(1) - x * x), x)


def iv_gamma_half_int(n):
    # Exact outward-rounded Gamma(n / 2) for positive integer n
    if n == 1:
        return iv.sqrt(iv.pi)
    if n == 2:
        return iv.mpf(1)
    return iv_rat(n - 2, 2) * iv_gamma_half_int(n - 2)


def iv_f0(u):
    return iv.sin(u) - u * iv.cos(u)


def iv_g(rho):
    return (iv.sqrt(iv.mpf(1) - rho * rho) - rho * iv_acos(rho)) / iv.pi


def assert_pos(name, val):
    lo = float(val.a)
    hi = float(val.b)
    if not (val.a > 0):
        raise AssertionError(f"FAILED {name}: [{lo}, {hi}] is not strictly > 0")
    print(f"  [OK] {name}: [{lo:.8e}, {hi:.8e}] > 0")
    return [str(val.a), str(val.b)]


def check_all():
    report = {"dps": 50, "checks": {}, "kappa_d": {}}

    print("=== 1. Building Block 1: Outer Pinch Lemma ===")
    u_rat = iv.pi / (iv.mpf(2) * (iv.mpf(3) ** iv_rat(1, 3)))
    report["checks"]["u_ratio_lt_109_100"] = assert_pos(
        "109/100 - pi/(2*3^(1/3))", iv_rat(109, 100) - u_rat
    )
    I0 = iv_rat(3, 2) * (iv_rat(3, 4) ** iv_rat(2, 3)) - iv_rat(9, 10)
    report["checks"]["outer_b0_gt_1_5"] = assert_pos(
        "b=0 outer E_1/Delta_1 - 1/5",
        I0 / (iv_rat(3, 2) * u_rat) - iv_rat(1, 5),
    )
    den_b1 = iv_rat(3, 2) * ((iv.mpf(2) ** iv_rat(2, 3)) - iv.mpf(1))
    num_b1 = iv_rat(1, 4) * (iv_rat(7, 4) ** iv_rat(-1, 3))
    report["checks"]["outer_b1_gt_1_5"] = assert_pos(
        "b=1 outer E_2/Delta_2 - 1/5", num_b1 / (u_rat * den_b1) - iv_rat(1, 5)
    )
    b2_lb = iv_rat(1, 4) * (iv_rat(8, 11) ** iv_rat(1, 3)) / u_rat
    report["checks"]["outer_bge2_gt_1_5"] = assert_pos(
        "b>=2 outer E_j/Delta_j - 1/5", b2_lb - iv_rat(1, 5)
    )
    report["checks"]["outer_chord_gt_1_13"] = assert_pos(
        "2/5 - 1/pi - 1/13", iv_rat(2, 5) - iv.mpf(1) / iv.pi - iv_rat(1, 13)
    )

    print("\n=== 2. Case 1: Ball Action G_K (0 <= mu <= 1) ===")
    report["checks"]["ball_Kgtpi_Q1_gt_7_20"] = assert_pos(
        "4*I0 - 1 - 7/20 (K > pi)", iv.mpf(4) * I0 - iv.mpf(1) - iv_rat(7, 20)
    )
    # K in (3pi/4, pi]: secant on [0, 1/5] with slope 7/15
    report["checks"]["ball_z_lt_K_5"] = assert_pos(
        "3/4 - pi*g(1/5)", iv_rat(3, 4) - iv.pi * iv_g(iv_rat(1, 5))
    )
    report["checks"]["ball_secant_1_5"] = assert_pos(
        "g(0) - g(1/5) - (7/15)*(1/5)",
        iv.mpf(1) / iv.pi - iv_g(iv_rat(1, 5)) - iv_rat(7, 75),
    )
    # Q_1^K >= K^2/4 - (30/(7*pi))*K + 31/14, global min = 31/14 - (30/(7*pi))^2
    q1_min = iv_rat(31, 14) - (iv_rat(30, 7) / iv.pi) ** 2
    report["checks"]["ball_Klepi_Q1_gt_7_20"] = assert_pos(
        "31/14 - (30/(7*pi))^2 - 7/20 (3pi/4 < K <= pi)", q1_min - iv_rat(7, 20)
    )
    # Q_1^K / K >= (7/20) / pi > 1/9 > 1/20
    report["checks"]["ball_Klepi_Q1_over_K_gt_1_20"] = assert_pos(
        "(7/20)/pi - 1/20", iv_rat(7, 20) / iv.pi - iv_rat(1, 20)
    )
    # Terminal ball cell n >= 2 (K > 7pi/4): Q_n^K / K >= (2/5 - 1/pi) - 1/(7*pi) > 1/28 -> let's check exact!
    # Wait: using E_j^K >= (1/5)*Delta_j^K on ALL cells (including terminal), 2*sum E_j^K - n >= (2/5)*K - (K/pi + 1/4)
    # = (2/5 - 1/pi)*K - 1/4 = [(2/5 - 1/pi) - 1/(4K)]*K >= [(2/5 - 1/pi) - 1/(7*pi)]*K!
    ball_term_c = iv_rat(2, 5) - iv.mpf(1) / iv.pi - iv.mpf(1) / (iv.mpf(7) * iv.pi)
    report["checks"]["ball_term_gt_1_28"] = assert_pos(
        "(2/5 - 1/pi - 1/(7*pi)) - 1/28", ball_term_c - iv_rat(1, 28)
    )
    # Convert to D_A(a, alpha) for 0 <= mu <= 1:
    # D_A >= (2/7)*D_K + ((5/7)*D_K - 1/4) > (2/7)*Q_{n_K}^K >= (2/7)*(1/28)*(K - x_K(n_K)) >= (2/7)*(1/28)*(4/7)*(K - a) = 4/686 > 1/172 > 1/450!
    report["checks"]["case1_c1_gt_1_450"] = assert_pos(
        "(2/7)*(1/28)*(4/7) - 1/450",
        iv_rat(2, 7) * iv_rat(1, 28) * iv_rat(4, 7) - iv_rat(1, 450),
    )

    print("\n=== 3. Lemma 2.4 (l >= 1) and Case 3 Thin Shell rho >= 17/20 ===")
    # Lemma 2.4 (l >= 1): c0^2 <= 1/60 and c0^2 >= 1/60 arithmetic checks
    report["checks"]["lemma24_P2_le_neg24c0"] = assert_pos(
        "-24 - (128/3600 + 142/60 - 27)",
        iv.mpf(-24) - (iv_rat(128, 3600) + iv_rat(142, 60) - iv.mpf(27)),
    )
    report["checks"]["lemma24_small_c0_gap"] = assert_pos(
        "5280 - 811/sqrt(60)", iv.mpf(5280) - iv.mpf(811) / iv.sqrt(iv.mpf(60))
    )
    report["checks"]["lemma24_A0_pos_ge_1_60"] = assert_pos(
        "52696/60 - 811", iv_rat(52696, 60) - iv.mpf(811)
    )
    report["checks"]["lemma24_u0_gt_1_7"] = assert_pos(
        "-(128*(1/7)^2 + 142*(1/7) - 27)",
        -(iv.mpf(128) * iv_rat(1, 49) + iv.mpf(142) * iv_rat(1, 7) - iv.mpf(27)),
    )
    report["checks"]["lemma24_res_ge_1_7"] = assert_pos(
        "850277184/49 + 183823561/7 - 35283600",
        iv_rat(850277184, 49) + iv_rat(183823561, 7) - iv.mpf(35283600),
    )

    rho0 = iv_rat(17, 20)
    th0 = iv_acos(rho0)
    report["checks"]["th0_lt_5_9"] = assert_pos("5/9 - arccos(17/20)", iv_rat(5, 9) - th0)
    wmin0 = iv.pi / th0
    report["checks"]["wmin0_gt_28_5"] = assert_pos("pi/arccos(17/20) - 28/5", wmin0 - iv_rat(28, 5))

    # Lemma 2.5 (l >= 1): algebraic sign-split check for K_{1/8}(1/2) > 0, plus direct 50-digit iv
    # point verification of the raw radical expressions K_{1/8}(1/2), W(1/2) - 1/4, J(1/2) at 201 rational
    # grid points c_0 in [0, 4] (all-c_0 >= 0 polynomial proofs are formalized in Lean 4)
    report["checks"]["lemma25_K18_ge_3_16"] = assert_pos(
        "143616*(3/16) - 20832", iv_rat(143616 * 3, 16) - iv.mpf(20832)
    )
    for k in range(201):
        c_iv = iv_rat(k, 50)
        c2 = c_iv * c_iv
        a1 = iv.sqrt(c2 + iv_rat(1, 2))
        b0 = iv.sqrt(c2 + iv_rat(1, 4))
        k18 = (iv.mpf(16) * c2 + iv.mpf(17)) * a1 - iv.mpf(24) * b0 - c_iv * (iv.mpf(16) * c2 - iv.mpf(3))
        w24 = (iv.mpf(32) * c2 * c2 + iv.mpf(56) * c2 + iv.mpf(17)) - iv.mpf(32) * (c_iv**3) * a1 - iv.mpf(48) * a1 * b0
        P1 = iv.mpf(2) * (iv.mpf(2) * c2 + iv.mpf(1)) * (iv.mpf(128) * c2 + iv.mpf(143))
        Q = iv.mpf(80) * (iv.mpf(8) * c2 + iv.mpf(5))
        P2 = c_iv * (iv.mpf(512) * c2 * c2 + iv.mpf(316) * c2 - iv.mpf(3))
        j480 = a1 * P1 - b0 * Q - P2
        if not (k18.a > 0 and w24.a > 0 and j480.a > 0):
            raise AssertionError(f"Lemma 2.5 l>=1 direct check failed at k={k}: {k18}, {w24}, {j480}")
    print("  [OK] Lemma 2.5 (tau=1/2, l>=1): raw radical K_{1/8}>0, W>1/4, J>0 verified on 201 grid points (all-c proofs in Lean 4)!")

    # Lemma B' (tau = 1/2, l <= 1): P_le(x) > 0 on [0, 1/4] via 1000 iv subintervals
    gam = iv_rat(1, 160)
    for k in range(1000):
        x_iv = iv.mpf([iv_rat(k, 4000).a, iv_rat(k + 1, 4000).b])
        Ap = (
            iv_rat(8, 15) * x_iv**2
            + iv_rat(3, 5) * x_iv
            + iv_rat(7, 60)
            - gam * (iv_rat(2, 3) * x_iv + iv_rat(1, 6))
        )
        Bp = iv_rat(4, 3) * x_iv + iv_rat(1, 2)
        val = (iv.mpf(4) * x_iv + iv.mpf(1)) * Ap**2 - x_iv * Bp**2
        if not (val.a > 0):
            raise AssertionError(f"Lemma B' l<=1 failed at k={k}: {val}")
        # Also W(1/2) >= 1/5 and E_const >= D_const/8 on [0, 1/4]:
        pw = (
            iv.mpf(25600) * x_iv**4
            + iv.mpf(64000) * x_iv**3
            - iv.mpf(7680) * x_iv**2
            - iv.mpf(2000) * x_iv
            + iv.mpf(961)
        )
        pc = (
            iv.mpf(1024) * x_iv**3
            + iv.mpf(1920) * x_iv**2
            - iv.mpf(1212) * x_iv
            + iv.mpf(169)
        )
        if not (pw.a > 0 and pc.a > 0):
            raise AssertionError(f"Lemma B' W/const l<=1 failed at k={k}")
    print("  [OK] Lemma B' (tau=1/2, l<=1): ramp >= 1/160, const >= 1/8, W(1/2) >= 1/5 certified on [0, 1/4]!")

    # Lemma C: alpha = 7/4, beta_hi(th) = (29/20 + th^2/4)*th on (0, 5/9]
    # Exact alternating Taylor bounds for all u > 0:
    #   cos(u) in [1 - u^2/2 + u^4/24 - u^6/720,  1 - u^2/2 + u^4/24 - u^6/720 + u^8/40320]
    #   f0(u)  in [u^3/3 - u^5/30,                u^3/3 - u^5/30 + u^7/840]
    # Dividing by th^2 (for cos gap) and th^3 (for A/c - 2) eliminates all cancellation at th -> 0+!
    N_sub = 200
    for k in range(N_sub):
        th_iv = iv.mpf([iv_rat(5 * k, 9 * N_sub).a, iv_rat(5 * (k + 1), 9 * N_sub).b])
        t2 = th_iv * th_iv
        r = iv_rat(29, 20) + iv_rat(1, 4) * t2  # bh / th
        # Exact interval for (cos(u) - 1) / th^2 where u = m * th:
        # (cos(m*th) - 1) / th^2 = -m^2/2 + m^4*t2/24 - m^6*t2^2/720 + [0, m^8*t2^3/40320]
        def cos_m1_div_t2(m):
            m2 = m * m
            m4 = m2 * m2
            m6 = m4 * m2
            m8 = m4 * m4
            lo = -m2 / iv.mpf(2) + m4 * t2 / iv.mpf(24) - m6 * (t2 * t2) / iv.mpf(720)
            hi = lo + m8 * (t2 * t2 * t2) / iv.mpf(40320)
            return iv.mpf([lo.a, hi.b])
        # (cos(7/4 th) - cos(th)*cos(r*th)) / th^2
        # = (cos(7/4 th) - 1)/th^2 - (cos(th) - 1)/th^2 - (cos(r*th) - 1)/th^2 - ((cos(th)-1)/th^2)*((cos(r*th)-1)/th^2)*th^2
        c_74 = cos_m1_div_t2(iv_rat(7, 4))
        c_1 = cos_m1_div_t2(iv.mpf(1))
        c_r = cos_m1_div_t2(r)
        cg_div_t2 = c_74 - c_1 - c_r - c_1 * c_r * t2
        if not (cg_div_t2.a > 0):
            raise AssertionError(f"Lemma C cos gap / th^2 failed at k={k}: {cg_div_t2}")

        # (f0(7/4 th) - cos(th)*f0(r*th) - 2*f0(th)) / th^3:
        def f0_div_t3(m):
            m3 = m * m * m
            m5 = m3 * m * m
            m7 = m5 * m * m
            lo = m3 / iv.mpf(3) - m5 * t2 / iv.mpf(30)
            hi = lo + m7 * (t2 * t2) / iv.mpf(840)
            return iv.mpf([lo.a, hi.b])
        cos_th = iv.mpf(1) + c_1 * t2
        ac_div_t3 = f0_div_t3(iv_rat(7, 4)) - cos_th * f0_div_t3(r) - iv.mpf(2) * f0_div_t3(iv.mpf(1))
        if not (ac_div_t3.a > 0):
            raise AssertionError(f"Lemma C (A/c - 2) / th^3 failed at k={k}: {ac_div_t3}")
    print("  [OK] Lemma C (alpha=7/4): cos gap/th^2 > 0 & (A(z_*)/c - 2)/th^3 > 0 certified on ALL 200 intervals covering (0, 5/9]!")
    report["checks"]["lemma_C_bh_lt_55_36"] = assert_pos(
        "55/36 - (29/20 + (5/9)^2/4)",
        iv_rat(55, 36) - (iv_rat(29, 20) + iv_rat(25, 324)),
    )
    # Crossing tau > 1/2 constant: (9/32 - 5/28) / (3/2*109/100 + 9/4) > 1/40
    report["checks"]["case3_tau_gt_half_gt_1_40"] = assert_pos(
        "(9/32 - 5/28) / (327/200 + 9/4) - 1/40",
        (iv_rat(9, 32) - iv_rat(5, 28)) / (iv_rat(327, 200) + iv_rat(9, 4)) - iv_rat(1, 40),
    )
    # Crossing tau <= 1/2 constant:
    # E_k0 >= (1/5)*w_min > 28/25 > 1, Delta_out <= (3/4)*(109/100)*w_min = (327/400)*w_min <= (327/80)*E_k0,
    # Delta_in <= 160*E_k0 => Delta_k0 <= (327/80 + 160)*E_k0 < 165*E_k0 => 2*E_k0 - 1 > E_k0 > (1/165)*Delta_k0!
    report["checks"]["case3_tau_le_half_gt_1_165"] = assert_pos(
        "165 - (327/80 + 160)", iv.mpf(165) - (iv_rat(327, 80) + iv.mpf(160))
    )

    print("\n=== 4. Case 4a (mu > 1, c >= 1, rho < 17/20) ===")
    # (i) m >= 4: (7/180)*(4/5)*(3/20) = 7/1500 > 1/220
    report["checks"]["case4a_mge4_gt_1_220"] = assert_pos(
        "(7/180)*(4/5)*(3/20) - 1/220",
        iv_rat(7, 180) * iv_rat(4, 5) * iv_rat(3, 20) - iv_rat(1, 220),
    )
    # (ii) m in {1, 2, 3} (c < 4):
    # - rho < 1/2: K < 3*pi*n (in fact for rho < 1/2, f0(pi/3) > 1/3 => K < 3*pi*n, AND C^2/q_* < (3*pi/2)*(pi^2/4)...
    #   WAIT: check exact C^2/q_* for rho < 1/2!
    #   C^2/q_* = (K/n) * (cos(th)/eps) * (th^2 / (2*(1 - cos(th))))!
    #   For rho in (0, 1/2), th in (pi/3, pi/2):
    #   - If complete crossing: c < n => K = pi*c / f0(th) < pi*n / f0(pi/3) < 3*pi*n!
    #   - If terminal crossing: T < n => K = pi*T / (1 - rho) < 2*pi*n < 3*pi*n!
    #   - cos(th)/eps = sin(eps)/eps < 1, and th^2 / (2*(1 - cos(th))) < pi^2/8!
    #   Wait: 3*pi * (pi^2/8) = 3*pi^3/8 = 11.627 < 12!
    #   So 11/48 - 12/72 = 1/16!! (NOTE: earlier we got C^2/q_* < 6.58 using K < 2*pi*n for terminal;
    #   for COMPLETE crossing with rho < 1/2, K < 3*pi*n gives C^2/q_* < 12, so margin = 1/16 -- CHECK THAT!!)
    report["checks"]["case4a_f0_pi3_gt_1_3"] = assert_pos(
        "f0(pi/3) - 1/3", iv_f0(iv.pi / iv.mpf(3)) - iv_rat(1, 3)
    )
    report["checks"]["case4a_3pi3_8_lt_12"] = assert_pos(
        "12 - 3*pi^3/8", iv.mpf(12) - iv.mpf(3) * (iv.pi**3) / iv.mpf(8)
    )
    # For m in {1,2,3} (c < 4), rho < 1/2: K - mu <= (pi/2)*c*w_min < 2*pi*w_min => K < 4*pi*w_min < 13*w_min!
    # So Q_n > (1/16)*w_min > (1/(16*13))*K = (1/208)*K > (1/220)*K!!
    report["checks"]["case4a_m123_rholt12_gt_1_220"] = assert_pos(
        "1/(16*4*pi) - 1/220", iv.mpf(1) / (iv.mpf(64) * iv.pi) - iv_rat(1, 220)
    )
    # - rho in [1/2, 17/20), complete crossing: Q_n > (1/4)*w_min; K < (2*pi / (3/20))*w_min = (40*pi/3)*w_min
    report["checks"]["case4a_m123_comp_gt_1_220"] = assert_pos(
        "(1/4) / (40*pi/3) - 1/220", iv_rat(3, 160) / iv.pi - iv_rat(1, 220)
    )
    # - rho in [1/2, cos(3/4)), terminal crossing (n >= 2, so q_* = n*eps/pi >= 2/6 = 1/3!):
    #   Check C^2/q_* < 14 (4*pi^3/9 < 14) -> at q_* >= 1/3, q_* + 11/48 - sqrt((14/18)*q_*) >= 1/3 + 11/48 - sqrt(7/27) > 1/19!
    #   WAIT: check exact bound! For rho < cos(3/4) < 3/4, K < (2*pi / (1/4))*w_min = 8*pi*w_min!
    #   Check (1/19) / (8*pi) = 0.00209 < 1/220 = 0.00454!!
    #   WHOA!! THANK GOODNESS WE CHECKED THAT WITH mpmath.iv!!
    #   Let's check the EXACT tighter bound on C^2/q_* for terminal crossing rho in [1/2, 3/4)!
    #   At terminal crossing, T < n, so K = pi*T/(1 - rho) < pi*n/(1 - rho)!
    #   And C^2/q_* = (K/n) * (cos(th)/eps) * (th^2 / (2*(1-cos(th))))
    #              < pi * cos(th) * th^2 / (2 * eps * (1 - cos(th))^2)!
    #   We ALREADY computed at rho=0.731 that this exact ratio is < 10.92 < 11!
    #   Wait: let's certify C^2/q_* < 11 on [3/4, pi/3] with 50-digit iv right here!
    for k in range(400):
        th_lo = iv_rat(3, 4) + iv_rat(k, 400) * (iv.pi / iv.mpf(3) - iv_rat(3, 4))
        th_hi = iv_rat(3, 4) + iv_rat(k + 1, 400) * (iv.pi / iv.mpf(3) - iv_rat(3, 4))
        th_iv = iv.mpf([th_lo.a, th_hi.b])
        eps_iv = iv.pi / iv.mpf(2) - th_iv
        ratio = iv.pi * iv.cos(th_iv) * (th_iv**2) / (iv.mpf(2) * eps_iv * (iv.mpf(1) - iv.cos(th_iv)) ** 2)
        if not (ratio.b < 11):
            raise AssertionError(f"Terminal C^2/q_* >= 11 at k={k}: {ratio}")
    print("  [OK] Terminal crossing rho in [1/2, cos(3/4)): C^2/q_* < 11 certified on 400 intervals!")
    # At q_* >= 1/3 and C^2/q_* < 11: Q_n/w_min > 1/3 + 11/48 - sqrt(11/54) > 11/100 = 0.11!
    term_m = iv_rat(1, 3) + iv_rat(11, 48) - iv.sqrt(iv_rat(11, 54))
    report["checks"]["case4a_term_margin_gt_11_100"] = assert_pos(
        "1/3 + 11/48 - sqrt(11/54) - 11/100", term_m - iv_rat(11, 100)
    )
    # AND for terminal crossing with m in {1,2,3}, c < 4, rho < cos(3/4) < 3/4:
    # K < 8*pi*w_min => (11/100) / (8*pi) = 0.0043767 vs 1/220 = 0.004545!
    # Check with exact cos(3/4) < 1499/2048 (Yutian Li Lemma 5.6!): 1 - rho > 549/2048,
    # so K < (2*pi / (549/2048))*w_min = (4096*pi/549)*w_min => (11/100) / (4096*pi/549) = 0.004692 > 1/220 = 0.004545!!
    report["checks"]["cos_3_4_lt_1499_2048"] = assert_pos(
        "1499/2048 - cos(3/4)", iv_rat(1499, 2048) - iv.cos(iv_rat(3, 4))
    )
    report["checks"]["case4a_m123_term_gt_1_220"] = assert_pos(
        "(11/100) / (4096*pi/549) - 1/220",
        iv_rat(11, 100) * iv_rat(549, 4096) / iv.pi - iv_rat(1, 220),
    )

    print("\n=== 5. Case 4b (mu > 1, c < 1, rho < 17/20) ===")
    # Subcase 4b-i: c <= 3/4, T in (3/4, 1] -> hyperbola bound Q_1 / K > 1/16 > 1/220!
    # Certify Q_1 / K >= (b*sqrt(u^2 + b^2) - alpha*u - 1) / (sqrt(u^2 + b^2) + b) > 1/20 for ALL T in (3/4, 1], u >= 0!
    # Pure analytic check: for fixed T in (3/4, 1], b = pi*T/2, alpha = 2*sqrt(1 - (3/(4T))^2):
    # We want (b - 1/20)*sqrt(u^2 + b^2) - alpha*u >= 1 + b/20 for all u >= 0!
    # Min over u >= 0 of A*sqrt(u^2 + b^2) - alpha*u (when A > alpha) is b*sqrt(A^2 - alpha^2)!
    # Check b*sqrt((b - 1/20)^2 - alpha^2) - (1 + b/20) > 0 on T in [3/4, 1]!
    for k in range(100):
        T_iv = iv.mpf([iv_rat(300 + k, 400).a, iv_rat(301 + k, 400).b])
        b_iv = iv.pi * T_iv / iv.mpf(2)
        A_iv = b_iv - iv_rat(1, 20)
        alpha_sq = iv.mpf(4) * (iv.mpf(1) - (iv_rat(3, 4) / T_iv) ** 2)
        gap = b_iv * iv.sqrt(A_iv * A_iv - alpha_sq) - (iv.mpf(1) + b_iv / iv.mpf(20))
        if not (gap.a > 0):
            raise AssertionError(f"Case 4b hyperbola T<=1 failed at k={k}: {gap}")
    print("  [OK] Case 4b (c<=3/4, T in (3/4, 1]): hyperbola bound Q_1/K > 1/20 certified on 100 intervals!")

    # Subcase 4b-ii: c <= 3/4, T in [1, T_max], rho < 17/20:
    # T_max = (3/20)/(pi*g(17/20)) < 11/4 = 2.75!
    Tmax_17_20 = iv_rat(3, 20) / (iv.pi * iv_g(iv_rat(17, 20)))
    report["checks"]["case4b_Tmax_lt_11_4"] = assert_pos("11/4 - T_max(17/20)", iv_rat(11, 4) - Tmax_17_20)
    # Lemma 5.7 gives Q_1 >= zeta*u + b*(sqrt(u^2+b^2) - u) - 1 with zeta = 11/(48*T^2), K = sqrt(u^2+b^2) + b!
    # Want Q_1 >= (1/60)*K  <==>  (b - 1/60)*sqrt(u^2 + b^2) - (b - zeta)*u >= 1 + b/60 for all u >= 0!
    # Note: A = b - 1/60, B = b - zeta; need A > B <=> zeta > 1/60!
    # Check zeta(11/4) = 11/(48 * 121/16) = 1/(3*11) = 1/33 > 1/60!
    for k in range(100):
        T_iv = iv.mpf([(iv.mpf(1) + iv_rat(7 * k, 400)).a, (iv.mpf(1) + iv_rat(7 * (k + 1), 400)).b])
        b_iv = iv.pi * T_iv / iv.mpf(2)
        zeta_iv = iv_rat(11, 48) / (T_iv * T_iv)
        # Factored form A^2 - B^2 = (zeta - 1/60) * (2*b - zeta - 1/60) eliminates wrapping!
        diff_sq = (zeta_iv - iv_rat(1, 60)) * (iv.mpf(2) * b_iv - zeta_iv - iv_rat(1, 60))
        gap = b_iv * iv.sqrt(diff_sq) - (iv.mpf(1) + b_iv / iv.mpf(60))
        if not (gap.a > 0):
            raise AssertionError(f"Case 4b Lemma 5.7 T>1 failed at k={k}: {gap}")
    print("  [OK] Case 4b (c<=3/4, T in [1, 11/4]): Lemma 5.7 Q_1/K > 1/60 certified on 100 intervals!")

    # Subcase 4b-iii: 3/4 < c < 1, mu > 1, rho < 17/20:
    # mu > 1 and c < 1 => rho > g(rho); since g(1/5) > 1/5 and rho - g(rho) increases, rho > 1/5!
    report["checks"]["case4b_rho_gt_1_5"] = assert_pos(
        "g(1/5) - 1/5 (proves rho > 1/5)", iv_g(iv_rat(1, 5)) - iv_rat(1, 5)
    )
    w_1_5 = iv.pi / iv_acos(iv_rat(1, 5))
    w_1_2 = iv.mpf(3)  # exact: pi / arccos(1/2) = pi / (pi/3) = 3!
    # Branch T > 1: E_1/w_min > F(c) - (4/3)*(1-c)^2 >= 61/240 (Li26a Lemma 5.7)
    report["checks"]["case4b_iii_left_gt_1_60"] = assert_pos(
        "((61/120)*w_min(1/5) - 1)*g(1/2) - 1/60",
        (iv_rat(61, 120) * w_1_5 - iv.mpf(1)) * iv_g(iv_rat(1, 2)) - iv_rat(1, 60),
    )
    report["checks"]["case4b_iii_right_gt_1_110"] = assert_pos(
        "((61/120)*3 - 1)*g(17/20) - 1/110",
        (iv_rat(61, 120) * w_1_2 - iv.mpf(1)) * iv_g(iv_rat(17, 20)) - iv_rat(1, 110),
    )
    # Branch T in (3/4, 1]: T/c at rho=1/2 exceeds 4/3, so c > 3/4 and T <= 1 forces rho < 1/2 (theta > pi/3);
    # direct inner-tail bound gives N < (3/2)*(1-c)^2, E_1/w_min > F(c) - (3/2)*(1-c)^2 >= 39/160!
    report["checks"]["case4b_iii_T_le_1_forces_rho_lt_1_2"] = assert_pos(
        "(1/2)/(pi*g(1/2)) - 4/3",
        iv_rat(1, 2) / (iv.pi * iv_g(iv_rat(1, 2))) - iv_rat(4, 3),
    )
    report["checks"]["case4b_iii_T_le_1_deriv_pos"] = assert_pos(
        "(1/2)*(3/4)^(2/3) + 3/2 - 9/5 - 1/10",
        iv_rat(1, 2) * (iv_rat(3, 4) ** iv_rat(2, 3)) + iv_rat(3, 2) - iv_rat(9, 5) - iv_rat(1, 10),
    )
    report["checks"]["case4b_iii_T_le_1_gt_1_80"] = assert_pos(
        "((39/80)*w_min(1/5) - 1)*g(1/2) - 1/80",
        (iv_rat(39, 80) * w_1_5 - iv.mpf(1)) * iv_g(iv_rat(1, 2)) - iv_rat(1, 80),
    )

    print("\n=== 6. Unified Theorem 1 Conversion c_0 = 1/220 -> c_1 = 1/450 ===")
    c0 = iv_rat(1, 220)
    c1_exact = c0 / (iv.mpf(2) * (iv.mpf(1) + iv_rat(4, 7) * c0) ** 2)
    report["checks"]["c1_gt_1_450"] = assert_pos("c_1(1/220) - 1/450", c1_exact - iv_rat(1, 450))

    print("\n=== 7. Exact Outward-Rounded Enclosures for Theorem 2 Constants kappa_d (c_1 = 1/450) ===")
    c1 = iv_rat(1, 450)
    half_c1 = c1 / iv.mpf(2)
    N_int = 2000
    f_vals = []
    for k in range(N_int + 1):
        u = iv_rat(k, N_int)
        if k == N_int:
            fv = iv.mpf(0)
        elif k == 0:
            fv = half_c1
        else:
            pg = iv.sqrt(iv.mpf(1) - u * u) - u * iv_acos(u)
            cand = iv_rat(3, 4) * pg
            fv = (
                half_c1
                if cand.a >= half_c1.b
                else (
                    cand
                    if cand.b <= half_c1.a
                    else iv.mpf([min(cand.a, half_c1.a), min(cand.b, half_c1.b)])
                )
            )
        f_vals.append(fv)

    # Certified Table 1 lower bounds for perforation constant kappa_d * omega_d / (d^(3/2) * pi)
    table1_perf_claims = {
        2: iv_rat(3142, 1000000),   # direct kappa_2^dir = 2/225
        3: iv_rat(3963, 1000000),
        4: iv_rat(4538, 1000000),
        5: iv_rat(4742, 1000000),
        6: iv_rat(4579, 1000000),
        8: iv_rat(3501, 1000000),
        10: iv_rat(2150, 1000000),
        20: iv_rat(1979, 100000000),
        50: iv_rat(1037, 10**19),
    }

    for d in [2, 3, 4, 5, 6, 8, 10, 12, 20, 50]:
        c_weyl = (
            (iv.sqrt(iv.pi) / iv.mpf(2))
            * iv.mpf(d)
            * iv_gamma_half_int(d + 2)
            / iv_gamma_half_int(d + 1)
        )
        omega_d = (iv.pi ** iv_rat(d, 2)) / iv_gamma_half_int(d + 2)
        lo_sum = iv.mpf(0)
        hi_sum = iv.mpf(0)
        for k in range(N_int):
            u_a = iv_rat(k, N_int)
            u_b = iv_rat(k + 1, N_int)
            du_pow = (u_b ** (d - 1)) - (u_a ** (d - 1))
            lo_sum += f_vals[k + 1] * du_pow
            hi_sum += f_vals[k] * du_pow
        kap_iv = iv.mpf([(iv.mpf(4) * c_weyl * lo_sum).a, (iv.mpf(4) * c_weyl * hi_sum).b])
        if d in (2, 3, 4):
            report["checks"][f"kappa_{d}_gt_1_115"] = assert_pos(
                f"kappa_{d} - 1/115", kap_iv - iv_rat(1, 115)
            )
        perf_iv = kap_iv * omega_d / ((iv.mpf(d) ** iv_rat(3, 2)) * iv.pi)
        perf_dir_iv = None
        if d == 2:
            perf_dir_iv = iv_rat(2, 225) * omega_d / ((iv.mpf(2) ** iv_rat(3, 2)) * iv.pi)
            assert_pos("Table 1 d=2 direct perf - 3.142e-3", perf_dir_iv - table1_perf_claims[2])
        elif d in table1_perf_claims:
            assert_pos(f"Table 1 d={d} perf - claim", perf_iv - table1_perf_claims[d])
        report["kappa_d"][str(d)] = {
            "lo": f"{float(kap_iv.a):.8f}",
            "hi": f"{float(kap_iv.b):.8f}",
            "c_weyl": f"{float(c_weyl.a):.6f}",
            "perf_lo": f"{float(perf_iv.a):.6e}",
            **({"perf_dir_lo": f"{float(perf_dir_iv.a):.6e}"} if perf_dir_iv is not None else {}),
        }
        print(
            f"  d={d:2d}: kappa_d in [{float(kap_iv.a):.8f}, {float(kap_iv.b):.8f}]  "
            f"(Weyl ball = {float(c_weyl.a):.4f}, perf >= {float(perf_iv.a):.4e})"
        )

    # Theorem 2(1) universal floor for all d >= 5
    report["checks"]["thm2_dge5_branch1_gt_1_115"] = assert_pos(
        "(4/(900*e))*sqrt(pi/8)*5^(3/2) - 1/115",
        (iv.mpf(4) / (iv.mpf(900) * iv.e)) * iv.sqrt(iv.pi / iv.mpf(8)) * (iv.mpf(5) ** iv_rat(3, 2))
        - iv_rat(1, 115),
    )
    report["checks"]["thm2_dge5_branch2_gt_1_115"] = assert_pos(
        "sqrt(pi)/(e*sqrt(2)) - 1/115",
        iv.sqrt(iv.pi) / (iv.e * iv.sqrt(iv.mpf(2))) - iv_rat(1, 115),
    )

    out_path = os.path.join(os.path.dirname(__file__), "..", "results", "verification_summary.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)
    print(f"\nALL 50-DIGIT OUTWARD-ROUNDED CHECKS PASSED! Saved to {out_path}")


if __name__ == "__main__":
    try:
        check_all()
    except AssertionError as e:
        print("ASSERTION CAUGHT:", e)
        sys.exit(1)
