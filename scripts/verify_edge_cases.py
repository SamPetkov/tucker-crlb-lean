"""
Final Edge-Case & Asymmetric-Rank Verification Script for:
General-rank intrinsic Cramér-Rao lower bound on Tucker manifolds
(solveall:general-rank-intrinsic-cramrrao-lower-bound-on-tucker-manifolds)

Verifies:
1. Asymmetric ranks (2,2,3), (2,3,4), (1,2,2), (4,2,2) and highly anisotropic
   cores (kappa ~ 100) against both the proved universal envelope and Sharp
   Conjectures S1 (||II||*smin <= sqrt(2(m-1)/m)) and S2 (K*smin^2 in [-2(m-1)/m, +1]).
2. Statistical edge cases:
   - n = 1 exact attainment of 1st-order CRLB by locally unbiased g_loc,
   - n = 1 exact attainment of 2nd-order CRLB by globally unbiased g_HT on normal I,
   - n = 1 strict counterexample showing 1st-order locally unbiased estimators do NOT
     satisfy the 2nd-order curvature-corrected bound (Var(g_loc)=0 < CRLB2 = sigma^2 d* ||I||^2),
   - full-rank boundary r = d (P_T = Id, II_T = 0, CRLB1 = (sigma^2 d*/n)||I||^2, delta2 = 0),
   - small-noise scaling sigma -> 0^+ (sigma in {1e-1, 1e-3, 1e-6}).
"""

import math
import time
import numpy as np
from explore import (
    mode_sigma_min, mode_cond_max, random_tucker, project_tangent,
    tucker_eval, build_II_in_adapted_coords, optimize_II_and_K,
    full_2nd_order_bhattacharyya,
)

rng = np.random.default_rng(314159)


def test_asymmetric_and_anisotropic():
    print("=" * 78)
    print("CHECK 1: Asymmetric Ranks & Highly Anisotropic Cores (kappa ~ 100)")
    print("=" * 78)
    cases = [
        ((4, 4, 4), (1, 2, 2), 0.0),
        ((4, 4, 4), (1, 2, 2), 100.0),
        ((4, 4, 5), (2, 2, 3), 0.0),
        ((4, 4, 5), (2, 2, 3), 100.0),
        ((5, 3, 3), (4, 2, 2), 0.0),
        ((5, 3, 3), (4, 2, 2), 100.0),
        ((3, 4, 5), (2, 3, 4), 0.0),
        ((3, 4, 5), (2, 3, 4), 100.0),
        ((4, 4, 4), (2, 2, 2), 100.0),
        ((4, 4, 4), (3, 3, 3), 100.0),
    ]
    for dims, ranks, ill in cases:
        m = len(dims)
        _, C, _ = random_tucker(dims, ranks, rng_local=rng, ill_cond=ill)
        smin = mode_sigma_min(C)
        kap = mode_cond_max(C)
        II, p = build_II_in_adapted_coords(C, dims)
        res = optimize_II_and_K(II, smin, n_restarts=14, steps=200)
        s1_bnd = math.sqrt(2.0 * (m - 1) / m)
        s2_lo = -2.0 * (m - 1) / m
        s2_hi = 1.0
        ok_s1 = res["max_II_uv"] <= s1_bnd + 1e-6
        ok_s2 = (s2_lo - 1e-6 <= res["kmin"]) and (res["kmax"] <= s2_hi + 1e-6)
        assert ok_s1 and ok_s2, f"Sharp conjecture broken at {dims},{ranks},ill={ill}: {res}"
        print(f"  dims={str(dims):10s} r={str(ranks):10s} kap={kap:6.1f}: "
              f"||II||*s={res['max_II_uv']:.5f} (<={s1_bnd:.5f}) | "
              f"K*s^2 in [{res['kmin']:+.5f}, {res['kmax']:+.5f}] subset [{s2_lo:.3f},+{s2_hi:.3f}]")
    print("  -> ALL asymmetric & anisotropic cases satisfy BOTH proved universal bounds AND Sharp Conjectures S1, S2!")


def test_statistical_edge_cases():
    print("\n" + "=" * 78)
    print("CHECK 2: Statistical Edge Cases (n=1, local vs global separation, full rank, sigma->0)")
    print("=" * 78)

    # 2A. Local vs global separation at n=1 on 3x3x3 rank-(2,2,2), general-rank H_{1} normal query I = e_201
    dims, ranks = (3, 3, 3), (2, 2, 2)
    dstar = 27
    C = np.zeros(ranks); C[0, 0, 0] = 3.0; C[1, 1, 1] = 3.0
    Us = [np.eye(3, 2) for _ in range(3)]
    T0 = tucker_eval(C, Us)
    I_norm = np.zeros(dims); I_norm[2, 0, 1] = 1.0
    sigma = 0.5
    c1, d2s, d2f, _, _ = full_2nd_order_bhattacharyya(C, Us, I_norm, n=1, sigma=sigma)
    # Locally unbiased g_loc = <T0, I_norm> + d* (Y_1 - T0_{om_1}) (P_T(I_norm))_{om_1} = 0 identically!
    # So Var_{T0}(g_loc) = 0, while ANY globally unbiased estimator has Var_{T0}(g) >= d2f = sigma^2 d* = 6.75!
    # Meanwhile, globally unbiased g_HT = d* I_{om_1} Y_1 has exact Var_{T0}(g_HT) = sigma^2 d* = 6.75 (exact attainment at n=1!).
    var_HT_n1 = (sigma ** 2 * dstar) * float(np.sum(I_norm ** 2)) + (
        dstar * float(np.sum((I_norm * T0) ** 2)) - float(np.sum(I_norm * T0)) ** 2
    )
    assert abs(c1) < 1e-15 and abs(d2f - 6.75) < 1e-12 and abs(var_HT_n1 - 6.75) < 1e-12
    print(f"  [n=1 separation on H_1 normal I=e_201]:")
    print(f"    Var(g_loc) = {c1:.6f} (1st-order locally unbiased) < CRLB2 = {d2f:.6f} = Var(g_HT) = {var_HT_n1:.6f} (globally unbiased)")

    # 2B. Full-rank boundary r = d = (2, 3, 2): P_T = Id, II_T = 0
    dims_f, ranks_f = (2, 3, 2), (2, 3, 2)
    T_f, C_f, Us_f = random_tucker(dims_f, ranks_f, rng_local=rng)
    I_f = rng.standard_normal(dims_f)
    c1_f, d2s_f, d2f_f, _, _ = full_2nd_order_bhattacharyya(C_f, Us_f, I_f, n=5, sigma=0.5)
    expected_full = (0.5 ** 2 * 12 / 5.0) * float(np.sum(I_f ** 2))
    assert abs(c1_f - expected_full) < 1e-12 and abs(d2f_f) < 1e-14
    print(f"  [Full-rank r=d=(2,3,2), n=5]: CRLB1={c1_f:.6f} == Euclidean={(expected_full):.6f}, delta2={d2f_f:.2e}")

    # 2C. Small-noise limit sigma -> 0^+ on mixed query I = e_000 + e_201 (3x3x3 r=(2,2,2))
    I_mix = np.zeros(dims); I_mix[0, 0, 0] = 1.0; I_mix[2, 0, 1] = 1.0
    print(f"  [Small-noise limit sigma -> 0^+ on I=e_000+e_201, n=10]:")
    for sig in [1e-1, 1e-3, 1e-6]:
        c1_s, d2s_s, d2f_s, _, _ = full_2nd_order_bhattacharyya(C, Us, I_mix, n=10, sigma=sig)
        # Asymptotically c1 ~ sigma^2 * d*/n, d2f ~ sigma^4 * (d*)^2 / (n(n-1) * lam^2) * r1
        c1_norm = c1_s / (sig ** 2)
        d2_norm = d2f_s / (sig ** 4)
        print(f"    sigma={sig:.0e}: CRLB1/sig^2 = {c1_norm:.6f} (exact d*/n=2.700000), "
              f"delta2_full/sig^4 = {d2_norm:.6f} (asymp r1*d*^2/(n(n-1)*lam^2)={2*27**2/(10*9*9):.6f})")


if __name__ == "__main__":
    t0 = time.time()
    test_asymmetric_and_anisotropic()
    test_statistical_edge_cases()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")
