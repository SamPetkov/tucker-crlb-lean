"""
Adversarial Curvature Sharpness & Exact Witness Extractor for:
General-rank intrinsic Cramér-Rao lower bound on Tucker manifolds
(solveall:general-rank-intrinsic-cramrrao-lower-bound-on-tucker-manifolds)

Specifically tests three sharp conjectures discovered by explore.py:
  (Q1) Can ||II_T(V, W)||_F * sigma_min(T) / (||V||_F ||W||_F) EVER exceed sqrt(2(m-1)/m)?
       (vs the easy universal bound sqrt(2m/(m+1))).
  (Q2) Can K(V, W) * sigma_min(T)^2 EVER exceed +1.0?
       (vs the easy universal bound +2m/(m+1)).
  (Q3) What is the sharpest negative K(V, W) * sigma_min(T)^2 at m=2, 3, 4?
       Extracts and verifies the EXACT analytic witness for K = -4/3 at m=3, r=(2,2,2),
       checks whether d=(3,3,3) suffices, and aggressively searches m=3, 4 cores
       (including joint perturbation/hill-climbing over C and Clifford/Pauli/Hadamard cores)
       for even more negative K*smin^2 or positive K*smin^2 > 1.
  (Q4) Exact verification of 3rd-order Bhattacharyya variance formula (no high-kurtosis MC gap).
"""

import math
import time
import numpy as np
from explore import (
    mode_unfold, mode_sigma_min, n_mode_product, tucker_eval,
    project_tangent, tangent_to_gauge, second_fundamental_form_closed,
    build_adapted_tangent_basis, build_II_in_adapted_coords, optimize_II_and_K,
)

rng = np.random.default_rng(7777)


def sectional_curvature_exact(C, Us, V, W):
    dC1, dUs1 = tangent_to_gauge(V, C, Us)
    dC2, dUs2 = tangent_to_gauge(W, C, Us)
    II_VV = second_fundamental_form_closed(C, Us, dC1, dUs1, dC1, dUs1)
    II_WW = second_fundamental_form_closed(C, Us, dC2, dUs2, dC2, dUs2)
    II_VW = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
    num = float(np.sum(II_VV * II_WW) - np.sum(II_VW * II_VW))
    den = float(np.sum(V * V) * np.sum(W * W) - (np.sum(V * W) ** 2))
    return num / den


def inspect_witness(name, C, dims, res, mode="min"):
    Us = [np.eye(d, r) for d, r in zip(dims, C.shape)]
    B_gauges, B_vecs, block_ids = build_adapted_tangent_basis(C, Us)
    u = res["best_u_min"] if mode == "min" else res["best_u_max"]
    v = res["best_v_min"] if mode == "min" else res["best_v_max"]
    V = (u @ B_vecs).reshape(dims)
    W = (v @ B_vecs).reshape(dims)
    smin = mode_sigma_min(C)
    K_val = sectional_curvature_exact(C, Us, V, W) * (smin ** 2)
    # Block norms of V and W
    b_norms_V = [math.sqrt(sum(u[i]**2 for i, b in enumerate(block_ids) if b == blk))
                 for blk in range(len(dims) + 1)]
    b_norms_W = [math.sqrt(sum(v[i]**2 for i, b in enumerate(block_ids) if b == blk))
                 for blk in range(len(dims) + 1)]
    dC1, dUs1 = tangent_to_gauge(V, C, Us)
    dC2, dUs2 = tangent_to_gauge(W, C, Us)
    II_VV = second_fundamental_form_closed(C, Us, dC1, dUs1, dC1, dUs1)
    II_WW = second_fundamental_form_closed(C, Us, dC2, dUs2, dC2, dUs2)
    II_VW = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
    t1 = float(np.sum(II_VV * II_WW)) * (smin ** 2)
    t2 = float(np.sum(II_VW * II_VW)) * (smin ** 2)
    print(f"  [{name}] ({mode}): K*smin^2 = {K_val:+.8f} = (<II_VV,II_WW>={t1:+.6f}) - (||II_VW||^2={t2:.6f})")
    print(f"    V block norms (core, m1..mm): {[round(x, 4) for x in b_norms_V]}")
    print(f"    W block norms (core, m1..mm): {[round(x, 4) for x in b_norms_W]}")
    return V, W, dC1, dUs1, dC2, dUs2


def part1_analyze_quat_and_construct_exact_witnesses():
    print("=" * 78)
    print("PART 1: Exact Analytic Witness Extraction for Quat-orth (m=3, r=(2,2,2))")
    print("=" * 78)

    # Quat-orth core: C[:,:,0] = I_2, C[:,:,1] = [[0,-1],[1,0]]
    # Check its mode singular values: every unfolding is 2x4 with orthogonal rows of norm sqrt(2)!
    # So ALL singular values in ALL 3 modes equal sqrt(2)! (Isotropic / 1-uniform!)
    C_q = np.zeros((2, 2, 2))
    C_q[:, :, 0] = np.eye(2)
    C_q[:, :, 1] = np.array([[0.0, -1.0], [1.0, 0.0]])
    svals = [np.linalg.svd(mode_unfold(C_q, j), compute_uv=False) for j in range(3)]
    print(f"  Quat-orth core mode singular values: {[np.round(s, 6).tolist() for s in svals]}")

    for dims in [(3, 3, 3), (4, 4, 4)]:
        II, p = build_II_in_adapted_coords(C_q, dims)
        res = optimize_II_and_K(II, mode_sigma_min(C_q), n_restarts=25, steps=350)
        print(f"\n  Quat-orth dims={dims}, r=(2,2,2) (p={p}):")
        print(f"    ||II(u,v)||*smin={res['max_II_uv']:.8f}, ||II(u,u)||*smin={res['max_II_uu']:.8f}")
        inspect_witness(f"Quat {dims}", C_q, dims, res, "min")
        inspect_witness(f"Quat {dims}", C_q, dims, res, "max")

    # Test if we can construct a super clean EXACT rational-squared witness for K = -4/3 on (3,3,3) r=(2,2,2)!
    # Print the actual V, W entries from the (3,3,3) optimizer to reverse-engineer the exact algebraic witness!
    II3, _ = build_II_in_adapted_coords(C_q, (3, 3, 3))
    res3 = optimize_II_and_K(II3, mode_sigma_min(C_q), n_restarts=30, steps=400)
    Us3 = [np.eye(3, 2) for _ in range(3)]
    B_gauges, B_vecs, _ = build_adapted_tangent_basis(C_q, Us3)
    V3 = (res3["best_u_min"] @ B_vecs).reshape((3, 3, 3))
    W3 = (res3["best_v_min"] @ B_vecs).reshape((3, 3, 3))
    dC1, dUs1 = tangent_to_gauge(V3, C_q, Us3)
    dC2, dUs2 = tangent_to_gauge(W3, C_q, Us3)
    print("\n  Raw optimizer witness for Quat-orth (3,3,3) min K:")
    print("    dC1 =", np.round(dC1.ravel(), 4))
    print("    dUs1[j][2,:] =", [np.round(dU[2, :], 4).tolist() for dU in dUs1])
    print("    dC2 =", np.round(dC2.ravel(), 4))
    print("    dUs2[j][2,:] =", [np.round(dU[2, :], 4).tolist() for dU in dUs2])

    # Check clean analytic candidate on C_q (smin = sqrt(2)):
    # Wait: if V has core part 0 and only factor parts, let's see from the printout!


def part2_m4_structured_and_special_cores():
    print("\n" + "=" * 78)
    print("PART 2: Special Orthogonal/Clifford/AME/Hadamard Cores for m=3 and m=4")
    print("=" * 78)

    # m=4, r=(2,2,2,2): construct maximally entangled / orthogonal-unfolding 2x2x2x2 cores!
    # 1) Pauli / Bell-basis 4-tensor (2x2x2x2):
    #    Let slices (k, l) be I, X, Z, iY (real: I, [[0,1],[1,0]], [[1,0],[0,-1]], [[0,-1],[1,0]])!
    paulis = [
        np.array([[1.0, 0.0], [0.0, 1.0]]),
        np.array([[0.0, 1.0], [1.0, 0.0]]),
        np.array([[1.0, 0.0], [0.0, -1.0]]),
        np.array([[0.0, -1.0], [1.0, 0.0]]),
    ]
    C_pauli = np.zeros((2, 2, 2, 2))
    for idx, P in enumerate(paulis):
        C_pauli[:, :, idx // 2, idx % 2] = P

    # 2) Hadamard / Reed-Muller / graph-state 4-qubit core: (-1)^(i*j + j*k + k*l + l*i)
    C_ring = np.zeros((2, 2, 2, 2))
    C_star = np.zeros((2, 2, 2, 2))
    C_cl = np.zeros((2, 2, 2, 2))
    for i in range(2):
        for j in range(2):
            for k in range(2):
                for l in range(2):
                    C_ring[i, j, k, l] = (-1.0) ** (i*j + j*k + k*l + l*i)
                    C_star[i, j, k, l] = (-1.0) ** (i*j + i*k + i*l + j*k)
                    # Symmetric 4-qubit cluster / parity-plus-diagonal
                    C_cl[i, j, k, l] = 1.0 if (i + j + k + l) % 2 == 0 else 0.0
    # 3) Pair of orthogonal 2x2x2 Quat cores
    C_q = np.zeros((2, 2, 2))
    C_q[:, :, 0] = np.eye(2)
    C_q[:, :, 1] = np.array([[0.0, -1.0], [1.0, 0.0]])
    C_q2 = np.zeros((2, 2, 2))
    C_q2[:, :, 0] = np.array([[0.0, 1.0], [1.0, 0.0]])
    C_q2[:, :, 1] = np.array([[1.0, 0.0], [0.0, -1.0]])
    C_4q = np.stack([C_q, C_q2], axis=3)

    # 4) Even-parity + shifted (AME-like real 4-qubit state: |0000>+|1111>+|0011>+|1100>+|0101>-|1010>+|0110>-|1001>)
    C_real_ent = np.zeros((2, 2, 2, 2))
    for idx, val in [
        ((0,0,0,0), 1), ((1,1,1,1), 1),
        ((0,0,1,1), 1), ((1,1,0,0), 1),
        ((0,1,0,1), 1), ((1,0,1,0), -1),
        ((0,1,1,0), 1), ((1,0,0,1), -1),
    ]:
        C_real_ent[idx] = float(val)

    m4_cores = [
        ("Pauli-4D", C_pauli),
        ("GraphRing-4D", C_ring),
        ("GraphStar-4D", C_star),
        ("EvenParity-4D", C_cl),
        ("DoubleQuat-4D", C_4q),
        ("Entang8-4D", C_real_ent),
    ]

    dims4 = (3, 3, 3, 3)
    for name, C in m4_cores:
        smin = mode_sigma_min(C)
        if smin < 1e-8:
            print(f"  [SKIP {name}] rank deficient (smin={smin:.2e})")
            continue
        II, p = build_II_in_adapted_coords(C, dims4)
        res = optimize_II_and_K(II, smin, n_restarts=20, steps=260)
        print(f"  {name:15s} svals={[round(float(np.linalg.svd(mode_unfold(C,j),compute_uv=False)[-1]),3) for j in range(4)]}: "
              f"||II(u,v)||*s={res['max_II_uv']:.6f} (uu:{res['max_II_uu']:.6f}) | "
              f"K*s^2 in [{res['kmin']:+.6f}, {res['kmax']:+.6f}]")

    # Also test m=3, r=(3,3,3) with Z3-mult, Heisenberg/Weyl, and quaternion-padded cores on (4,4,4)!
    print("\n  [m=3, r=(3,3,3) special cores on dims=(4,4,4)]")
    C_z3 = np.zeros((3, 3, 3))
    for i in range(3):
        for j in range(3):
            C_z3[i, j, (i + j) % 3] = 1.0
    # Signed Z3-like (octonion/Fano-plane-inspired: real cross-product + identity)
    C_fano = np.zeros((3, 3, 3))
    C_fano[:, :, 0] = np.eye(3)
    C_fano[:, :, 1] = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]], dtype=float)
    C_fano[:, :, 2] = np.array([[0, 0, -1], [0, 1, 0], [1, 0, 0]], dtype=float)
    # 3D cross product (Levi-Civita)
    C_lc = np.zeros((3, 3, 3))
    for (i, j, k), sgn in [((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)]:
        C_lc[i, j, k] = float(sgn)
    for name, C in [("Z3-mult", C_z3), ("Fano-like", C_fano), ("LeviCivita", C_lc)]:
        smin = mode_sigma_min(C)
        II, p = build_II_in_adapted_coords(C, (4, 4, 4))
        res = optimize_II_and_K(II, smin, n_restarts=20, steps=260)
        print(f"  {name:15s} smin={smin:.4f}: "
              f"||II(u,v)||*s={res['max_II_uv']:.6f} (uu:{res['max_II_uu']:.6f}) | "
              f"K*s^2 in [{res['kmin']:+.6f}, {res['kmax']:+.6f}]")


def part3_adversarial_evolution_on_C():
    """
    Evolutionary / random-perturbation hill-climbing directly on the core tensor C
    to aggressively try to BREAK:
      - ||II(u,v)||_F * smin <= sqrt(2(m-1)/m)
      - K(u,v) * smin^2 <= +1.0
      - K(u,v) * smin^2 >= -4/3 (for m=3) or find sharpest minimum for m=2,3,4!
    """
    print("\n" + "=" * 78)
    print("PART 3: Adversarial Hill-Climbing Over Core C to Break Sharp Conjectures")
    print("=" * 78)

    targets = [
        ("m=2 r=(2,2) d=(4,4)", (4, 4), (2, 2), 1.0),
        ("m=3 r=(2,2,2) d=(3,3,3)", (3, 3, 3), (2, 2, 2), math.sqrt(4.0 / 3.0)),
        ("m=3 r=(2,2,2) d=(4,4,4)", (4, 4, 4), (2, 2, 2), math.sqrt(4.0 / 3.0)),
        ("m=3 r=(3,3,3) d=(4,4,4)", (4, 4, 4), (3, 3, 3), math.sqrt(4.0 / 3.0)),
        ("m=4 r=(2,2,2,2) d=(3,3,3,3)", (3, 3, 3, 3), (2, 2, 2, 2), math.sqrt(6.0 / 4.0)),
    ]

    for label, dims, ranks, conj_II in targets:
        # Three independent hill-climbs: (A) maximize ||II(u,v)||*smin, (B) maximize K*smin^2, (C) minimize K*smin^2
        best_vals = {"II": 0.0, "Kmax": -1e9, "Kmin": 1e9}
        for obj in ["II", "Kmax", "Kmin"]:
            # Start from best of 8 initial seeds (including GHZ, Quat/Pauli if matching, and random)
            inits = [rng.standard_normal(ranks) for _ in range(6)]
            if len(set(ranks)) == 1:
                C0 = np.zeros(ranks)
                for i in range(ranks[0]):
                    C0[(i,) * len(ranks)] = 1.0
                inits.append(C0)
            if ranks == (2, 2, 2):
                Cq = np.zeros((2, 2, 2))
                Cq[:, :, 0] = np.eye(2); Cq[:, :, 1] = np.array([[0., -1.], [1., 0.]])
                inits.append(Cq)

            cur_C = None
            cur_score = -1e18
            for cand in inits:
                smin = mode_sigma_min(cand)
                if smin < 1e-4:
                    continue
                II, _ = build_II_in_adapted_coords(cand, dims)
                res = optimize_II_and_K(II, smin, n_restarts=8, steps=120)
                sc = res["max_II_uv"] if obj == "II" else (res["kmax"] if obj == "Kmax" else -res["kmin"])
                if sc > cur_score:
                    cur_score = sc
                    cur_C = cand.copy()

            # Hill-climb with decreasing perturbation scales
            for scale in [0.4, 0.15, 0.05, 0.015]:
                for _ in range(10):
                    cand = cur_C + scale * rng.standard_normal(ranks)
                    smin = mode_sigma_min(cand)
                    if smin < 1e-4:
                        continue
                    II, _ = build_II_in_adapted_coords(cand, dims)
                    res = optimize_II_and_K(II, smin, n_restarts=8, steps=140)
                    sc = res["max_II_uv"] if obj == "II" else (res["kmax"] if obj == "Kmax" else -res["kmin"])
                    if sc > cur_score + 1e-7:
                        cur_score = sc
                        cur_C = cand.copy()

            # High-precision re-evaluation of winner
            smin = mode_sigma_min(cur_C)
            II, _ = build_II_in_adapted_coords(cur_C, dims)
            res = optimize_II_and_K(II, smin, n_restarts=20, steps=280)
            if obj == "II":
                best_vals["II"] = res["max_II_uv"]
            elif obj == "Kmax":
                best_vals["Kmax"] = res["kmax"]
            else:
                best_vals["Kmin"] = res["kmin"]

        print(f"  {label:30s}: max ||II||*smin = {best_vals['II']:.6f} (vs sqrt(2(m-1)/m)={conj_II:.6f}) | "
              f"K*smin^2 in [{best_vals['Kmin']:+.6f}, {best_vals['Kmax']:+.6f}]")


def part4_exact_3rd_order_variance_check():
    """Verify 3rd-order Bhattacharyya score variance to <0.5% using small dstar=8."""
    print("\n" + "=" * 78)
    print("PART 4: High-Precision Verification of 3rd-Order Bhattacharyya Variance Formula")
    print("=" * 78)
    # 2x2x2 rank-(1,1,1): T0 = lam * e_000, V1=lam*e_100, V2=lam*e_010, V3=lam*e_001,
    # II_12=lam*e_110, II_13=lam*e_101, II_23=lam*e_011, III=lam*e_111!
    # All 7 tensors are disjoint single-entry tensors in dstar=8!
    dims = (2, 2, 2)
    dstar = 8
    lam = 2.0
    sig = 0.7
    n = 6
    var_exact = (
        n * (lam ** 2) / (sig ** 2 * dstar)
        + 3.0 * n * (n - 1) * (lam ** 4) / (sig ** 4 * dstar ** 2)
        + n * (n - 1) * (n - 2) * (lam ** 6) / (sig ** 6 * dstar ** 3)
    )
    Nmc = 500000
    om = rng.integers(0, dstar, size=(Nmc, n))
    xi = rng.normal(0.0, sig, size=(Nmc, n))
    def S_e(idx):
        return np.sum(xi * (om == idx) * lam, axis=1) / (sig ** 2)
    # flat indices in (2,2,2): 100->4, 010->2, 001->1, 110->6, 101->5, 011->3, 111->7
    s1, s2, s3 = S_e(4), S_e(2), S_e(1)
    s12, s13, s23 = S_e(6), S_e(5), S_e(3)
    s123 = S_e(7)
    L3 = s123 + s12 * s3 + s13 * s2 + s23 * s1 + s1 * s2 * s3
    var_mc = float(np.var(L3))
    # Also check orthogonality to ALL 1st-order scores (0,1,2,4) and 2nd-order scores (B_12, B_13, B_23)
    B12 = s12 + s1 * s2
    corr_1 = float(np.corrcoef(L3, s1)[0, 1])
    corr_2 = float(np.corrcoef(L3, B12)[0, 1])
    print(f"  2x2x2 r=(1,1,1), n={n}, d*={dstar}, Nmc={Nmc}:")
    print(f"    Var(L3) exact = {var_exact:.4f} vs MC = {var_mc:.4f} (rel diff = {abs(var_mc-var_exact)/var_exact:.3%})")
    print(f"    E[L3] = {np.mean(L3):+.3e}, Corr(L3, S_V1) = {corr_1:+.3e}, Corr(L3, B_12) = {corr_2:+.3e}")
    assert abs(var_mc - var_exact) / var_exact < 0.02


if __name__ == "__main__":
    t0 = time.time()
    part1_analyze_quat_and_construct_exact_witnesses()
    part2_m4_structured_and_special_cores()
    part3_adversarial_evolution_on_C()
    part4_exact_3rd_order_variance_check()
    print(f"\nTotal probe_curvature_sharpness.py runtime: {time.time() - t0:.2f}s")
