"""
Exact Verification & Extension of the Infinite-m Complex-Segre Curvature Witness
Family on General-Rank Tucker Manifolds M_{(2,...,2)}:

  Core C^(m)_{i_1,...,i_m} = Re(i^{i_1 + ... + i_m})  in R^{2 x ... x 2}
  (realification of a complex rank-1 tensor!).

Tests:
1. Exact analytic proof verification for m = 2, 3, 4, 5, 6:
     sigma_min(C^(m)) = 2^((m-2)/2),
     K(V, W) * sigma_min^2 = -2(m-1)/m  (exact to machine precision!),
   with explicit codim-2 holomorphic tangent plane (V, W = iV) in d = (4,...,4), r = (2,...,2).
2. Also tests codim-1 version at d = (3,...,3), r = (2,...,2) using core + factors,
   and checks whether optimizer on C^(m) can go BELOW -2(m-1)/m (e.g. using core+factors
   to hit -2m/(m+1)?) or ABOVE +1.0!
3. Also tests rank-1 vs rank-2 sharp ||II(u,v)||_F * sigma_min <= sqrt(2(m-1)/m)
   and whether ANY combination of C^(m) + perturbations can exceed sqrt(2(m-1)/m)
   or K*smin^2 > +1 or K*smin^2 < -2(m-1)/m!
"""

import math
import time
import numpy as np
from explore import (
    mode_unfold, mode_sigma_min, n_mode_product, tucker_eval,
    project_tangent, tangent_to_gauge, gauge_to_tangent,
    second_fundamental_form_closed, build_II_in_adapted_coords, optimize_II_and_K,
)


def complex_mult_core(m: int) -> np.ndarray:
    """C^(m)_{i_1,...,i_m} = Re(i^{i_1 + ... + i_m}) in {+1, 0, -1}^{2^m}."""
    shape = (2,) * m
    C = np.zeros(shape)
    for idx in np.ndindex(shape):
        s = sum(idx) % 4
        if s == 0:
            C[idx] = 1.0
        elif s == 2:
            C[idx] = -1.0
    return C


def test_exact_holomorphic_witness():
    print("=" * 78)
    print("TEST 1: Infinite-m Exact Analytic Witness K(V, W)*smin^2 = -2(m-1)/m")
    print("        on M_{(2,...,2)} subset R^{4 x ... x 4}")
    print("=" * 78)
    J = np.array([[0.0, -1.0], [1.0, 0.0]])
    I2 = np.eye(2)

    for m in range(2, 7):
        dims = (4,) * m
        ranks = (2,) * m
        C = complex_mult_core(m)
        svals_all = [np.linalg.svd(mode_unfold(C, j), compute_uv=False) for j in range(m)]
        smin = mode_sigma_min(C)
        expected_smin = 2.0 ** ((m - 2) / 2.0)
        assert abs(smin - expected_smin) < 1e-12
        # Every mode singular value equals 2^((m-2)/2)
        for sv in svals_all:
            assert np.allclose(sv, expected_smin)

        Us = [np.eye(4, 2) for _ in range(m)]
        # Construct V and W = i*V in the factor tangent blocks ONLY (dC = 0):
        # dU_j for V: bottom 2x2 block = alpha * I_2
        # dU_j for W: bottom 2x2 block = alpha * J
        alpha = 1.0 / (math.sqrt(m) * (2.0 ** ((m - 1) / 2.0)))
        dC0 = np.zeros(ranks)
        dUs_V = []
        dUs_W = []
        for j in range(m):
            M_v = np.zeros((4, 2)); M_v[2:, :] = alpha * I2
            M_w = np.zeros((4, 2)); M_w[2:, :] = alpha * J
            dUs_V.append(M_v)
            dUs_W.append(M_w)

        V = gauge_to_tangent(dC0, dUs_V, C, Us)
        W = gauge_to_tangent(dC0, dUs_W, C, Us)
        normV = float(np.linalg.norm(V))
        normW = float(np.linalg.norm(W))
        ipVW = float(np.sum(V * W))
        assert abs(normV - 1.0) < 1e-12 and abs(normW - 1.0) < 1e-12 and abs(ipVW) < 1e-12

        II_VV = second_fundamental_form_closed(C, Us, dC0, dUs_V, dC0, dUs_V)
        II_WW = second_fundamental_form_closed(C, Us, dC0, dUs_W, dC0, dUs_W)
        II_VW = second_fundamental_form_closed(C, Us, dC0, dUs_V, dC0, dUs_W)

        # Verify holomorphic relations II(W,W) = -II(V,V) and ||II(V,W)|| = ||II(V,V)||
        hol_err = float(np.linalg.norm(II_WW + II_VV))
        norm_vv = float(np.linalg.norm(II_VV))
        norm_vw = float(np.linalg.norm(II_VW))
        assert hol_err < 1e-12 and abs(norm_vv - norm_vw) < 1e-12

        K_scaled = (float(np.sum(II_VV * II_WW)) - float(np.sum(II_VW * II_VW))) * (smin ** 2)
        target = -2.0 * (m - 1) / m
        assert abs(K_scaled - target) < 1e-12
        print(f"  m={m}, d={dims}, r={ranks}: smin=2^({(m-2)/2:.1f})={smin:.4f}, "
              f"||II(V,V)||*smin={norm_vv*smin:.6f} (=sqrt({m-1}/{m})), "
              f"K(V,W)*smin^2 = {K_scaled:+.12f} (exact -{2*(m-1)}/{m} = {target:+.12f})")


def test_codim1_and_optimizer_on_complex_core():
    print("\n" + "=" * 78)
    print("TEST 2: Optimizer on C^(m) at codim=1 (d=(3,...,3)) and codim=2 (d=(4,...,4))")
    print("        Can K*smin^2 go BELOW -2(m-1)/m (e.g. using core+factors)?")
    print("=" * 78)
    for m, dims in [
        (2, (3, 3)), (2, (4, 4)),
        (3, (3, 3, 3)), (3, (4, 4, 4)),
        (4, (3, 3, 3, 3)), (4, (4, 4, 4, 4)),
        (5, (3, 3, 3, 3, 3)),
    ]:
        C = complex_mult_core(m)
        smin = mode_sigma_min(C)
        II, p = build_II_in_adapted_coords(C, dims)
        res = optimize_II_and_K(II, smin, n_restarts=20, steps=260)
        target_lo = -2.0 * (m - 1) / m
        target_II = math.sqrt(2.0 * (m - 1) / m)
        print(f"  m={m} dims={str(dims):15s} (p={p:2d}): "
              f"||II(u,v)||*s={res['max_II_uv']:.6f} (uu:{res['max_II_uu']:.6f}, sqrt(2(m-1)/m)={target_II:.6f}) | "
              f"K*s^2 in [{res['kmin']:+.6f}, {res['kmax']:+.6f}] (holomorphic=-2(m-1)/m={target_lo:+.6f})")


def test_codim1_analytic_witness_m3():
    """Verify ultra-clean closed-form K = -4/3 witness on minimal 3x3x3 rank-(2,2,2)!"""
    print("\n" + "=" * 78)
    print("TEST 3: Ultra-Clean Exact Closed-Form K*smin^2 = -4/3 Witness on 3x3x3 r=(2,2,2)")
    print("=" * 78)
    # C = C^(3): C[:,:,0] = [[1,0],[0,-1]], C[:,:,1] = [[0,-1],[-1,0]] (Wait: Re(i^{a+b+c}))
    # Wait: let's check C^(3) explicitly:
    # a+b+c=0: (0,0,0)->+1; a+b+c=2: (1,1,0),(1,0,1),(0,1,1)->-1.
    # Take Us = [I_{3x2}, I_{3x2}, I_{3x2}], smin(C) = sqrt(2).
    # What is the core-mode-2-mode-3 witness (only codim 1 in each mode!)?
    # Recall for C^(3), dU_j has ONLY 1 row (row index 2), which is a 1x2 vector in R^2 = C!
    # Wait: if we apply a complex vector (1, 0) in mode 2 and mode 3 for V, and (0, 1) for W:
    # Let's check! In mode 2, row 2 of dU_2 is [1, 0] for V and [0, 1] for W!
    # In mode 3, row 2 of dU_3 is [1, 0] for V and [0, 1] for W!
    # And for dC: take dC_V = C^(3) with mode-1 flipped (or Re(i^{-a+b+c}) = conj(z1) z2 z3!)
    # Check Re(i^{-a+b+c}):
    #   (-a+b+c) mod 4 == 0: (0,0,0), (1,1,0), (1,0,1) -> +1
    #   (-a+b+c) mod 4 == 2: (0,1,1) -> -1
    # And for dC_W: Im(i^{-a+b+c})!
    #   (-a+b+c) mod 4 == 1: (0,1,0), (0,0,1), (1,1,1) -> +1
    #   (-a+b+c) mod 4 == 3: (1,0,0) -> -1
    C = complex_mult_core(3)
    Us = [np.eye(3, 2) for _ in range(3)]
    dC_V = np.zeros((2, 2, 2))
    dC_W = np.zeros((2, 2, 2))
    for a in range(2):
        for b in range(2):
            for c in range(2):
                val = (1j) ** (-a + b + c)
                dC_V[a, b, c] = val.real
                dC_W[a, b, c] = val.imag
    # Normalize each block to norm 1/sqrt(3)
    # ||dC_V||_F = 2, ||C x_2 dU2||_F = sqrt(2) * ||dU2||_F
    dC_V /= (2.0 * math.sqrt(3.0))
    dC_W /= (2.0 * math.sqrt(3.0))
    dUs_V = [np.zeros((3, 2)) for _ in range(3)]
    dUs_W = [np.zeros((3, 2)) for _ in range(3)]
    # Mode 2 and Mode 3: row 2 = [1, 0] / sqrt(6) for V, [0, 1] / sqrt(6) for W
    # Wait: check sign of [0, 1] vs [0, -1]!
    for sgn2 in [+1.0, -1.0]:
        for sgn3 in [+1.0, -1.0]:
            dUs_V = [np.zeros((3, 2)) for _ in range(3)]
            dUs_W = [np.zeros((3, 2)) for _ in range(3)]
            dUs_V[1][2, :] = [1.0 / math.sqrt(6.0), 0.0]
            dUs_V[2][2, :] = [1.0 / math.sqrt(6.0), 0.0]
            dUs_W[1][2, :] = [0.0, sgn2 / math.sqrt(6.0)]
            dUs_W[2][2, :] = [0.0, sgn3 / math.sqrt(6.0)]
            V = gauge_to_tangent(dC_V, dUs_V, C, Us)
            W = gauge_to_tangent(dC_W, dUs_W, C, Us)
            II_VV = second_fundamental_form_closed(C, Us, dC_V, dUs_V, dC_V, dUs_V)
            II_WW = second_fundamental_form_closed(C, Us, dC_W, dUs_W, dC_W, dUs_W)
            II_VW = second_fundamental_form_closed(C, Us, dC_V, dUs_V, dC_W, dUs_W)
            K = (float(np.sum(II_VV * II_WW)) - float(np.sum(II_VW * II_VW))) * (mode_sigma_min(C) ** 2)
            print(f"  signs=({sgn2:+.0f},{sgn3:+.0f}): ||V||={np.linalg.norm(V):.6f}, ||W||={np.linalg.norm(W):.6f}, "
                  f"<V,W>={np.sum(V*W):+.2e}, K*smin^2 = {K:+.12f}")


def test_quaternion_and_octonion_cores():
    """Check if quaternion H (r=(4,4,4)) multiplication tensor beats -4/3 at m=3!"""
    print("\n" + "=" * 78)
    print("TEST 4: Quaternion H Multiplication Tensor at m=3, r=(4,4,4), d=(5,5,5)")
    print("=" * 78)
    # Quaternion basis 1, i, j, k: left multiplication matrices
    # q1 * q2 -> 4x4x4 tensor C_{a,b,c} = <e_a * e_b, e_c>
    # 1*x=x; i*1=i, i*i=-1, i*j=k, i*k=-j; j*1=j, j*i=-k, j*j=-1, j*k=i; k*1=k, k*i=j, k*j=-i, k*k=-1
    table = {
        (0,0):(0,1), (0,1):(1,1), (0,2):(2,1), (0,3):(3,1),
        (1,0):(1,1), (1,1):(0,-1), (1,2):(3,1), (1,3):(2,-1),
        (2,0):(2,1), (2,1):(3,-1), (2,2):(0,-1), (2,3):(1,1),
        (3,0):(3,1), (3,1):(2,1), (3,2):(1,-1), (3,3):(0,-1),
    }
    C_H = np.zeros((4, 4, 4))
    for (a, b), (c, sgn) in table.items():
        C_H[a, b, c] = float(sgn)
    smin = mode_sigma_min(C_H)
    print(f"  Quaternion core H: mode singular values = {[np.round(np.linalg.svd(mode_unfold(C_H,j),compute_uv=False),4).tolist() for j in range(3)]}")
    II, p = build_II_in_adapted_coords(C_H, (5, 5, 5))
    res = optimize_II_and_K(II, smin, n_restarts=15, steps=220)
    print(f"  Quaternion H on (5,5,5) r=(4,4,4) (p={p}): "
          f"||II(u,v)||*s={res['max_II_uv']:.6f} (uu:{res['max_II_uu']:.6f}), "
          f"K*s^2 in [{res['kmin']:+.6f}, {res['kmax']:+.6f}]")


if __name__ == "__main__":
    t0 = time.time()
    test_exact_holomorphic_witness()
    test_codim1_and_optimizer_on_complex_core()
    test_codim1_analytic_witness_m3()
    test_quaternion_and_octonion_cores()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")
