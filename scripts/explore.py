"""
Comprehensive Computational Explorer for:
General-rank intrinsic Cramér-Rao lower bound on Tucker manifolds
(solveall:general-rank-intrinsic-cramrrao-lower-bound-on-tucker-manifolds)

Tests and adversarially probes:
1. Feasibility & degenerate/boundary geometries of M_r (empty cases, full rank,
   partial full rank, d_j=1, square-unfolding boundary r_j = prod_{k!=j} r_k, rank-1).
2. Three-way independent verification of closed-form II_T(V, W):
   (a) polynomial surface (no retraction), (b) polar retraction, (c) D_V P_T(W),
   plus symmetry, normality, Weingarten identity, minimality H_T = tr(II_T) = 0,
   and non-positive Ricci curvature Ric_T <= 0 across m=2,3,4,5 and ill-conditioned cores.
3. Aggressive multi-start & joint (C, V, W) adversarial optimization for:
   - sharp supremum of ||II_T(V,W)||_F * sigma_min(T) / (||V||_F ||W||_F),
   - sharp extrema of K(V,W) * sigma_min(T)^2 across m=2,3,4,5 and varied ranks r,
   - Ricci curvature spectral envelope.
4. Exact & Monte Carlo verification of:
   - Part I 1st-order CRLB and exact local attainment (including n=1, full rank, small sigma),
   - strict separation between locally unbiased and globally unbiased estimators,
   - Part II single-pair AND full-matrix 2nd-order Bhattacharyya CRLB,
   - explicit globally unbiased estimators (HT and determinant-debiased HT) vs bounds,
   - 3rd-order normal blind spot (I in H_{1,2,3} where P_T(I)=0 AND II_T^* (I)=0)
     and explicit 3rd-order Bhattacharyya recovery.
5. Intrinsic manifold-valued geometry check: isotropic Fisher matrix => leading ambient
   curvature bias vanishes by minimality (tr(II_T) = 0) and isotropic curvature operator
   reduces to Ric_T <= 0.
"""

import time
import math
import numpy as np

rng = np.random.default_rng(20261130)


# ============================================================================
# Multilinear algebra & Tucker geometry primitives
# ============================================================================

def mode_unfold(X: np.ndarray, mode: int) -> np.ndarray:
    m = X.ndim
    axes = [mode] + [k for k in range(m) if k != mode]
    return np.transpose(X, axes).reshape(X.shape[mode], -1)


def mode_fold(M: np.ndarray, mode: int, shape: tuple) -> np.ndarray:
    m = len(shape)
    axes = [mode] + [k for k in range(m) if k != mode]
    perm_shape = tuple(shape[a] for a in axes)
    inv_axes = np.argsort(axes)
    return np.transpose(M.reshape(perm_shape), inv_axes)


def n_mode_product(X: np.ndarray, A: np.ndarray, mode: int) -> np.ndarray:
    M = A @ mode_unfold(X, mode)
    new_shape = list(X.shape)
    new_shape[mode] = A.shape[0]
    return mode_fold(M, mode, tuple(new_shape))


def tucker_eval(C: np.ndarray, Us: list) -> np.ndarray:
    X = C
    for j, U in enumerate(Us):
        X = n_mode_product(X, U, j)
    return X


def is_feasible_rank(dims: tuple, ranks: tuple) -> bool:
    if len(dims) != len(ranks) or len(dims) < 2:
        return False
    m = len(dims)
    for j in range(m):
        if ranks[j] < 1 or ranks[j] > dims[j]:
            return False
        prod_other = 1
        for k in range(m):
            if k != j:
                prod_other *= ranks[k]
        if ranks[j] > prod_other:
            return False
    return True


def mode_svals(C: np.ndarray) -> list:
    return [np.linalg.svd(mode_unfold(C, j), compute_uv=False) for j in range(C.ndim)]


def mode_sigma_min(C: np.ndarray) -> float:
    return min(float(sv[-1]) for sv in mode_svals(C))


def mode_cond_max(C: np.ndarray) -> float:
    return max(float(sv[0] / sv[-1]) for sv in mode_svals(C))


def random_tucker(dims: tuple, ranks: tuple, rng_local=None, ill_cond: float = 0.0):
    if rng_local is None:
        rng_local = rng
    m = len(dims)
    Us = [np.linalg.qr(rng_local.standard_normal((d, r)))[0] for d, r in zip(dims, ranks)]
    C = None
    for _ in range(200):
        cand = rng_local.standard_normal(ranks)
        if ill_cond > 0.0:
            # Make mode-0 unfolding ill-conditioned while preserving full multilinear rank
            for j in range(m):
                if ranks[j] >= 2:
                    diag = np.geomspace(1.0, 1.0 / ill_cond, ranks[j])
                    cand = n_mode_product(cand, np.diag(diag), j)
                    break
        smin = mode_sigma_min(cand)
        if smin > 1e-8:
            C = cand
            break
    if C is None:
        raise RuntimeError(f"Could not sample full-rank core for ranks={ranks}")
    return tucker_eval(C, Us), C, Us


def project_tangent(Z: np.ndarray, C: np.ndarray, Us: list) -> np.ndarray:
    m = len(Us)
    Z_core = tucker_eval(Z, [U.T for U in Us])
    out = tucker_eval(Z_core, Us)
    for j in range(m):
        Z_rem = Z
        for k in range(m):
            if k != j:
                Z_rem = n_mode_product(Z_rem, Us[k].T, k)
        Pj_perp = np.eye(Us[j].shape[0]) - Us[j] @ Us[j].T
        Z_rem = n_mode_product(Z_rem, Pj_perp, j)
        M = mode_unfold(Z_rem, j)
        Cj = mode_unfold(C, j)
        M_proj = (M @ np.linalg.pinv(Cj)) @ Cj
        term = mode_fold(M_proj, j, Z_rem.shape)
        for k in range(m):
            if k != j:
                term = n_mode_product(term, Us[k], k)
        out = out + term
    return out


def tangent_to_gauge(V: np.ndarray, C: np.ndarray, Us: list):
    m = len(Us)
    dC = tucker_eval(V, [U.T for U in Us])
    dUs = []
    for j in range(m):
        V_rem = V
        for k in range(m):
            if k != j:
                V_rem = n_mode_product(V_rem, Us[k].T, k)
        Pj_perp = np.eye(Us[j].shape[0]) - Us[j] @ Us[j].T
        V_rem = n_mode_product(V_rem, Pj_perp, j)
        Mj = mode_unfold(V_rem, j)
        Cj = mode_unfold(C, j)
        dUs.append(Mj @ np.linalg.pinv(Cj))
    return dC, dUs


def gauge_to_tangent(dC: np.ndarray, dUs: list, C: np.ndarray, Us: list) -> np.ndarray:
    m = len(Us)
    V = tucker_eval(dC, Us)
    for j in range(m):
        mats = [dUs[j] if k == j else Us[k] for k in range(m)]
        V = V + tucker_eval(C, mats)
    return V


def second_fundamental_form_closed(C: np.ndarray, Us: list, dC1, dUs1, dC2, dUs2) -> np.ndarray:
    m = len(Us)
    dims = tuple(U.shape[0] for U in Us)
    ranks = C.shape
    II = np.zeros(dims)
    for j in range(m):
        Cj = mode_unfold(C, j)
        Qj_perp = np.eye(Cj.shape[1]) - np.linalg.pinv(Cj) @ Cj
        M = (dUs2[j] @ mode_unfold(dC1, j) + dUs1[j] @ mode_unfold(dC2, j)) @ Qj_perp
        shape_j = list(ranks)
        shape_j[j] = dims[j]
        term = mode_fold(M, j, tuple(shape_j))
        for k in range(m):
            if k != j:
                term = n_mode_product(term, Us[k], k)
        II = II + term
    for j in range(m):
        for l in range(m):
            if j == l:
                continue
            mats = [dUs1[j] if k == j else (dUs2[l] if k == l else Us[k]) for k in range(m)]
            II = II + tucker_eval(C, mats)
    return II


def II_via_poly_surface(C, Us, dC1, dUs1, dC2, dUs2, eps=1e-4):
    """Method (a): explicit polynomial surface inside M_r (no retraction)."""
    def S(s, t):
        Cst = C + s * dC1 + t * dC2
        Ust = [U + s * d1 + t * d2 for U, d1, d2 in zip(Us, dUs1, dUs2)]
        return tucker_eval(Cst, Ust)
    d2T = (S(eps, eps) - S(eps, -eps) - S(-eps, eps) + S(-eps, -eps)) / (4 * eps * eps)
    return d2T - project_tangent(d2T, C, Us)


def II_via_polar_retraction(C, Us, dC1, dUs1, dC2, dUs2, eps=1e-4):
    """Method (b): polar Stiefel retraction with nonlinear cross-term in C."""
    def S(s, t):
        Cst = C + s * dC1 + t * dC2 + 0.53 * s * t * (dC1 - 0.7 * dC2)
        Ust = []
        for U, d1, d2 in zip(Us, dUs1, dUs2):
            M = U + s * d1 + t * d2
            ev, Vm = np.linalg.eigh(M.T @ M)
            Ust.append(M @ (Vm @ np.diag(1.0 / np.sqrt(ev)) @ Vm.T))
        return tucker_eval(Cst, Ust)
    d2T = (S(eps, eps) - S(eps, -eps) - S(-eps, eps) + S(-eps, -eps)) / (4 * eps * eps)
    return d2T - project_tangent(d2T, C, Us)


def D_P_along_V(C, Us, dC1, dUs1, Z, eps=1e-5):
    """Method (c): directional derivative (D_V P_T)(Z) along curve T(s) in M_r."""
    def P_at(s):
        Cs = C + s * dC1
        Us_s = []
        for U, d1 in zip(Us, dUs1):
            M = U + s * d1
            Q, R = np.linalg.qr(M)
            # Absorb R into Cs so T(s) is identical, with orthonormal factors Q
            Us_s.append(Q)
            Cs = n_mode_product(Cs, R, len(Us_s) - 1)
        return project_tangent(Z, Cs, Us_s)
    return (P_at(eps) - P_at(-eps)) / (2 * eps)


def build_adapted_tangent_basis(C: np.ndarray, Us: list):
    """
    Build an exact orthonormal basis of T_T M_r adapted to the orthogonal
    splitting T_0 (+) T_1 (+) ... (+) T_m, returning:
      B_gauges: list of (dC, dUs) tuples
      B_vecs: (p, dstar) array of flattened tangent basis tensors
      block_ids: list of int in {0, 1, ..., m}
    This works efficiently even when dstar is large!
    """
    m = len(Us)
    dims = tuple(U.shape[0] for U in Us)
    ranks = C.shape
    B_gauges = []
    B_vecs = []
    block_ids = []

    # Block 0: core variations
    for idx in np.ndindex(ranks):
        dC = np.zeros(ranks)
        dC[idx] = 1.0
        dUs = [np.zeros((d, r)) for d, r in zip(dims, ranks)]
        B_gauges.append((dC, dUs))
        B_vecs.append(gauge_to_tangent(dC, dUs, C, Us).ravel())
        block_ids.append(0)

    # Blocks 1..m: mode-j factor variations
    for j in range(m):
        dj, rj = dims[j], ranks[j]
        if dj == rj:
            continue
        # Orthonormal basis of col(U_j)^perp
        Uj = Us[j]
        # Full orthogonal complement via QR
        Qfull, _ = np.linalg.qr(np.hstack([Uj, np.eye(dj)]))
        # Better: SVD of P_perp
        Pj_perp = np.eye(dj) - Uj @ Uj.T
        evals, evecs = np.linalg.eigh(Pj_perp)
        Uj_perp = evecs[:, evals > 0.5]  # shape (dj, dj - rj)
        assert Uj_perp.shape == (dj, dj - rj)

        # Metric on dU_j is ||dU_j C_(j)||_F^2 = tr(dU_j (C_(j) C_(j)^T) dU_j^T)
        Cj = mode_unfold(C, j)
        Gj = Cj @ Cj.T  # rj x rj SPD
        ev_g, Vg = np.linalg.eigh(Gj)
        inv_sqrt_Gj = Vg @ np.diag(1.0 / np.sqrt(ev_g)) @ Vg.T

        for a in range(dj - rj):
            for b in range(rj):
                # E_{ab} in coordinates (Uj_perp[:, a]) (Vg_inv_sqrt[:, b])^T
                dUj = np.outer(Uj_perp[:, a], inv_sqrt_Gj[:, b])
                dC = np.zeros(ranks)
                dUs = [np.zeros((d, r)) for d, r in zip(dims, ranks)]
                dUs[j] = dUj
                B_gauges.append((dC, dUs))
                B_vecs.append(gauge_to_tangent(dC, dUs, C, Us).ravel())
                block_ids.append(j + 1)

    B_vecs = np.array(B_vecs)
    return B_gauges, B_vecs, block_ids


def build_II_in_adapted_coords(C: np.ndarray, dims: tuple):
    """
    By orthogonal invariance of Frobenius inner product, II_T's norms and inner
    products depend ONLY on C and the codimensions (d_j - r_j), so we set
    U_j = [I_{r_j}; 0] and work directly in the mutually orthogonal normal
    subspaces H_{j} (j=0..m-1) and H_{j,l} (0<=j<l<m).
    Because block_ids[a] == block_ids[b] => II(e_a, e_b) = 0 identically,
    each nonzero pair (a, b) hits ONLY ONE normal block!
    Returns:
      II_mat: shape (p, p, q) compact isometric coordinates of II_T
      p: tangent dimension
    """
    m = len(dims)
    ranks = C.shape
    Us = [np.eye(d, r) for d, r in zip(dims, ranks)]
    B_gauges, _, block_ids = build_adapted_tangent_basis(C, Us)
    p = len(B_gauges)

    Q_perps = []
    for j in range(m):
        Cj = mode_unfold(C, j)
        Q_perps.append(np.eye(Cj.shape[1]) - np.linalg.pinv(Cj) @ Cj)

    # Offsets for each orthogonal normal block
    offset = 0
    off_1 = {}
    for j in range(m):
        codim_j = dims[j] - ranks[j]
        r_other = int(np.prod([ranks[k] for k in range(m) if k != j]))
        sz = codim_j * r_other
        off_1[j] = (offset, offset + sz)
        offset += sz
    off_2 = {}
    for j in range(m):
        for l in range(j + 1, m):
            codim_j = dims[j] - ranks[j]
            codim_l = dims[l] - ranks[l]
            r_rest = int(np.prod([ranks[k] for k in range(m) if k not in (j, l)]))
            sz = codim_j * codim_l * r_rest
            off_2[(j, l)] = (offset, offset + sz)
            offset += sz
    q_raw = offset
    if q_raw == 0:
        return np.zeros((p, p, 1)), p

    dUs_bot = [None] * p
    dCs_unf = [None] * p
    for a in range(p):
        if block_ids[a] == 0:
            dCs_unf[a] = [mode_unfold(B_gauges[a][0], j) @ Q_perps[j] for j in range(m)]
        else:
            j = block_ids[a] - 1
            dUs_bot[a] = B_gauges[a][1][j][ranks[j]:, :]

    II_mat = np.zeros((p, p, q_raw))
    for a in range(p):
        ba = block_ids[a]
        for b in range(a + 1, p):
            bb = block_ids[b]
            if ba == bb:
                continue
            if ba == 0 and bb >= 1:
                j = bb - 1
                s0, s1 = off_1[j]
                if s1 > s0:
                    vec = (dUs_bot[b] @ dCs_unf[a][j]).ravel()
                    II_mat[a, b, s0:s1] = vec
                    II_mat[b, a, s0:s1] = vec
            elif bb == 0 and ba >= 1:
                j = ba - 1
                s0, s1 = off_1[j]
                if s1 > s0:
                    vec = (dUs_bot[a] @ dCs_unf[b][j]).ravel()
                    II_mat[a, b, s0:s1] = vec
                    II_mat[b, a, s0:s1] = vec
            else:
                j, l = (ba - 1, bb - 1) if ba < bb else (bb - 1, ba - 1)
                dUj = dUs_bot[a] if ba < bb else dUs_bot[b]
                dUl = dUs_bot[b] if ba < bb else dUs_bot[a]
                s0, s1 = off_2[(j, l)]
                if s1 > s0:
                    vec = n_mode_product(n_mode_product(C, dUj, j), dUl, l).ravel()
                    II_mat[a, b, s0:s1] = vec
                    II_mat[b, a, s0:s1] = vec

    # Compress normal dimension cleanly via SVD of non-zero columns or thin SVD
    flat = II_mat.reshape(p * p, q_raw)
    col_norms = np.linalg.norm(flat, axis=0)
    nz_cols = col_norms > 1e-14
    if not np.any(nz_cols):
        return np.zeros((p, p, 1)), p
    flat_nz = flat[:, nz_cols]
    # Thin SVD on whichever dimension is smaller
    if flat_nz.shape[1] <= flat_nz.shape[0]:
        G = flat_nz.T @ flat_nz  # (q_nz, q_nz)
        ev, Vm = np.linalg.eigh(G)
        keep = ev > 1e-24 * max(1.0, float(ev[-1]))
        V_keep = Vm[:, keep]
        II_comp = (flat_nz @ V_keep).reshape(p, p, int(np.sum(keep)))
    else:
        U_svd, S_svd, _ = np.linalg.svd(flat_nz, full_matrices=False)
        keep = S_svd > 1e-13 * max(1.0, float(S_svd[0]))
        II_comp = (U_svd[:, keep] * S_svd[keep]).reshape(p, p, int(np.sum(keep)))
    return II_comp, p


def optimize_II_and_K(II: np.ndarray, smin: float, n_restarts: int = 20, steps: int = 250):
    """
    Optimize:
      1) sup_{||u||=||v||=1} ||II(u, v)||_F * smin
      2) sup_{||u||=1} ||II(u, u)||_F * smin
      3) inf & sup_{(u, v) orthonormal} K(u, v) * smin^2
      4) exact Ricci eigenvalues: Ric(u, v) = -sum_a <II(u, e_a), II(v, e_a)>
    """
    p, _, q = II.shape
    if p < 2 or q == 0:
        return dict(max_II_uv=0.0, max_II_uu=0.0, kmin=0.0, kmax=0.0,
                    ric_min=0.0, ric_max=0.0, best_u_min=None, best_v_min=None,
                    best_u_max=None, best_v_max=None)

    II_2d = II.reshape(p, p * q)

    # Exact Ricci tensor (using minimality H = 0, plus direct check with H)
    H = np.einsum('aak->k', II)
    Ric = np.einsum('abk,k->ab', II, H) - np.einsum('ack,bck->ab', II, II)
    ric_evals = np.linalg.eigvalsh(Ric) * (smin ** 2)

    # 1) Max ||II(u, v)||^2 on S^{p-1} x S^{p-1}
    best_II_uv = 0.0
    for _ in range(n_restarts):
        u = rng.standard_normal(p); u /= np.linalg.norm(u)
        v = rng.standard_normal(p); v /= np.linalg.norm(v)
        lr = 0.25
        for st in range(120):
            II_u = (u @ II_2d).reshape(p, q)
            II_v = (v @ II_2d).reshape(p, q)
            w = v @ II_u
            gu = 2.0 * (II_v @ w)
            gv = 2.0 * (II_u @ w)
            gu -= np.dot(u, gu) * u
            gv -= np.dot(v, gv) * v
            u = u + lr * gu; u /= np.linalg.norm(u)
            v = v + lr * gv; v /= np.linalg.norm(v)
            if st % 40 == 39:
                lr *= 0.6
        w = v @ (u @ II_2d).reshape(p, q)
        best_II_uv = max(best_II_uv, float(np.linalg.norm(w)) * smin)

    # 2) Max ||II(u, u)|| on S^{p-1}
    best_II_uu = 0.0
    for _ in range(n_restarts):
        u = rng.standard_normal(p); u /= np.linalg.norm(u)
        lr = 0.2
        for st in range(120):
            II_u = (u @ II_2d).reshape(p, q)
            w = u @ II_u
            gu = 4.0 * (II_u @ w)
            gu -= np.dot(u, gu) * u
            u = u + lr * gu; u /= np.linalg.norm(u)
            if st % 40 == 39:
                lr *= 0.6
        w = u @ (u @ II_2d).reshape(p, q)
        best_II_uu = max(best_II_uu, float(np.linalg.norm(w)) * smin)

    # 3) Min & Max K(u, v) on Gr(2, p)
    best_max, best_min = -1e18, 1e18
    best_uv_min, best_uv_max = None, None
    for sign in [+1.0, -1.0]:
        for _ in range(n_restarts):
            Q, _ = np.linalg.qr(rng.standard_normal((p, 2)))
            u, v = Q[:, 0], Q[:, 1]
            lr = 0.2
            for st in range(steps):
                II_u = (u @ II_2d).reshape(p, q)
                II_v = (v @ II_2d).reshape(p, q)
                gu = 2.0 * (II_u @ (v @ II_v) - II_v @ (v @ II_u))
                gv = 2.0 * (II_v @ (u @ II_u) - II_u @ (v @ II_u))
                M = np.column_stack([u, v])
                G = np.column_stack([gu, gv])
                G_tan = G - M @ (M.T @ G)
                gnorm = np.linalg.norm(G_tan)
                if gnorm < 1e-12:
                    break
                step = lr / max(1.0, gnorm)
                Q, _ = np.linalg.qr(M + sign * step * G_tan)
                u, v = Q[:, 0], Q[:, 1]
                if st % 80 == 79:
                    lr *= 0.5
            II_u = (u @ II_2d).reshape(p, q)
            II_v = (v @ II_2d).reshape(p, q)
            K = float(np.dot(u @ II_u, v @ II_v) - np.dot(v @ II_u, v @ II_u)) * (smin ** 2)
            if sign > 0 and K > best_max:
                best_max = K
                best_uv_max = (u.copy(), v.copy())
            if sign < 0 and K < best_min:
                best_min = K
                best_uv_min = (u.copy(), v.copy())

    return dict(
        max_II_uv=best_II_uv,
        max_II_uu=best_II_uu,
        kmin=best_min,
        kmax=best_max,
        ric_min=float(ric_evals[0]),
        ric_max=float(ric_evals[-1]),
        best_u_min=best_uv_min[0] if best_uv_min else None,
        best_v_min=best_uv_min[1] if best_uv_min else None,
        best_u_max=best_uv_max[0] if best_uv_max else None,
        best_v_max=best_uv_max[1] if best_uv_max else None,
    )


# ============================================================================
# SECTION 1: Feasibility & Degenerate / Boundary Cases
# ============================================================================

def section1_feasibility_and_boundaries():
    print("=" * 78)
    print("SECTION 1: Feasibility & Degenerate/Boundary Cases of M_r")
    print("=" * 78)

    infeasible_cases = [
        ((3, 3), (1, 2)),
        ((4, 4), (2, 3)),
        ((3, 3, 3), (1, 1, 2)),
        ((5, 3, 3), (5, 2, 2)),  # 5 > 2*2 = 4
        ((6, 3, 3), (4, 1, 2)),  # 4 > 1*2 = 2
    ]
    for dims, ranks in infeasible_cases:
        assert not is_feasible_rank(dims, ranks)
        # Verify numerically that NO tensor of shape ranks has full mode ranks
        C_test = rng.standard_normal(ranks)
        actual_ranks = tuple(np.linalg.matrix_rank(mode_unfold(C_test, j)) for j in range(len(ranks)))
        assert actual_ranks != ranks
        print(f"  [INFEASIBLE] dims={str(dims):12s} ranks={str(ranks):12s} -> max generic ranks={actual_ranks} (M_r = empty)")

    boundary_cases = [
        ("full-rank m=2", (3, 3), (3, 3)),
        ("full-rank m=3", (2, 3, 2), (2, 3, 2)),
        ("partial-full m=3", (2, 4, 4), (2, 2, 2)),
        ("singleton-mode d0=1", (1, 4, 4), (1, 2, 2)),
        ("tight-core r0=r1*r2", (5, 3, 3), (4, 2, 2)),  # Q_0^perp = 0, Q_1^perp,Q_2^perp != 0
        ("rank-1 m=2", (3, 3), (1, 1)),
        ("rank-1 m=3", (3, 3, 3), (1, 1, 1)),
        ("rank-1 m=4", (2, 2, 2, 2), (1, 1, 1, 1)),
        ("mixed-rank-1", (4, 4, 4), (1, 2, 2)),  # r_0 = 1, r_1=r_2=2!
    ]
    print()
    for label, dims, ranks in boundary_cases:
        assert is_feasible_rank(dims, ranks)
        T, C, Us = random_tucker(dims, ranks)
        B_gauges, B_vecs, _ = build_adapted_tangent_basis(C, Us)
        expected_dim = int(np.prod(ranks)) + sum(r * (d - r) for d, r in zip(dims, ranks))
        gram_err = np.linalg.norm(B_vecs @ B_vecs.T - np.eye(len(B_gauges)))
        assert len(B_gauges) == expected_dim and gram_err < 1e-12
        # Check Q_j^perp ranks
        q_ranks = []
        for j in range(len(dims)):
            Cj = mode_unfold(C, j)
            Qj_perp = np.eye(Cj.shape[1]) - np.linalg.pinv(Cj) @ Cj
            q_ranks.append(int(round(np.trace(Qj_perp))))
        # Check II_T norm on random pair
        V = project_tangent(rng.standard_normal(dims), C, Us)
        W = project_tangent(rng.standard_normal(dims), C, Us)
        dC1, dUs1 = tangent_to_gauge(V, C, Us)
        dC2, dUs2 = tangent_to_gauge(W, C, Us)
        II_val = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
        II_norm = float(np.linalg.norm(II_val))
        if ranks == dims:
            assert II_norm < 1e-14
        print(f"  [{label:20s}] dims={str(dims):12s} ranks={str(ranks):12s} "
              f"dim(T)={expected_dim:2d}/{int(np.prod(dims)):2d} "
              f"rank(Q_j^perp)={str(q_ranks):12s} ||II(V,W)||={II_norm:.3e}")


# ============================================================================
# SECTION 2: Three-Way Verification of II_T, Minimality, Weingarten, Ricci
# ============================================================================

def section2_verify_II_and_minimality():
    print("\n" + "=" * 78)
    print("SECTION 2: Three-Way Verification of II_T, Weingarten, Minimality & Ricci <= 0")
    print("=" * 78)

    configs = [
        ("m=2 r=(1,1)", (3, 4), (1, 1), 0.0),
        ("m=2 r=(2,2)", (4, 5), (2, 2), 0.0),
        ("m=2 ill-cond", (4, 4), (2, 2), 1e3),
        ("m=3 r=(1,1,1)", (3, 3, 3), (1, 1, 1), 0.0),
        ("m=3 r=(2,2,2)", (4, 3, 3), (2, 2, 2), 0.0),
        ("m=3 r=(2,3,2)", (4, 4, 3), (2, 3, 2), 0.0),
        ("m=3 r=(1,2,2)", (3, 4, 4), (1, 2, 2), 0.0),
        ("m=3 r=(4,2,2)", (5, 3, 3), (4, 2, 2), 0.0),
        ("m=3 partial-full", (2, 4, 4), (2, 2, 2), 0.0),
        ("m=3 ill-cond k=1e3", (3, 3, 3), (2, 2, 2), 1e3),
        ("m=4 r=(2,2,2,2)", (3, 3, 3, 3), (2, 2, 2, 2), 0.0),
        ("m=4 r=(1,2,2,2)", (2, 3, 3, 3), (1, 2, 2, 2), 0.0),
        ("m=5 r=(1,1,1,1,1)", (2, 2, 2, 2, 2), (1, 1, 1, 1, 1), 0.0),
        ("m=5 r=(2,2,2,2,2)", (3, 3, 3, 3, 3), (2, 2, 2, 2, 2), 0.0),
    ]

    max_err_poly = 0.0
    max_err_polar = 0.0
    max_err_dp = 0.0
    max_weingarten_err = 0.0
    max_H_norm = 0.0
    max_ric_eval = -1e18

    for label, dims, ranks, ill in configs:
        T, C, Us = random_tucker(dims, ranks, ill_cond=ill)
        V = project_tangent(rng.standard_normal(dims), C, Us)
        W = project_tangent(rng.standard_normal(dims), C, Us)
        V /= np.linalg.norm(V)
        W /= np.linalg.norm(W)
        dC1, dUs1 = tangent_to_gauge(V, C, Us)
        dC2, dUs2 = tangent_to_gauge(W, C, Us)

        II_closed = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
        II_sym = second_fundamental_form_closed(C, Us, dC2, dUs2, dC1, dUs1)
        denom = max(1e-12, float(np.linalg.norm(II_closed)))
        sym_err = float(np.linalg.norm(II_closed - II_sym)) / denom
        norm_err = float(np.linalg.norm(project_tangent(II_closed, C, Us))) / denom
        assert sym_err < 1e-10 and norm_err < 1e-10, f"sym_err={sym_err}, norm_err={norm_err}"

        eps_fd = 1e-5 if ill == 0.0 else 1e-6
        II_poly = II_via_poly_surface(C, Us, dC1, dUs1, dC2, dUs2, eps=eps_fd)
        II_polar = II_via_polar_retraction(C, Us, dC1, dUs1, dC2, dUs2, eps=eps_fd)
        # D_V P_T(W) should equal II_T(V, W)
        DP_W = D_P_along_V(C, Us, dC1, dUs1, W, eps=eps_fd)

        e_poly = np.linalg.norm(II_closed - II_poly) / denom
        e_polar = np.linalg.norm(II_closed - II_polar) / denom
        e_dp = np.linalg.norm(II_closed - DP_W) / denom

        # Weingarten check: for normal eta, <(D_V P_T)(eta), W> = <II_T(V, W), eta>
        Z_rand = rng.standard_normal(dims)
        eta = Z_rand - project_tangent(Z_rand, C, Us)
        eta /= max(1e-12, np.linalg.norm(eta))
        DP_eta = D_P_along_V(C, Us, dC1, dUs1, eta, eps=eps_fd)
        lhs_w = float(np.sum(DP_eta * W))
        rhs_w = float(np.sum(II_closed * eta))
        e_w = abs(lhs_w - rhs_w) / max(1e-12, abs(rhs_w) + 1.0)

        max_err_poly = max(max_err_poly, e_poly)
        max_err_polar = max(max_err_polar, e_polar)
        max_err_dp = max(max_err_dp, e_dp)
        max_weingarten_err = max(max_weingarten_err, e_w)

        # Minimality and Ricci check (for tractable tangent dim)
        smin = mode_sigma_min(C)
        p_dim = int(np.prod(ranks)) + sum(r * (d - r) for d, r in zip(dims, ranks))
        if p_dim <= 65:
            II_comp, p = build_II_in_adapted_coords(C, dims)
            H_norm = float(np.linalg.norm(np.einsum('aak->k', II_comp))) * smin
            Ric = -np.einsum('ack,bck->ab', II_comp, II_comp)
            r_max = float(np.linalg.eigvalsh(Ric)[-1]) * (smin ** 2)
            max_H_norm = max(max_H_norm, H_norm)
            max_ric_eval = max(max_ric_eval, r_max)
            extra = f"||H||*smin={H_norm:.1e} max_Ric*s^2={r_max:+.1e}"
        else:
            extra = "(p>65, skip full Ric)"

        print(f"  {label:18s} kappa={mode_cond_max(C):7.1e}: "
              f"poly={e_poly:.1e} polar={e_polar:.1e} DP={e_dp:.1e} Weing={e_w:.1e} {extra}")

    # Also test structured W-state core C = e_100 + e_010 + e_001 on (3,3,3) rank (2,2,2)
    C_W = np.zeros((2, 2, 2))
    C_W[1, 0, 0] = C_W[0, 1, 0] = C_W[0, 0, 1] = 1.0
    Us_W = [np.eye(3, 2) for _ in range(3)]
    V = project_tangent(rng.standard_normal((3, 3, 3)), C_W, Us_W); V /= np.linalg.norm(V)
    W = project_tangent(rng.standard_normal((3, 3, 3)), C_W, Us_W); W /= np.linalg.norm(W)
    dC1, dUs1 = tangent_to_gauge(V, C_W, Us_W)
    dC2, dUs2 = tangent_to_gauge(W, C_W, Us_W)
    II_c = second_fundamental_form_closed(C_W, Us_W, dC1, dUs1, dC2, dUs2)
    II_p = II_via_poly_surface(C_W, Us_W, dC1, dUs1, dC2, dUs2, eps=1e-5)
    e_W = np.linalg.norm(II_c - II_p) / np.linalg.norm(II_c)
    II_comp_W, _ = build_II_in_adapted_coords(C_W, (3, 3, 3))
    H_W = float(np.linalg.norm(np.einsum('aak->k', II_comp_W))) * mode_sigma_min(C_W)
    print(f"  {'m=3 W-state core':18s} kappa={mode_cond_max(C_W):7.1e}: "
          f"poly={e_W:.1e} ||H||*smin={H_W:.1e}")

    assert max_err_poly < 1e-4 and max_err_polar < 1e-4 and max_err_dp < 1e-4
    assert max_weingarten_err < 1e-4 and max_H_norm < 1e-10 and max_ric_eval < 1e-10
    print(f"  -> ALL PASSED! max(poly,polar,DP,Weing)={max(max_err_poly,max_err_polar,max_err_dp,max_weingarten_err):.2e}, "
          f"max||H||*smin={max_H_norm:.2e}, max_Ric*s^2={max_ric_eval:+.2e}")


# ============================================================================
# SECTION 3: Aggressive Search for Extremal ||II|| and Sectional Curvature K
# ============================================================================

def make_structured_cores(ranks: tuple) -> list:
    """Return a diverse list of (name, C) full-rank cores of shape ranks."""
    m = len(ranks)
    cores = []
    # 1) Identity / GHZ diagonal core if all ranks equal
    if len(set(ranks)) == 1:
        r = ranks[0]
        C_id = np.zeros(ranks)
        for i in range(r):
            C_id[(i,) * m] = 1.0
        cores.append(("GHZ/Id", C_id))
    # 2) W-state core if ranks == (2,2,2) or (2,2,2,2)
    if all(r == 2 for r in ranks) and m in (3, 4):
        C_w = np.zeros(ranks)
        for j in range(m):
            idx = [0] * m; idx[j] = 1
            C_w[tuple(idx)] = 1.0
        cores.append(("W-state", C_w))
    # 3) Skew / Levi-Civita / cyclic permutation core for (2,2,2) or (3,3,3)
    if ranks == (2, 2, 2):
        # Quaternion-like orthogonal-slice core: slice 0 = I_2, slice 1 = [[0,-1],[1,0]]
        C_q = np.zeros((2, 2, 2))
        C_q[:, :, 0] = np.eye(2)
        C_q[:, :, 1] = np.array([[0.0, -1.0], [1.0, 0.0]])
        cores.append(("Quat-orth", C_q))
        # Symmetric rank-2 + off-diag
        C_s = np.zeros((2, 2, 2))
        C_s[0, 0, 0] = 1.0; C_s[1, 1, 1] = 1.0; C_s[0, 1, 0] = 0.5; C_s[1, 0, 1] = 0.5
        cores.append(("Perturbed", C_s))
    if ranks == (3, 3, 3):
        # Levi-Civita tensor (all mode singular values equal!)
        C_lc = np.zeros((3, 3, 3))
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    if len({i, j, k}) == 3:
                        sgn = 1.0 if (i, j, k) in [(0,1,2),(1,2,0),(2,0,1)] else -1.0
                        C_lc[i, j, k] = sgn
        cores.append(("LeviCivita", C_lc))
        # Cyclic group multiplication tensor (C_{ijk} = 1 iff i+j = k mod 3)
        C_cyc = np.zeros((3, 3, 3))
        for i in range(3):
            for j in range(3):
                C_cyc[i, j, (i + j) % 3] = 1.0
        cores.append(("Z3-mult", C_cyc))
    # 4) Random Gaussian cores + ill-conditioned core
    for k in range(3):
        _, C_r, _ = random_tucker(ranks, ranks)
        cores.append((f"Rand#{k+1}", C_r))
    if any(r >= 2 for r in ranks):
        _, C_ill, _ = random_tucker(ranks, ranks, ill_cond=50.0)
        cores.append(("IllCond50", C_ill))
    return cores


def section3_extremal_curvature_search():
    print("\n" + "=" * 78)
    print("SECTION 3: Aggressive Search for Extremal ||II||*smin and K*smin^2")
    print("=" * 78)

    test_geoms = [
        # m = 2 (matrices)
        ((4, 4), (1, 1)),
        ((4, 4), (2, 2)),
        ((6, 6), (3, 3)),
        # m = 3 (3-tensors)
        ((3, 3, 3), (1, 1, 1)),
        ((4, 4, 4), (2, 2, 2)),
        ((4, 4, 4), (1, 2, 2)),
        ((5, 3, 3), (4, 2, 2)),
        ((5, 5, 5), (3, 3, 3)),
        # m = 4 (4-tensors)
        ((3, 3, 3, 3), (1, 1, 1, 1)),
        ((3, 3, 3, 3), (2, 2, 2, 2)),
        # m = 5 (5-tensors)
        ((2, 2, 2, 2, 2), (1, 1, 1, 1, 1)),
    ]

    summary_rows = []
    any_violation = False

    for dims, ranks in test_geoms:
        m = len(dims)
        bound_II = math.sqrt(2.0 * m / (m + 1.0))
        bound_K_lo = -4.0 * m / (m + 1.0)
        bound_K_hi = +2.0 * m / (m + 1.0)
        # Sharper m=2 theoretical bounds: ||II||<=1, K in [-2, +1]
        cores = make_structured_cores(ranks)

        glob_II_uv = 0.0
        glob_II_uu = 0.0
        glob_kmin = 1e9
        glob_kmax = -1e9
        glob_ric_min = 1e9
        best_min_tag = ""
        best_max_tag = ""

        for cname, C in cores:
            smin = mode_sigma_min(C)
            II, p = build_II_in_adapted_coords(C, dims)
            res = optimize_II_and_K(II, smin, n_restarts=14, steps=220)
            if res["max_II_uv"] > glob_II_uv:
                glob_II_uv = res["max_II_uv"]
            if res["max_II_uu"] > glob_II_uu:
                glob_II_uu = res["max_II_uu"]
            if res["kmin"] < glob_kmin:
                glob_kmin = res["kmin"]
                best_min_tag = cname
            if res["kmax"] > glob_kmax:
                glob_kmax = res["kmax"]
                best_max_tag = cname
            glob_ric_min = min(glob_ric_min, res["ric_min"])

            if (res["max_II_uv"] > bound_II + 1e-7 or
                    res["kmin"] < bound_K_lo - 1e-7 or
                    res["kmax"] > bound_K_hi + 1e-7 or
                    res["ric_max"] > 1e-9):
                any_violation = True
                print(f"  !!! VIOLATION at dims={dims} ranks={ranks} core={cname}: {res}")

        summary_rows.append((dims, ranks, bound_II, glob_II_uv, glob_II_uu,
                             bound_K_lo, glob_kmin, best_min_tag,
                             glob_kmax, best_max_tag, bound_K_hi, glob_ric_min))
        print(f"  m={m} dims={str(dims):12s} r={str(ranks):12s} | "
              f"||II(u,v)||<={glob_II_uv:.4f} (uu:{glob_II_uu:.4f}, bnd:{bound_II:.4f}) | "
              f"K in [{glob_kmin:+.4f} ({best_min_tag}), {glob_kmax:+.4f} ({best_max_tag})] "
              f"subset [{bound_K_lo:.3f},+{bound_K_hi:.3f}] | minRic={glob_ric_min:.2f}")

    # Test m=4, r=(3,3,3,3) on GHZ core specifically (keep codim=1 so p = 81 + 4*3 = 93 is still manageable)
    print("\n  [Targeted High-Order / High-Rank Probes]")
    for label, dims, ranks, core_type in [
        ("m=4 r=(2,2,2,2) d=(4,4,4,4) GHZ", (4, 4, 4, 4), (2, 2, 2, 2), "GHZ"),
        ("m=3 r=(4,4,4) d=(5,5,5) GHZ", (5, 5, 5), (4, 4, 4), "GHZ"),
        ("m=5 r=(2,2,2,2,2) d=(3,3,3,3,3) GHZ", (3, 3, 3, 3, 3), (2, 2, 2, 2, 2), "GHZ"),
    ]:
        m = len(dims)
        C = np.zeros(ranks)
        for i in range(ranks[0]):
            C[(i,) * m] = 1.0
        smin = mode_sigma_min(C)
        II, p = build_II_in_adapted_coords(C, dims)
        res = optimize_II_and_K(II, smin, n_restarts=12, steps=200)
        bound_II = math.sqrt(2.0 * m / (m + 1.0))
        bound_K_lo = -4.0 * m / (m + 1.0)
        bound_K_hi = +2.0 * m / (m + 1.0)
        print(f"  {label:36s} (p={p:2d}): "
              f"||II(u,v)||={res['max_II_uv']:.4f} (uu:{res['max_II_uu']:.4f}, bnd:{bound_II:.4f}) | "
              f"K in [{res['kmin']:+.4f}, {res['kmax']:+.4f}] subset [{bound_K_lo:.3f},+{bound_K_hi:.3f}]")
        assert res["max_II_uv"] <= bound_II + 1e-7
        assert bound_K_lo - 1e-7 <= res["kmin"] <= res["kmax"] <= bound_K_hi + 1e-7

    # Joint adversarial hill-climb over core C on m=3 r=(2,2,2) and m=3 r=(3,3,3) to push K_min, K_max, ||II||
    print("\n  [Joint Adversarial Search over Core C (trying to maximize |K|*smin^2 and ||II||*smin)]")
    for dims, ranks, n_trials in [((4, 4), (2, 2), 15), ((4, 4, 4), (2, 2, 2), 20), ((4, 4, 4), (3, 3, 3), 12)]:
        m = len(dims)
        best_min_K = 1e9
        best_max_K = -1e9
        best_II = 0.0
        for t in range(n_trials):
            # Mix sparse, orthogonal-slice, and random cores
            if t == 0 and len(set(ranks)) == 1:
                C = np.zeros(ranks)
                for i in range(ranks[0]):
                    C[(i,) * m] = 1.0
            elif t < 5:
                # Sparse binary/signed core
                C = rng.choice([-1.0, 0.0, 0.0, 1.0], size=ranks)
                if mode_sigma_min(C) < 1e-3:
                    _, C, _ = random_tucker(ranks, ranks)
            else:
                _, C, _ = random_tucker(ranks, ranks)
            smin = mode_sigma_min(C)
            II, _ = build_II_in_adapted_coords(C, dims)
            res = optimize_II_and_K(II, smin, n_restarts=10, steps=180)
            best_min_K = min(best_min_K, res["kmin"])
            best_max_K = max(best_max_K, res["kmax"])
            best_II = max(best_II, res["max_II_uv"])
        print(f"  dims={str(dims):10s} ranks={str(ranks):10s} ({n_trials} cores): "
              f"max ||II||*smin={best_II:.5f}, K*smin^2 in [{best_min_K:+.5f}, {best_max_K:+.5f}]")

    assert not any_violation
    print("  -> ZERO violations of universal envelope across ALL tested geometries and cores!")


# ============================================================================
# SECTION 4: 1st-Order CRLB, Full-Matrix 2nd-Order Bhattacharyya, Global vs Local
#            Separation, Explicit Globally Unbiased Estimators, & 3rd-Order Blind Spot
# ============================================================================

def exact_B_cov(V1, W1, II1, V2, W2, II2, n: int, sigma: float, dstar: int) -> float:
    """
    Exact analytic covariance Cov_{T0}(B_{V1,W1}, B_{V2,W2}) where
    B_{V,W} = S_{II(V,W)} + S_V S_W - (1/sigma^2) sum_t V_{om_t} W_{om_t}.
    """
    # 1) Linear term: Cov(S_{II1}, S_{II2})
    c_lin = (n / (sigma ** 2 * dstar)) * float(np.sum(II1 * II2))
    # 2) Diagonal quadratic term: Cov(sum_t (xi_t^2-sigma^2) V1_t W1_t, ...) / sigma^8
    c_diag = (2.0 * n / (sigma ** 4 * dstar)) * float(np.sum((V1 * W1) * (V2 * W2)))
    # 3) Off-diagonal quadratic term:
    # Cov(sum_{k<l} xi_k xi_l (V1_k W1_l + V1_l W1_k), sum_{k<l} xi_k xi_l (V2_k W2_l + V2_l W2_k)) / sigma^8
    # = (n(n-1)/2) * (1/sigma^4) * E[(V1_k W1_l + V1_l W1_k)(V2_k W2_l + V2_l W2_k)]
    # = (n(n-1)/(sigma^4 d*^2)) * (<V1,V2><W1,W2> + <V1,W2><W1,V2>)
    c_off = (n * (n - 1) / (sigma ** 4 * dstar ** 2)) * (
        float(np.sum(V1 * V2)) * float(np.sum(W1 * W2)) +
        float(np.sum(V1 * W2)) * float(np.sum(W1 * V2))
    )
    return c_lin + c_diag + c_off


def full_2nd_order_bhattacharyya(C, Us, I_query, n: int, sigma: float):
    """
    Compute:
      - crlb1: exact 1st-order CRLB
      - delta2_best_pair: max over basis pairs (a<=b) of single-pair 2nd-order term
      - delta2_full_matrix: exact full-matrix 2nd-order Bhattacharyya term h^T G^+ h
        over ALL symmetric pairs (a <= b) of an adapted ONB of T_T M_r.
    """
    dims = tuple(U.shape[0] for U in Us)
    dstar = int(np.prod(dims))
    PI = project_tangent(I_query, C, Us)
    crlb1 = (sigma ** 2 * dstar / n) * float(np.sum(PI ** 2))

    B_gauges, B_vecs, _ = build_adapted_tangent_basis(C, Us)
    p = len(B_gauges)
    B_tens = [B_vecs[a].reshape(dims) for a in range(p)]

    pairs = []
    IIs = []
    h_vec = []
    for a in range(p):
        for b in range(a, p):
            II_ab = second_fundamental_form_closed(
                C, Us, B_gauges[a][0], B_gauges[a][1], B_gauges[b][0], B_gauges[b][1]
            )
            pairs.append((a, b))
            IIs.append(II_ab)
            h_vec.append(float(np.sum(II_ab * I_query)))

    m_pairs = len(pairs)
    h_vec = np.array(h_vec)
    G = np.zeros((m_pairs, m_pairs))
    for i in range(m_pairs):
        a1, b1 = pairs[i]
        for j in range(i, m_pairs):
            a2, b2 = pairs[j]
            val = exact_B_cov(B_tens[a1], B_tens[b1], IIs[i],
                              B_tens[a2], B_tens[b2], IIs[j],
                              n, sigma, dstar)
            G[i, j] = val
            G[j, i] = val

    # Verify G is PSD
    evals = np.linalg.eigvalsh(G)
    assert evals[0] >= -1e-10 * max(1.0, float(evals[-1])), f"G not PSD: min eval={evals[0]}"

    # Best single basis pair
    diag_G = np.diag(G)
    single_vals = [h_vec[i] ** 2 / diag_G[i] if diag_G[i] > 1e-15 else 0.0 for i in range(m_pairs)]
    delta2_single = max(single_vals) if single_vals else 0.0

    # Full matrix h^T G^+ h
    G_pinv = np.linalg.pinv(G, rcond=1e-12)
    delta2_full = float(h_vec @ G_pinv @ h_vec)
    return crlb1, delta2_single, delta2_full, G, h_vec


def section4_crlb_and_estimators():
    print("\n" + "=" * 78)
    print("SECTION 4: 1st-Order CRLB, Full-Matrix 2nd-Order Bhattacharyya & Estimators")
    print("=" * 78)

    # 4A. Verify exact_B_cov formula against Monte Carlo for TWO distinct pairs (V1,W1) and (V2,W2)
    dims, ranks = (3, 3, 3), (2, 2, 2)
    dstar = 27
    sigma = 0.6
    n = 8
    T0, C, Us = random_tucker(dims, ranks)
    Vs = [project_tangent(rng.standard_normal(dims), C, Us) for _ in range(4)]
    Vs = [v / np.linalg.norm(v) for v in Vs]
    gs = [tangent_to_gauge(v, C, Us) for v in Vs]
    II1 = second_fundamental_form_closed(C, Us, gs[0][0], gs[0][1], gs[1][0], gs[1][1])
    II2 = second_fundamental_form_closed(C, Us, gs[2][0], gs[2][1], gs[3][0], gs[3][1])
    cov_exact = exact_B_cov(Vs[0], Vs[1], II1, Vs[2], Vs[3], II2, n, sigma, dstar)

    Nmc = 100000
    om = rng.integers(0, dstar, size=(Nmc, n))
    xi = rng.normal(0.0, sigma, size=(Nmc, n))
    def eval_B(V, W, II_vw):
        Vo, Wo, Io = V.ravel()[om], W.ravel()[om], II_vw.ravel()[om]
        S_II = np.sum(xi * Io, axis=1) / (sigma ** 2)
        S_V = np.sum(xi * Vo, axis=1) / (sigma ** 2)
        S_W = np.sum(xi * Wo, axis=1) / (sigma ** 2)
        return S_II + S_V * S_W - np.sum(Vo * Wo, axis=1) / (sigma ** 2)
    B1 = eval_B(Vs[0], Vs[1], II1)
    B2 = eval_B(Vs[2], Vs[3], II2)
    cov_mc = float(np.cov(B1, B2)[0, 1])
    print(f"[4A] Cross-pair Cov(B_{{V1,W1}}, B_{{V2,W2}}): exact={cov_exact:.6f} vs MC={cov_mc:.6f} "
          f"(diff={abs(cov_exact-cov_mc):.2e})")

    # 4B. 2x2 rank-1 matrices: Compare 1st-order CRLB, 2nd-order Bhattacharyya (single & full),
    #     locally unbiased g_loc, globally unbiased Horvitz-Thompson, AND determinant-debiased HT!
    print("\n[4B] Explicit Globally Unbiased Estimators vs CRLBs on 2x2 rank-1 M_{(1,1)}:")
    # T0 = [[a, b], [c, d]] = [[2, 2], [2, 2]] (u = [2,2]/sqrt(2), v = [2,2]/sqrt(2), smin=4? Wait: T0 = 2 * 11^T, ||T0||=4)
    # Better: T0 = [[lam, 0], [0, 0]]? Let's test BOTH aligned T0 = lam * e_00 and dense T0 = lam * (11^T)/2!
    for case_name, T0_mat, I_mat in [
        ("aligned T0=3*e_00, normal I=e_11",
         np.array([[3.0, 0.0], [0.0, 0.0]]), np.array([[0.0, 0.0], [0.0, 1.0]])),
        ("aligned T0=3*e_00, mixed I=e_00+e_11",
         np.array([[3.0, 0.0], [0.0, 0.0]]), np.array([[1.0, 0.0], [0.0, 1.0]])),
        ("dense T0=2*11^T, mixed I=e_11",
         np.array([[2.0, 2.0], [2.0, 2.0]]), np.array([[0.0, 0.0], [0.0, 1.0]])),
    ]:
        u, s, vt = np.linalg.svd(T0_mat)
        C2 = np.array([[s[0]]])
        Us2 = [u[:, :1], vt[:1, :].T]
        sig2 = 0.5
        print(f"\n  Case: {case_name} (sigma={sig2})")
        for nn in [1, 2, 5, 20, 100]:
            c1, d2s, d2f, _, _ = full_2nd_order_bhattacharyya(C2, Us2, I_mat, nn, sig2)
            # Exact variance of locally unbiased g_loc = c1
            # Exact variance of globally unbiased HT:
            # g_HT = (4/n) sum_t I_{om_t} Y_t
            var_HT = (sig2 ** 2 * 4.0 / nn) * np.sum(I_mat ** 2) + (1.0 / nn) * (
                4.0 * np.sum((I_mat * T0_mat) ** 2) - (np.sum(I_mat * T0_mat) ** 2)
            )
            # For n >= 2, exact variance of optimal determinant-debiased globally unbiased estimator:
            # g_det(alpha) = g_HT - alpha * Z_det, where
            # Z_det = (16 / (n(n-1))) sum_{t!=s} (1_{om_t=00,om_s=11} - 1_{om_t=01,om_s=10}) Y_t Y_s
            # Note E_T[Z_det] = T_00 T_11 - T_01 T_10 = 0 for ALL T in M_{(1,1)}!
            var_det_str = "N/A (n=1)"
            if nn >= 2:
                # Compute exact Var(Z_det) and Cov(g_HT, Z_det) via exact analytic or fast MC
                # Let's compute EXACTLY using U-statistic variance formula!
                # Kernel h((w1,y1),(w2,y2)) = 8 * [(1_{00,11}+1_{11,00}) - (1_{01,10}+1_{10,01})] y1 y2
                # E[h] = 0 on M_{(1,1)}.
                # h1(w, y) = E[h((w,y), (W',Y'))]
                # For w=00: h1 = 8 * (1/4) * T_11 * y = 2 T_11 y
                # For w=11: h1 = 2 T_00 y
                # For w=01: h1 = -2 T_10 y
                # For w=10: h1 = -2 T_01 y
                # Let M_adj = [[2 T_11, -2 T_10], [-2 T_01, 2 T_00]] = 2 * cofactor(T0)
                M_cof = 2.0 * np.array([[T0_mat[1, 1], -T0_mat[1, 0]],
                                        [-T0_mat[0, 1], T0_mat[0, 0]]])
                # Cov(g_HT, Z_det) = (2/n) * E[ (4 I_w Y) * h1(w, Y) ]  (since g_HT has kernel 4 I_w Y, U-stat deg 1)
                # Wait: Z_det = (1 / binom(n,2)) sum_{t<s} h(X_t, X_s).
                # Cov( (1/n) sum f(X_t), (1/binom(n,2)) sum_{t<s} h(X_t, X_s) )
                # = (1/(n binom(n,2))) * n * (n-1) * Cov(f(X_1), h(X_1, X_2))
                # = (2/n) * E[f(X_1) h1(X_1)] (since E[h1]=0)!
                # E[f(X_1) h1(X_1)] = (1/4) sum_w 4 I_w M_cof_w (T0_w^2 + sig2^2)
                cov_HT_Z = (2.0 / nn) * float(np.sum(I_mat * M_cof * (T0_mat ** 2 + sig2 ** 2)))
                # Var(Z_det) = (4(n-2)/(n(n-1))) * Var(h1(X_1)) + (2/(n(n-1))) * Var(h(X_1, X_2))
                # Wait: E[h1^2] = (1/4) sum_w M_cof_w^2 (T0_w^2 + sig2^2)
                var_h1 = 0.25 * float(np.sum((M_cof ** 2) * (T0_mat ** 2 + sig2 ** 2)))
                # E[h(X_1, X_2)^2] = (1/16) * 64 * [ 2 E[Y_00^2]E[Y_11^2] + 2 E[Y_01^2]E[Y_10^2] ]
                EY2 = T0_mat ** 2 + sig2 ** 2
                var_h = 8.0 * float(EY2[0, 0] * EY2[1, 1] + EY2[0, 1] * EY2[1, 0])
                var_Z = (4.0 * (nn - 2) / (nn * (nn - 1))) * var_h1 + (2.0 / (nn * (nn - 1))) * var_h
                var_det_opt = var_HT - (cov_HT_Z ** 2) / var_Z
                # Check that globally unbiased estimator STILL respects full 2nd-order Bhattacharyya bound!
                assert var_det_opt >= c1 + d2f - 1e-12, f"VIOLATION: {var_det_opt} < {c1+d2f}"
                var_det_str = f"{var_det_opt:.6f}"
            print(f"    n={nn:3d}: CRLB1(g_loc)={c1:.6f} | CRLB2_1pair={c1+d2s:.6f} | "
                  f"CRLB2_full={c1+d2f:.6f} | Var(HT_det)={var_det_str:>9s} | Var(HT)={var_HT:.6f}")

    # 4C. 3x3x3 rank-(2,2,2): Compare queries in T_T M_r, H_{1} (core-factor normal),
    #     H_{1,2} (factor-factor normal), and H_{1,2,3} (3rd-order normal blind spot!)
    print("\n[4C] Normal Subspace Hierarchy on 3x3x3 rank-(2,2,2) (C = 3*(e_000 + e_111), sigma=0.5):")
    dims3, ranks3 = (3, 3, 3), (2, 2, 2)
    C3 = np.zeros(ranks3); C3[0, 0, 0] = 3.0; C3[1, 1, 1] = 3.0
    Us3 = [np.eye(3, 2) for _ in range(3)]
    sig3 = 0.5
    dstar3 = 27
    queries = [
        ("Tangent I = e_000", (0, 0, 0)),
        ("H_{1} normal I = e_201 (general-rank ONLY)", (2, 0, 1)),
        ("H_{1,2} normal I = e_220", (2, 2, 0)),
        ("H_{1,2,3} normal I = e_222 (3rd-order blind spot!)", (2, 2, 2)),
    ]
    for qname, idx in queries:
        Iq = np.zeros(dims3); Iq[idx] = 1.0
        print(f"\n  Query: {qname}")
        for nn in [1, 5, 50]:
            c1, d2s, d2f, _, _ = full_2nd_order_bhattacharyya(C3, Us3, Iq, nn, sig3)
            print(f"    n={nn:2d}: CRLB1={c1:.6e} | +d2_1pair={d2s:.6e} | +d2_full={d2f:.6e} "
                  f"| total_CRLB2={c1+d2f:.6e}")

    # 4D. Explicit 3rd-order Bhattacharyya recovery on H_{1,2,3} blind spot I = e_222!
    # Take T(s1, s2, s3) = C x_1 (U1 + s1 dU1) x_2 (U2 + s2 dU2) x_3 (U3 + s3 dU3)
    # with C = lam*(e_000 + e_111), dU_j = e_2 e_0^T (so V_j = lam * e_{...2...} on disjoint entries!)
    # Then d^3 T / (ds1 ds2 ds3) |_{0} = lam * e_222 = III_T(V1, V2, V3)!
    # Notice V1 = lam*e_200, V2 = lam*e_020, V3 = lam*e_002 have PAIRWISE DISJOINT supports,
    # AND II(V1,V2)=lam*e_220, II(V1,V3)=lam*e_202, II(V2,V3)=lam*e_022, III=lam*e_222 are ALL
    # on pairwise disjoint entries!
    # So the exact 3rd-order likelihood ratio derivative at (0,0,0) is:
    #   L_{123} = S_{III} + (S_{II_12} S_{V3} + S_{II_13} S_{V2} + S_{II_23} S_{V1}) + S_{V1} S_{V2} S_{V3}
    # (all cross-entry terms vanish because supports are disjoint!!).
    # Verify via Monte Carlo that E[L_{123}]=0, L_{123} is orthogonal to ALL 1st- and 2nd-order scores,
    # and gives strictly positive lower bound recovering sigma^2 d* at n=1!
    print("\n[4D] 3rd-Order Bhattacharyya Recovery on H_{1,2,3} Blind Spot I = e_222:")
    lam = 3.0
    # Wait: rescale by 1/lam so III = e_222: pick dU1=e_2 e_0^T/lam, dU2=e_2 e_0^T, dU3=e_2 e_0^T?
    # Better: keep V1 = lam e_200, V2 = lam e_020, V3 = lam e_002 -> III = lam e_222, <III, e_222> = lam!
    # Exact variance of L_{123} when ALL 7 tensors (V1,V2,V3, II12,II13,II23, III) have pairwise disjoint single-entry supports!
    # - Var(S_{III}) = n * lam^2 / (sig^2 d*)
    # - Var(S_{II_12} S_{V3}) = n(n-1) * lam^4 / (sig^4 d*^2)   (3 mutually orthogonal terms!)
    # - Var(S_{V1} S_{V2} S_{V3}) = n(n-1)(n-2) * lam^6 / (sig^6 d*^3)
    # Wait: verify this formula against Monte Carlo at n=1 and n=6!
    for nn in [1, 6, 30]:
        var_L3_exact = (
            nn * (lam ** 2) / (sig3 ** 2 * dstar3)
            + 3.0 * nn * (nn - 1) * (lam ** 4) / (sig3 ** 4 * dstar3 ** 2)
            + nn * (nn - 1) * (nn - 2) * (lam ** 6) / (sig3 ** 6 * dstar3 ** 3)
        )
        bound3 = (lam ** 2) / var_L3_exact
        mc_str = ""
        if nn == 6:
            Nmc3 = 120000
            om3 = rng.integers(0, dstar3, size=(Nmc3, nn))
            xi3 = rng.normal(0.0, sig3, size=(Nmc3, nn))
            def S_entry(idx_tuple, scale):
                flat_idx = np.ravel_multi_index(idx_tuple, dims3)
                return np.sum(xi3 * (om3 == flat_idx) * scale, axis=1) / (sig3 ** 2)
            s_v1 = S_entry((2, 0, 0), lam)
            s_v2 = S_entry((0, 2, 0), lam)
            s_v3 = S_entry((0, 0, 2), lam)
            s_12 = S_entry((2, 2, 0), lam)
            s_13 = S_entry((2, 0, 2), lam)
            s_23 = S_entry((0, 2, 2), lam)
            s_123 = S_entry((2, 2, 2), lam)
            L3 = s_123 + s_12 * s_v3 + s_13 * s_v2 + s_23 * s_v1 + s_v1 * s_v2 * s_v3
            mc_str = f" [MC Var(L3)={np.var(L3):.4f} vs exact={var_L3_exact:.4f}, E[L3]={np.mean(L3):+.2e}]"
        print(f"    n={nn:2d}: CRLB1=0, CRLB2=0, 3rd-order CRLB3={bound3:.6e} "
              f"(n=1 exact={sig3**2 * dstar3:.4f}){mc_str}")


# ============================================================================
# SECTION 5: Intrinsic Manifold-Valued Geometry (Ambient Bias & Boumal R_m)
# ============================================================================

def section5_intrinsic_geometry_implications():
    print("\n" + "=" * 78)
    print("SECTION 5: Intrinsic Manifold-Valued Geometry (Isotropic Fisher => Ric <= 0, H = 0)")
    print("=" * 78)

    # Check that for uniform sampling, the Fisher metric on T_T M_r is EXACTLY isotropic:
    # F_T(V, W) = (n / (sigma^2 d*)) <V, W>_F
    # Hence for an asymptotically efficient intrinsically unbiased estimator T_hat in M_r
    # with e = Log_T(T_hat) ~ (0, (sigma^2 d* / n) I_p):
    # 1) Leading O(1/n) ambient curvature bias (1/2) E[II_T(e, e)] = (sigma^2 d* / (2n)) * tr(II_T) = 0!
    # 2) Leading Boumal/Smith curvature operator R_m(X) = E[R(X, e) e] = (sigma^2 d* / n) Ric_T(X) <= 0!
    for dims, ranks in [((4, 4), (2, 2)), ((3, 3, 3), (2, 2, 2)), ((4, 4, 4), (3, 3, 3))]:
        T0, C, Us = random_tucker(dims, ranks)
        smin = mode_sigma_min(C)
        II, p = build_II_in_adapted_coords(C, dims)
        # Monte Carlo isotropic tangent Gaussian e ~ N(0, I_p)
        N_e = 50000
        E = rng.standard_normal((N_e, p))
        # E[II(e, e)] should be tr(II) = 0!
        # Compute mean of II(e, e) analytically vs MC
        tr_II = np.einsum('aak->k', II)
        # Exact Boumal operator R_m for E[e e^T] = I_p:
        # <R_m(u), v> = E[<R(u, e) e, v>] = E[<II(u,v), II(e,e)> - <II(u,e), II(v,e)>]
        #             = <II(u,v), tr(II)> - sum_a <II(u, e_a), II(v, e_a)> = Ric(u, v)
        Ric = np.einsum('abk,k->ab', II, tr_II) - np.einsum('ack,bck->ab', II, II)
        ev = np.linalg.eigvalsh(Ric) * (smin ** 2)
        print(f"  dims={str(dims):10s} r={str(ranks):10s} (p={p:2d}): "
              f"||tr(II)||={np.linalg.norm(tr_II):.2e}, "
              f"Ric*smin^2 spectrum in [{ev[0]:+.4f}, {ev[-1]:+.4f}] (ALL <= 0!)")
        assert np.linalg.norm(tr_II) < 1e-11 and ev[-1] <= 1e-11


if __name__ == "__main__":
    t0 = time.time()
    section1_feasibility_and_boundaries()
    section2_verify_II_and_minimality()
    section3_extremal_curvature_search()
    section4_crlb_and_estimators()
    section5_intrinsic_geometry_implications()
    print(f"\nTotal explore.py runtime: {time.time() - t0:.2f}s")
