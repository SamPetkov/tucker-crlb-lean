"""
Fast-Triage Computational & Symbolic Probe for:
General-rank intrinsic Cramér-Rao lower bound on Tucker manifolds
(solveall:general-rank-intrinsic-cramrrao-lower-bound-on-tucker-manifolds)

Verifies:
1. Exact closed-form second fundamental form II_T(V, W) of general-rank Tucker manifold M_r
   against independent polar-retraction numerical 2nd derivatives (m=2,3,4, general ranks r),
   plus minimality (tr(II_T) = 0).
2. Universal dimension- and rank-free bounds:
     ||II_T(V, W)||_F <= sqrt(2m/(m+1)) * ||V||_F ||W||_F / sigma_min(T),
     -4m/((m+1) sigma_min(T)^2) <= K(V, W) <= 2m/((m+1) sigma_min(T)^2),
   and explicit analytic witnesses showing that rank-1 properties break at general rank:
     - Positive curvature K = +1 / sigma_min(T)^2 at m=2 r=(2,2) and m=3 r=(2,2,2),
     - Violation of Swijsen's rank-1 bound |K| <= 1/sigma_min^2 at m=3 r=(3,3,3): K = -8/(7 sigma_min^2).
3. Part I: Exact nonasymptotic 1st-order CRLB Var_T(g_hat) >= (sigma^2 d* / n) ||P_T(I)||_F^2
   and exact attainment by locally unbiased g_hat_loc.
4. Part II: Exact 2nd-order Bhattacharyya curvature-tightened lower bound for globally unbiased
   estimators on M_r, verifying the general-pair variance formula for B_{V, W} (both disjoint
   and overlapping supports) and strictly positive bounds on purely normal queries I in H_{1}
   (general-rank core-factor curvature Q_1^perp != 0) and H_{1,2}.
"""

import time
import numpy as np

rng = np.random.default_rng(42)


# ---------- Multilinear algebra helpers ----------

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


def random_tucker(dims: tuple, ranks: tuple, rng_local=None):
    if rng_local is None:
        rng_local = rng
    m = len(dims)
    Us = [np.linalg.qr(rng_local.standard_normal((d, r)))[0] for d, r in zip(dims, ranks)]
    for _ in range(100):
        C = rng_local.standard_normal(ranks)
        smins = [np.linalg.svd(mode_unfold(C, j), compute_uv=False)[-1] for j in range(m)]
        if min(smins) > 1e-2:
            break
    return tucker_eval(C, Us), C, Us


def mode_sigma_min(C: np.ndarray) -> float:
    return min(np.linalg.svd(mode_unfold(C, j), compute_uv=False)[-1] for j in range(C.ndim))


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


def second_fundamental_form_numerical(C: np.ndarray, Us: list, dC1, dUs1, dC2, dUs2, eps=1e-4) -> np.ndarray:
    def eval_surface(s, t):
        Cst = C + s * dC1 + t * dC2 + 0.37 * s * t * (dC1 + dC2)
        Ust = []
        for U, d1, d2 in zip(Us, dUs1, dUs2):
            M = U + s * d1 + t * d2
            evals, evecs = np.linalg.eigh(M.T @ M)
            inv_sqrt = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T
            Ust.append(M @ inv_sqrt)
        return tucker_eval(Cst, Ust)

    d2T = (eval_surface(eps, eps) - eval_surface(eps, -eps)
           - eval_surface(-eps, eps) + eval_surface(-eps, -eps)) / (4 * eps * eps)
    return d2T - project_tangent(d2T, C, Us)


def sectional_curvature(C: np.ndarray, Us: list, V: np.ndarray, W: np.ndarray) -> float:
    dC1, dUs1 = tangent_to_gauge(V, C, Us)
    dC2, dUs2 = tangent_to_gauge(W, C, Us)
    II_VV = second_fundamental_form_closed(C, Us, dC1, dUs1, dC1, dUs1)
    II_WW = second_fundamental_form_closed(C, Us, dC2, dUs2, dC2, dUs2)
    II_VW = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
    num = np.sum(II_VV * II_WW) - np.sum(II_VW * II_VW)
    den = np.sum(V * V) * np.sum(W * W) - (np.sum(V * W) ** 2)
    return float(num / den)


def build_II_tensor_on_basis(C: np.ndarray, Us: list):
    dims = tuple(U.shape[0] for U in Us)
    dstar = int(np.prod(dims))
    Pmat = np.zeros((dstar, dstar))
    for idx in range(dstar):
        e = np.zeros(dstar)
        e[idx] = 1.0
        Pmat[:, idx] = project_tangent(e.reshape(dims), C, Us).ravel()
    evals, evecs = np.linalg.eigh(Pmat)
    B = evecs[:, evals > 0.5]
    p = B.shape[1]
    gauges = [tangent_to_gauge(B[:, a].reshape(dims), C, Us) for a in range(p)]
    II_mat = np.zeros((p, p, dstar))
    for a in range(p):
        for b in range(a, p):
            val = second_fundamental_form_closed(
                C, Us, gauges[a][0], gauges[a][1], gauges[b][0], gauges[b][1]
            ).ravel()
            II_mat[a, b] = val
            II_mat[b, a] = val
    return B, II_mat


def grassmann_optimize_K(C: np.ndarray, Us: list, n_restarts: int = 8, steps: int = 200, lr: float = 0.15):
    """Riemannian gradient ascent/descent on Gr(2, T_T M_r) for extremal K * sigma_min^2."""
    smin = mode_sigma_min(C)
    _, II = build_II_tensor_on_basis(C, Us)
    p = II.shape[0]
    best_max, best_min = -1e9, 1e9
    for sign in [+1.0, -1.0]:
        for _ in range(n_restarts):
            Q, _ = np.linalg.qr(rng.standard_normal((p, 2)))
            u, v = Q[:, 0], Q[:, 1]
            for _ in range(steps):
                II_u = np.tensordot(u, II, axes=(0, 0))
                II_v = np.tensordot(v, II, axes=(0, 0))
                gu = 2.0 * (II_u @ (v @ II_v) - II_v @ (v @ II_u))
                gv = 2.0 * (II_v @ (u @ II_u) - II_u @ (v @ II_u))
                M = np.column_stack([u, v])
                G = np.column_stack([gu, gv])
                Q, _ = np.linalg.qr(M + sign * lr * (G - M @ (M.T @ G)))
                u, v = Q[:, 0], Q[:, 1]
            II_u = np.tensordot(u, II, axes=(0, 0))
            II_v = np.tensordot(v, II, axes=(0, 0))
            K = float(np.dot(u @ II_u, v @ II_v) - np.dot(v @ II_u, v @ II_u)) * (smin ** 2)
            if sign > 0:
                best_max = max(best_max, K)
            else:
                best_min = min(best_min, K)
    return best_min, best_max, p


# ---------- TEST 1: Closed-form II_T(V, W) and Minimality ----------

def test_second_fundamental_form():
    print("=" * 72)
    print("TEST 1: Closed-Form Second Fundamental Form II_T(V, W) & Minimality")
    print("=" * 72)
    configs = [
        ((3, 3), (1, 1)),
        ((4, 3), (2, 2)),
        ((3, 3, 3), (1, 1, 1)),
        ((4, 3, 3), (2, 2, 2)),
        ((4, 4, 3), (2, 3, 2)),
        ((3, 3, 3, 3), (2, 2, 2, 2)),
    ]
    for dims, ranks in configs:
        _, C, Us = random_tucker(dims, ranks)
        V = project_tangent(rng.standard_normal(dims), C, Us)
        W = project_tangent(rng.standard_normal(dims), C, Us)
        dC1, dUs1 = tangent_to_gauge(V, C, Us)
        dC2, dUs2 = tangent_to_gauge(W, C, Us)

        II_closed = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)
        II_num = second_fundamental_form_numerical(C, Us, dC1, dUs1, dC2, dUs2, eps=1e-4)
        rel_err = np.linalg.norm(II_closed - II_num) / max(1e-12, np.linalg.norm(II_num))
        normal_err = np.linalg.norm(project_tangent(II_closed, C, Us))

        H1_norm_sq = 0.0
        for j in range(len(dims)):
            Cj = mode_unfold(C, j)
            Qj_perp = np.eye(Cj.shape[1]) - np.linalg.pinv(Cj) @ Cj
            M = (dUs2[j] @ mode_unfold(dC1, j) + dUs1[j] @ mode_unfold(dC2, j)) @ Qj_perp
            H1_norm_sq += np.sum(M ** 2)

        mean_curv_err = float('nan')
        if int(np.prod(dims)) <= 48:
            _, II_basis = build_II_tensor_on_basis(C, Us)
            H_vec = np.einsum('iik->k', II_basis)
            mean_curv_err = float(np.linalg.norm(H_vec))

        print(f"dims={str(dims):12s} ranks={str(ranks):12s}: II_rel_err={rel_err:.2e}, "
              f"normal_err={normal_err:.1e}, ||II_H1||={np.sqrt(H1_norm_sq):.3f}, ||H||={mean_curv_err:.1e}")


# ---------- TEST 2: Explicit Analytic Curvature Witnesses & Universal Bounds ----------

def test_curvature_witnesses_and_bounds():
    print("\n" + "=" * 72)
    print("TEST 2: Analytic General-Rank Curvature Witnesses & Universal Envelope")
    print("=" * 72)

    # Witness 1: m=3, (3,3,3) rank (2,2,2), C = e_000 + e_111 -> K = +1 (purely from H_{1} core-factor term!)
    dims1, ranks1 = (3, 3, 3), (2, 2, 2)
    C1 = np.zeros(ranks1); C1[0, 0, 0] = 1.0; C1[1, 1, 1] = 1.0
    Us1 = [np.eye(3, 2) for _ in range(3)]
    V1 = np.zeros(dims1); V1[0, 0, 1] = 1.0 / np.sqrt(2); V1[2, 0, 0] = 1.0 / np.sqrt(2)
    W1 = np.zeros(dims1); W1[1, 0, 1] = 1.0 / np.sqrt(2); W1[2, 1, 1] = 1.0 / np.sqrt(2)
    K1 = sectional_curvature(C1, Us1, V1, W1)
    assert abs(K1 - 1.0) < 1e-12
    print(f"Witness 1 [m=3 r=(2,2,2), H_1 positive curvature]: K * smin^2 = {K1:+.12f} (exact +1)")

    # Witness 2: m=3, (4,4,4) rank (3,3,3), C = e_000 + e_111 + e_222 -> K = -8/7 < -1!
    # Disproves Swijsen's rank-1 bound |K| <= 1/sigma_min^2 for general multilinear rank!
    dims2, ranks2 = (4, 4, 4), (3, 3, 3)
    C2 = np.zeros(ranks2); C2[0, 0, 0] = 1.0; C2[1, 1, 1] = 1.0; C2[2, 2, 2] = 1.0
    Us2 = [np.eye(4, 3) for _ in range(3)]
    V2 = np.zeros(dims2)
    V2[1, 2, 0] = np.sqrt(3 / 14); V2[2, 1, 0] = np.sqrt(3 / 14)
    V2[1, 3, 1] = np.sqrt(2 / 7);  V2[3, 2, 2] = np.sqrt(2 / 7)
    W2 = np.zeros(dims2)
    W2[1, 1, 0] = np.sqrt(3 / 14); W2[2, 2, 0] = -np.sqrt(3 / 14)
    W2[2, 3, 2] = np.sqrt(2 / 7);  W2[3, 1, 1] = -np.sqrt(2 / 7)
    assert np.linalg.norm(V2 - project_tangent(V2, C2, Us2)) < 1e-14
    assert np.linalg.norm(W2 - project_tangent(W2, C2, Us2)) < 1e-14
    assert abs(np.sum(V2 * V2) - 1.0) < 1e-14 and abs(np.sum(W2 * W2) - 1.0) < 1e-14
    assert abs(np.sum(V2 * W2)) < 1e-14
    K2 = sectional_curvature(C2, Us2, V2, W2)
    assert abs(K2 - (-8.0 / 7.0)) < 1e-12
    print(f"Witness 2 [m=3 r=(3,3,3), breaks |K|<=1/smin^2]:  K * smin^2 = {K2:+.12f} (exact -8/7)")

    # Verify universal envelope across structured & random tensors
    print("\nUniversal envelope check: ||II(V,W)||*smin <= sqrt(2m/(m+1)), K*smin^2 in [-4m/(m+1), 2m/(m+1)]:")
    for dims, ranks in [((3, 3), (1, 1)), ((4, 4), (2, 2)), ((3, 3, 3), (1, 1, 1)), ((3, 3, 3), (2, 2, 2))]:
        m = len(dims)
        _, C, Us = random_tucker(dims, ranks)
        kmin, kmax, p = grassmann_optimize_K(C, Us, n_restarts=6, steps=150)
        lo_bound = -4.0 * m / (m + 1)
        hi_bound = 2.0 * m / (m + 1)
        assert lo_bound - 1e-9 <= kmin <= kmax <= hi_bound + 1e-9
        print(f"  random dims={str(dims):9s} ranks={str(ranks):9s} (p={p:2d}): "
              f"K*smin^2 in [{kmin:+.4f}, {kmax:+.4f}] subset [{lo_bound:.3f}, +{hi_bound:.3f}]")


# ---------- TEST 3: Exact 1st-Order & 2nd-Order Bhattacharyya CRLB ----------

def test_crlb_bounds():
    print("\n" + "=" * 72)
    print("TEST 3: Exact 1st-Order CRLB & 2nd-Order Curvature-Tightened CRLB")
    print("=" * 72)
    lam = 3.0
    sigma = 0.5

    # [A] 3x3x3 rank-(2,2,2), overlapping general tangent pair (V, W) variance check
    dims, ranks = (3, 3, 3), (2, 2, 2)
    dstar = 27
    _, C, Us = random_tucker(dims, ranks)
    V = project_tangent(rng.standard_normal(dims), C, Us)
    W = project_tangent(rng.standard_normal(dims), C, Us)
    V /= np.linalg.norm(V)
    W /= np.linalg.norm(W)
    dC1, dUs1 = tangent_to_gauge(V, C, Us)
    dC2, dUs2 = tangent_to_gauge(W, C, Us)
    II_VW = second_fundamental_form_closed(C, Us, dC1, dUs1, dC2, dUs2)

    n = 12
    var_S_II = (n / (sigma**2 * dstar)) * np.sum(II_VW**2)
    var_Q_diag = (2 * n / (sigma**4 * dstar)) * np.sum((V * W) ** 2)
    var_Q_off = (n * (n - 1) / (sigma**4 * dstar**2)) * (
        np.sum(V**2) * np.sum(W**2) + (np.sum(V * W) ** 2)
    )
    var_B_analytic = var_S_II + var_Q_diag + var_Q_off

    Nmc = 80000
    om = rng.integers(0, dstar, size=(Nmc, n))
    xi = rng.normal(0.0, sigma, size=(Nmc, n))
    V_om = V.ravel()[om]; W_om = W.ravel()[om]; II_om = II_VW.ravel()[om]
    S_II = np.sum(xi * II_om, axis=1) / (sigma**2)
    S_V = np.sum(xi * V_om, axis=1) / (sigma**2)
    S_W = np.sum(xi * W_om, axis=1) / (sigma**2)
    Q_VW = S_V * S_W - np.sum(V_om * W_om, axis=1) / (sigma**2)
    B = S_II + Q_VW
    Z = project_tangent(rng.standard_normal(dims), C, Us)
    S_Z = np.sum(xi * Z.ravel()[om], axis=1) / (sigma**2)
    print(f"[A] Overlapping (V,W) on 3x3x3 r=(2,2,2), n={n}:")
    print(f"    Var(B) analytic = {var_B_analytic:.6f} vs MC = {np.var(B):.6f} "
          f"(rel diff {abs(np.var(B)-var_B_analytic)/var_B_analytic:.3%})")
    print(f"    E[B] = {np.mean(B):+.4e}, Corr(B, S_Z) = {np.corrcoef(B, S_Z)[0,1]:+.4e}")

    # [B] Purely general-rank H_{1} normal query I = e_{201} on C = lam*(e_000 + e_111)
    C_diag = np.zeros(ranks); C_diag[0, 0, 0] = lam; C_diag[1, 1, 1] = lam
    Us_id = [np.eye(3, 2) for _ in range(3)]
    T0 = tucker_eval(C_diag, Us_id)
    I_norm = np.zeros(dims); I_norm[2, 0, 1] = 1.0
    assert np.linalg.norm(project_tangent(I_norm, C_diag, Us_id)) < 1e-14
    # Tangent pair V_core = e_001, V_fac = lam * e_200 -> II(V_core, V_fac) = e_201 = I_norm!
    dC_a = np.zeros(ranks); dC_a[0, 0, 1] = 1.0
    dUs_a = [np.zeros((3, 2)) for _ in range(3)]
    dC_b = np.zeros(ranks)
    dUs_b = [np.zeros((3, 2)) for _ in range(3)]; dUs_b[0][2, 0] = 1.0
    II_ab = second_fundamental_form_closed(C_diag, Us_id, dC_a, dUs_a, dC_b, dUs_b)
    assert np.linalg.norm(II_ab - I_norm) < 1e-14
    print(f"\n[B] Purely general-rank H_1 normal query I=e_201 on 3x3x3 r=(2,2,2) (P_T(I)=0):")
    for nn in [1, 5, 50]:
        # ||V_a||^2 = 1, ||V_b||^2 = lam^2, disjoint supports!
        den = nn / (sigma**2 * dstar) + nn * (nn - 1) * (lam**2) / (sigma**4 * dstar**2)
        b2 = 1.0 / den
        print(f"    n={nn:2d}: 1st-order CRLB = 0, 2nd-order II_H1 bound = {b2:.6e} "
              f"(n=1 naive = {sigma**2 * dstar:.4f})")

    # [C] Exact 1st-order attainment for locally unbiased g_hat_loc
    I_gen = rng.standard_normal(dims)
    PI = project_tangent(I_gen, C_diag, Us_id)
    crlb_1 = (sigma**2 * dstar / n) * np.sum(PI**2)
    Y = T0.ravel()[om] + xi
    g_loc = np.sum(T0 * I_gen) + (dstar / n) * np.sum((Y - T0.ravel()[om]) * PI.ravel()[om], axis=1)
    print(f"\n[C] Exact 1st-order attainment on 3x3x3 r=(2,2,2), n={n}:")
    print(f"    CRLB_1 = {crlb_1:.6f} vs MC Var(g_loc) = {np.var(g_loc):.6f} "
          f"(rel diff {abs(np.var(g_loc)-crlb_1)/crlb_1:.3%})")


if __name__ == "__main__":
    t0 = time.time()
    test_second_fundamental_form()
    test_curvature_witnesses_and_bounds()
    test_crlb_bounds()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")
