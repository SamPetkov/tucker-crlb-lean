"""
General-Rank (3x3x3, r=(2,2,2)) Globally Unbiased Degree-3 Minor U-Statistic vs CRLB2_full!

On M_{(2,2,2)} subset R^{3x3x3}, at T0 = lam*(e_000 + e_111), for the purely general-rank
H_{1} normal query I = e_{201}:
  det [[T_000, T_011, T_001],
       [T_100, T_111, T_101],
       [T_200, T_211, T_201]] = 0 identically for ALL T in M_{(2,2,2)}!

The degree-3 U-statistic U_det estimating this 3x3 determinant satisfies E_T[U_det] = 0
for ALL T in M_{(2,2,2)}. Hence g(alpha) = g_HT0 - alpha * U_det is GLOBALLY UNBIASED
on M_{(2,2,2)} and achieves O(1/n^2) variance as n -> infinity (matching the 2nd-order
Bhattacharyya scaling!).

We compute the EXACT Hoeffding U-statistic variance of g(alpha_opt) analytically (and
verify via Monte Carlo!) and compare against CRLB1, CRLB2_1pair, and CRLB2_full!
"""

import itertools
import math
import numpy as np
from explore import full_2nd_order_bhattacharyya, tucker_eval

rng = np.random.default_rng(202611305)


def exact_deg3_det_ustat_variance(T0, I_q, cols, n, sig):
    """
    3x3 determinant of mode-0 unfolding T_{(0)} on columns `cols = [c0, c1, c2]`
    (each c is (j, k) in {0,1,2}^2).
    Let idx(r, c_pos) be the flat index of (r, cols[c_pos][0], cols[c_pos][1]).
    det = sum_{pi in S_3} sgn(pi) T_{idx(0, pi(0))} T_{idx(1, pi(1))} T_{idx(2, pi(2))}.

    Symmetric degree-3 kernel on X_1=(w1,y1), X_2=(w2,y2), X_3=(w3,y3):
      h(X1, X2, X3) = (d*^3 / 6) * sum_{pi in S_3} sgn(pi) * sum_{tau in S_3}
                      1_{w_{tau(0)}=a_pi, w_{tau(1)}=b_pi, w_{tau(2)}=c_pi} * y1 y2 y3.
    Notice all 9 entries of the 3x3 submatrix are DISTINCT flat indices!
    Hence for any ordered triple of distinct indices (u, v, w), at most ONE (pi, tau) hits it!

    Exact Hoeffding variance of degree-3 U-statistic U = (1/C(n,3)) sum_{i<j<k} h(X_i, X_j, X_k):
      Var(U) = [1 / C(n,3)] * [ 3 * C(n-3, 2) * v1? Wait: exact Hoeffding formula! ]
      General exact formula for U-stat of degree k=3 with E[h] = 0:
        Var(U) = sum_{c=1}^3 [ C(3, c) * C(n-3, 3-c) / C(n, 3) ] * zeta_c
      where zeta_c = Var( E[h(X_1, ..., X_3) | X_1, ..., X_c] )!
      Explicitly for k=3:
        c=1: 9 (n-3)(n-4) / (n(n-1)(n-2)) * zeta_1
        c=2: 18 (n-3) / (n(n-1)(n-2)) * zeta_2
        c=3: 6 / (n(n-1)(n-2)) * zeta_3
      Wait: check sum of coefficients when h = f(X1)+f(X2)+f(X3) (zeta_1=1, zeta_2=2, zeta_3=3):
        [9(n-3)(n-4) + 36(n-3) + 18] / (n(n-1)(n-2)) = 9[(n-3)(n-4)+4(n-3)+2]/(n(n-1)(n-2))
        = 9[n^2 - 3n + 2]/(n(n-1)(n-2)) = 9/n = Var((3/n) sum f(X_i))! EXACT!
    """
    dims = T0.shape
    dstar = int(np.prod(dims))
    Tf = T0.ravel()
    If = I_q.ravel()
    EY2 = Tf ** 2 + sig ** 2

    # 3x3 grid of flat indices
    grid = np.zeros((3, 3), dtype=int)
    for r in range(3):
        for c in range(3):
            j, k = cols[c]
            grid[r, c] = np.ravel_multi_index((r, j, k), dims)

    # List of 6 signed triples (sgn, a, b, c) with a,b,c distinct flat indices
    perms3 = [
        (+1.0, (0, 1, 2)), (+1.0, (1, 2, 0)), (+1.0, (2, 0, 1)),
        (-1.0, (0, 2, 1)), (-1.0, (2, 1, 0)), (-1.0, (1, 0, 2)),
    ]
    terms = [(sgn, grid[0, p[0]], grid[1, p[1]], grid[2, p[2]]) for sgn, p in perms3]

    # Verify det(T0) == 0
    det_T0 = sum(sgn * Tf[a] * Tf[b] * Tf[c] for sgn, a, b, c in terms)
    assert abs(det_T0) < 1e-12, f"det(T0) = {det_T0} != 0!"

    # 1) h_1(w, y) = E[h((w,y), X2, X3)]:
    #    For each term (sgn, a, b, c), averaging over X2, X3 gives (1/d*^2) * (d*^3/6) * 2! *
    #    [1_{w=a} T_b T_c + 1_{w=b} T_a T_c + 1_{w=c} T_a T_b] * y
    #    = (d*/3) * (cofactor at w) * y!
    #    Let v1[w] = (d*/3) * sum_{terms containing w} sgn * (product of other two T entries)
    v1 = np.zeros(dstar)
    for sgn, a, b, c in terms:
        v1[a] += (dstar / 3.0) * sgn * Tf[b] * Tf[c]
        v1[b] += (dstar / 3.0) * sgn * Tf[a] * Tf[c]
        v1[c] += (dstar / 3.0) * sgn * Tf[a] * Tf[b]
    zeta_1 = float(np.sum((v1 ** 2) * EY2)) / dstar

    # 2) h_2((w1,y1), (w2,y2)) = E[h(X1, X2, X3) | X1, X2]:
    #    = (d*^2 / 6) * M2[w1, w2] * y1 * y2, where M2[u, v] = sum_{terms with {u,v} subset {a,b,c}} sgn * T_{third}
    M2 = np.zeros((dstar, dstar))
    for sgn, a, b, c in terms:
        for (u, v, third) in [(a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)]:
            M2[u, v] += sgn * Tf[third]
    # Note h_2 has coefficient (d*^2 / 6) * M2[w1,w2] * y1 y2 (since 1 choice of w3 gets 1/d*!)
    # Check: E[h_2 | X1] = (1/d*) sum_{w2} (d*^2/6) M2[w1, w2] T_{w2} y1
    # For fixed w1=a: sum_{w2} M2[a, w2] T_{w2} = sgn*(T_c T_b + T_b T_c) = 2 sgn T_b T_c,
    # times d*/6 = (d*/3) sgn T_b T_c = v1[a]! EXACT MATCH!
    zeta_2 = ((dstar ** 4 / 36.0) / (dstar ** 2)) * float(np.sum((M2 ** 2) * np.outer(EY2, EY2)))

    # 3) h_3(X1, X2, X3) = (d*^3 / 6) * sum_{pi} sgn(pi) * sum_{tau in S_3} 1_{...} y1 y2 y3
    #    All 6 terms use distinct unordered triples {a,b,c} (since all 9 entries in 3x3 submatrix are distinct!),
    #    so for each term there are 6 permutations tau, and all 36 ordered triples are DISTINCT!
    zeta_3 = ((dstar ** 6 / 36.0) / (dstar ** 3)) * sum(
        6.0 * EY2[a] * EY2[b] * EY2[c] for _, a, b, c in terms
    )

    denom = n * (n - 1) * (n - 2)
    var_U = (9.0 * (n - 3) * (n - 4) / denom) * zeta_1 \
          + (18.0 * (n - 3) / denom) * zeta_2 \
          + (6.0 / denom) * zeta_3

    # Cov(g_HT0, U): g_HT0 = <T0,I> + (1/n) sum_t f(X_t) with f(w,y) = d* I_w (y - T0_w)
    # Cov(g_HT0, U) = (3 / n) * E[ f(X_1) * h_1(X_1) ]
    #               = (3 / n) * (1/d*) sum_w (d* I_w) * v1[w] * sig^2 = (3 * sig^2 / n) * <I, v1>!
    cov_gU = (3.0 * (sig ** 2) / n) * float(np.sum(If * v1))
    var_g0 = (sig ** 2 * dstar / n) * float(np.sum(If ** 2))
    var_opt = var_g0 - (cov_gU ** 2) / var_U
    return var_g0, var_opt, var_U, cov_gU, zeta_1, zeta_2, zeta_3


def main():
    dims, ranks = (3, 3, 3), (2, 2, 2)
    dstar = 27
    lam = 3.0
    sig = 0.5
    C = np.zeros(ranks); C[0, 0, 0] = lam; C[1, 1, 1] = lam
    Us = [np.eye(3, 2) for _ in range(3)]
    T0 = tucker_eval(C, Us)
    I_q = np.zeros(dims); I_q[2, 0, 1] = 1.0  # Purely general-rank H_{1} normal query!
    cols = [(0, 0), (1, 1), (0, 1)]

    # Verify analytic Var(U_det) and Cov(g_HT0, U_det) via Monte Carlo at n=6!
    n_mc = 6
    var_g0, var_opt, var_U, cov_gU, z1, z2, z3 = exact_deg3_det_ustat_variance(T0, I_q, cols, n_mc, sig)
    Nmc = 80000
    om = rng.integers(0, dstar, size=(Nmc, n_mc))
    xi = rng.normal(0.0, sig, size=(Nmc, n_mc))
    Y = T0.ravel()[om] + xi
    g0_mc = (dstar / n_mc) * np.sum(I_q.ravel()[om] * xi, axis=1)

    grid = np.array([[np.ravel_multi_index((r, j, k), dims) for (j, k) in cols] for r in range(3)])
    perms3 = [(+1.,(0,1,2)),(+1.,(1,2,0)),(+1.,(2,0,1)),(-1.,(0,2,1)),(-1.,(2,1,0)),(-1.,(1,0,2))]
    terms = [(sgn, grid[0, p[0]], grid[1, p[1]], grid[2, p[2]]) for sgn, p in perms3]
    # Fast vectorized sum over 20 triples (i<j<k) for n=6
    U_mc = np.zeros(Nmc)
    for i, j, k in itertools.combinations(range(n_mc), 3):
        w1, w2, w3 = om[:, i], om[:, j], om[:, k]
        prod_y = Y[:, i] * Y[:, j] * Y[:, k]
        acc = np.zeros(Nmc)
        for sgn, a, b, c in terms:
            hit = (
                ((w1 == a) & (w2 == b) & (w3 == c)) |
                ((w1 == a) & (w2 == c) & (w3 == b)) |
                ((w1 == b) & (w2 == a) & (w3 == c)) |
                ((w1 == b) & (w2 == c) & (w3 == a)) |
                ((w1 == c) & (w2 == a) & (w3 == b)) |
                ((w1 == c) & (w2 == b) & (w3 == a))
            )
            acc += sgn * hit
        U_mc += acc * prod_y
    U_mc *= (dstar ** 3 / 6.0) / math.comb(n_mc, 3)
    print(f"[MC verify n={n_mc}] Var(U_det) exact={var_U:.2f} vs MC={np.var(U_mc):.2f} | "
          f"Cov(g0,U_det) exact={cov_gU:.4f} vs MC={np.cov(g0_mc, U_mc)[0,1]:.4f}")

    print("\nGeneral-rank 3x3x3 r=(2,2,2), C=3(e_000+e_111), H_{1} normal query I=e_201, sigma=0.5:")
    print("Comparing CRLB1, CRLB2_1pair, CRLB2_full vs globally unbiased degree-3 det U-statistic!")
    for nn in [3, 5, 10, 30, 100, 500]:
        c1, d2s, d2f, _, _ = full_2nd_order_bhattacharyya(C, Us, I_q, nn, sig)
        vg0, vopt, _, _, _, _, _ = exact_deg3_det_ustat_variance(T0, I_q, cols, nn, sig)
        assert vopt >= c1 + d2f - 1e-12, f"COUNTEREXAMPLE! vopt={vopt} < CRLB2_full={c1+d2f}"
        ratio = vopt / max(1e-30, c1 + d2f)
        print(f"  n={nn:3d}: CRLB1={c1:.2e} | CRLB2_1pair={d2s:.6e} | CRLB2_full={d2f:.6e} | "
              f"Var(det-Ustat)={vopt:.6e} | Var(HT0)={vg0:.6e} | Ustat/CRLB2_full={ratio:.4f}")


if __name__ == "__main__":
    main()
