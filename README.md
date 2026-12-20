# Lean 4 formalization and scripts for general-rank Cramér–Rao bounds and curvature on Tucker manifolds

[Hexagon 2612.01057v1](https://hexagonmath.org/2612.01057v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

Companion repository for the preprint *General-Rank Intrinsic Cramér–Rao Lower Bounds and
Curvature Geometry on Tucker Manifolds* (Samuil Petkov).

<!-- mathematical-illustration -->
## How can always guessing zero pass a test for bias?

Suppose you want to estimate one entry of a three-dimensional array from noisy samples. The array uses two independent directions along each axis, a constraint called Tucker rank $(2,2,2)$. Here two entries change by $t$ while the target changes by $t^2$. At $t=0$ guessing zero gets the value and the slope right in **every** allowed direction.

What if the estimate must be correct on average at every array of the same rank? The paper uses curvature to strengthen the variance bound for such estimates at any feasible Tucker rank. With 27 independent uniform samples and unit-variance Gaussian noise, the first-order bound here is zero, yet every globally unbiased estimate has variance at least $27/106$.

![Two slices of a rank-(2,2,2) tensor change as the highlighted entry traces a parabola above its horizontal tangent.](docs/intuition/motion.gif)

The curve through the tensor in Proposition 4.5 shows entry values rounded to two decimals along one path, with the variance bounds evaluated at $t=0$. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (13,247 lines). SHA-256 `0f2ea7a1db877bbd492d047f7fbf6013564bf51b78725f055beafc7092801eca`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the main theorem. |
| `scripts/scout.py`, `scripts/explore.py`, `scripts/probe_curvature_sharpness.py`, `scripts/test_complex_segre_witness.py`, `scripts/verify_edge_cases.py`, `scripts/verify_ce.py`, `scripts/test_general_rank_ustat.py` | Python exploration and verification scripts listed in Section 6.2 of the paper (not formally verified; not used in any proof). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorem

`SolveAll.TuckerManifoldIntrinsicCRLB` is a seven-conjunct theorem. For `m ≥ 2`, a multilinear
rank `r` with `1 ≤ r j ≤ d j`, a base tensor `T₀` of exact multilinear rank `r`, a query tensor `I`,
`n ≥ 1` uniform-entry Gaussian observations and noise level `σ > 0`, it states, in the paper's numbering:

1. the first-order constrained Cramér–Rao bound `Var ≥ (σ² d*/n) ‖P_{T₀}(I)‖²` for `L²` estimators
   that are locally unbiased along real-analytic curves (Theorem 4.2(1));
2. its attainment by the oracle affine estimator (Theorem 4.2(2));
3. the curvature-tightened second-order Bhattacharyya bound for globally unbiased `L²` estimators,
   for one pair of tangent vectors `V, W` (Theorem 4.4);
4. the tangent space as the set of velocities of real-analytic curves, and the second fundamental
   form as the normal acceleration of such curves (Lemma 2.2(3), Theorem 2.3(1));
5. minimality and non-positive Ricci curvature (Theorem 2.3(2)–(3));
6. the bounds on the second fundamental form, the sectional curvature and the Riemann tensor in
   terms of `σ_min(T₀)` (Theorem 3.2);
7. the rank-one sectional-curvature bounds `-1/‖T₀‖² ≤ K ≤ 0` (Theorem 3.4).

In `Proof.lean`, `sectionalCurvature` is the unnormalized Gauss expression
`⟨II(V,V), II(W,W)⟩ - ‖II(V,W)‖²`, and conjuncts 6–7 bound it for unit `V, W`; for orthonormal
`V, W` it equals the sectional curvature. The curve predicate `IsSmoothCurveIn` uses
`ContDiff ℝ ⊤`, which in this Mathlib version means real-analytic (`C^ω`), not `C^∞`.

Three further theorems in the namespace `SolveAll.TuckerManifoldIntrinsicCRLB`
(`positive_sectionalCurvature_witness`, `swijsen_bound_failure_witness`,
`strict_curvature_tightening_witness`) correspond to Proposition 3.5(1), Proposition 3.5(2) and
Proposition 4.5 of the paper. They are existence statements: the explicit tensors and the explicit
constant `c(n, σ)` given in the paper appear in their proofs, not in their statements.

The file builds its own elementary foundations (Daniell–Lebesgue integration over half-open boxes,
the real exponential as a Maclaurin series, the Gaussian density) instead of importing Mathlib's
measure-theory and probability libraries; Section 6 of the paper explains how these objects
correspond to the standard ones. Propositions 2.1, 3.3 and 4.6, Proposition 3.5(3), the Ricci block
formula in Theorem 2.3(3), and Section 5 of the paper (Theorems 5.1 and 5.3, Lemmas 5.4–5.6 and 5.8,
Proposition 5.7 and Corollary 5.9) are not formalized.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output: `[propext, Classical.choice, Quot.sound]`. The file contains no `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by` or `extern`.

This repository is not registered on the Palomar registry: `Proof.lean` exceeds Palomar's
10,000-line limit per Lean file, and its statement depends on the custom foundations above.

## AI use

The formalization, scripts and paper were produced by Google Gemini 4 Neon (via Google Antigravity
agents) under the author's direction; Anthropic Claude was used for read-only audits and for applying
the resulting corrections. See the AI-use statement in the paper.
