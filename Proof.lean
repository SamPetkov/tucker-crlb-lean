import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bound on Tucker Manifolds

Faithful, self-contained Lean 4 formalization of the general-rank intrinsic Cramér–Rao lower bound
on fixed multilinear-rank Tucker manifolds `M_r`, including:
1. Exact nonasymptotic 1st-order CRLB for locally unbiased estimators with zero curvature
   discount and exact attainment by an explicit locally unbiased estimator.
2. Exact closed-form, curve-independent geometric second fundamental form `II_{T₀}`,
   minimality (`tr II = 0`), non-positive Ricci curvature, and exact curvature-tightened
   2nd-order Bhattacharyya CRLB for globally unbiased estimators.
3. Universal dimension- and rank-free bounds on `‖II_{T₀}‖`, sectional curvature `K`, and
   the Riemann curvature 4-tensor `R` in terms of `σ_min(T₀)`, together with exact recovery
   of Swijsen's rank-1 bounds (`-1/‖T‖² ≤ K ≤ 0`) and explicit general-rank witnesses
   achieving `K = +1/σ_min²`, `K = -4/(3 σ_min²)`, and strictly positive normal-query CRLB.
-/

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology

namespace SolveAll.TuckerManifoldIntrinsicCRLB

/-! ## Section 0: Elementary Finite-Dimensional Euclidean Algebra & Rank Helpers -/

section EuclideanFinite

variable {ι : Type*} [Fintype ι]

lemma sum_mul_sq_le_sq_mul_sq_finset {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

lemma dotProduct_self_nonneg (x : ι → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dotProduct_self_eq_zero_iff (x : ι → ℝ) : dotProduct x x = 0 ↔ x = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)]
  constructor
  · intro h; ext i; exact mul_self_eq_zero.mp (h i (Finset.mem_univ _))
  · rintro rfl i _; simp

/-- Elementary Gram–Schmidt orthonormalization for linearly independent families in `ι → ℝ`. -/
lemma exists_orthonormal_span_eq :
    ∀ {k : ℕ} (v : Fin k → (ι → ℝ)), LinearIndependent ℝ v →
      ∃ e : Fin k → (ι → ℝ),
        (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) ∧
        Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v)
  | 0, v, _ => by
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      simp [Set.range_eq_empty]
  | k + 1, v, hv => by
      have hv_init : LinearIndependent ℝ (v ∘ Fin.castSucc) :=
        hv.comp Fin.castSucc (Fin.castSucc_injective k)
      obtain ⟨e', he'_orth, he'_span⟩ := exists_orthonormal_span_eq (v ∘ Fin.castSucc) hv_init
      let vLast := v (Fin.last k)
      let proj : ι → ℝ := ∑ j : Fin k, dotProduct vLast (e' j) • e' j
      let w : ι → ℝ := vLast - proj
      have hproj_mem : proj ∈ Submodule.span ℝ (Set.range e') :=
        Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hvLast_eq : vLast = proj := sub_eq_zero.mp hw0
        have hvLast_mem : vLast ∈ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) := by
          rw [← he'_span, hvLast_eq]; exact hproj_mem
        have hmem_image : v (Fin.last k) ∈
            Submodule.span ℝ (v '' (Set.univ \ {Fin.last k})) := by
          refine Submodule.span_mono ?_ hvLast_mem
          rintro x ⟨j, rfl⟩
          exact ⟨Fin.castSucc j, ⟨Set.mem_univ _, Fin.castSucc_ne_last j⟩, rfl⟩
        exact hv.notMem_span_image (by simp : Fin.last k ∉ Set.univ \ {Fin.last k}) hmem_image
      have hw_dot_pos : 0 < dotProduct w w :=
        lt_of_le_of_ne (dotProduct_self_nonneg w) (Ne.symm (mt (dotProduct_self_eq_zero_iff w).mp hw_ne))
      have hw_orth : ∀ j : Fin k, dotProduct w (e' j) = 0 := by
        intro j
        simp only [w, proj, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        have hsum : ∑ i : Fin k, dotProduct vLast (e' i) * dotProduct (e' i) (e' j) =
            dotProduct vLast (e' j) := by
          rw [Finset.sum_eq_single j]
          · simp [he'_orth j j]
          · intro i _ hij; simp [he'_orth i j, hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        linarith
      let s := Real.sqrt (dotProduct w w)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_dot_pos
      let eLast : ι → ℝ := s⁻¹ • w
      let e : Fin (k + 1) → (ι → ℝ) := Fin.snoc e' eLast
      have he_orth : ∀ i j : Fin (k + 1), dotProduct (e i) (e j) = if i = j then 1 else 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [e, Fin.snoc_last, ↓reduceIte, eLast, smul_dotProduct, dotProduct_smul,
              smul_eq_mul]
            have hsq : s * s = dotProduct w w := Real.mul_self_sqrt hw_dot_pos.le
            have : s⁻¹ * (s⁻¹ * dotProduct w w) = (s * s)⁻¹ * dotProduct w w := by ring
            rw [this, hsq, inv_mul_cancel₀ hw_dot_pos.ne']
          · simp only [e, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm,
              ↓reduceIte, eLast, smul_dotProduct, smul_eq_mul, hw_orth j', mul_zero]
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [e, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i', ↓reduceIte,
              eLast, dotProduct_smul, smul_eq_mul, dotProduct_comm (e' i') w, hw_orth i', mul_zero]
          · simp only [e, Fin.snoc_castSucc, Fin.castSucc_inj]
            exact he'_orth i' j'
      have he_span : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v) := by
        have hrange_e : Set.range e = insert eLast (Set.range e') := by
          ext x; constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [e])) (fun j => Or.inr ⟨j, by simp [e]⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last k, by simp [e]⟩
            · exact ⟨Fin.castSucc j, by simp [e]⟩
        have hrange_v : Set.range v = insert vLast (Set.range (v ∘ Fin.castSucc)) := by
          ext x; constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last k, rfl⟩
            · exact ⟨Fin.castSucc j, rfl⟩
        rw [hrange_e, hrange_v, Submodule.span_insert, Submodule.span_insert, he'_span]
        refine le_antisymm ?_ ?_
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have hvLast_in : vLast ∈ (ℝ ∙ vLast) ⊔ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) :=
            Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
          have hproj_in : proj ∈ (ℝ ∙ vLast) ⊔ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) :=
            Submodule.mem_sup_right (he'_span ▸ hproj_mem)
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvLast_in hproj_in)
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have hw_eq : w = s • eLast := by
            simp [eLast, smul_smul, mul_inv_cancel₀ hs_pos.ne']
          have hvLast_eq : vLast = s • eLast + proj := by
            rw [← hw_eq]; simp [w]
          rw [hvLast_eq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
            (Submodule.mem_sup_right (he'_span ▸ hproj_mem))
      exact ⟨e, he_orth, he_span⟩

/-- Every submodule `S ≤ (ι → ℝ)` admits an orthonormal basis indexed by `Fin (finrank ℝ S)`. -/
lemma exists_orthonormalBasis_submodule (S : Submodule ℝ (ι → ℝ)) :
    ∃ e : Fin (Module.finrank ℝ S) → (ι → ℝ),
      (∀ i, e i ∈ S) ∧
      (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range e) = S := by
  let b := Module.finBasis ℝ S
  let v : Fin (Module.finrank ℝ S) → (ι → ℝ) := fun i => (b i : ι → ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    have h := b.linearIndependent
    exact h.map' S.subtype S.ker_subtype
  obtain ⟨e, he_orth, he_span⟩ := exists_orthonormal_span_eq v hv_lin
  have hv_span : Submodule.span ℝ (Set.range v) = S := by
    have h1 : Submodule.span ℝ (Set.range (fun i => (b i : ι → ℝ))) =
        (Submodule.span ℝ (Set.range b)).map S.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [show v = fun i => (b i : ι → ℝ) from rfl, h1, b.span_eq, Submodule.map_top, S.range_subtype]
  rw [hv_span] at he_span
  refine ⟨e, fun i => he_span ▸ Submodule.subset_span ⟨i, rfl⟩, he_orth, he_span⟩

/-- Existence of unique orthogonal projection onto any submodule `S ≤ (ι → ℝ)`. -/
lemma exists_unique_orthProj (S : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∃! y : ι → ℝ, y ∈ S ∧ ∀ z ∈ S, dotProduct (x - y) z = 0 := by
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule S
  let y : ι → ℝ := ∑ i, dotProduct x (e i) • e i
  have hy_mem : y ∈ S := Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
  have hy_orth_e : ∀ j, dotProduct (x - y) (e j) = 0 := by
    intro j
    simp only [y, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have hsum : ∑ i, dotProduct x (e i) * dotProduct (e i) (e j) = dotProduct x (e j) := by
      rw [Finset.sum_eq_single j]
      · simp [he_orth j j]
      · intro i _ hij; simp [he_orth i j, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  have hy_orth : ∀ z ∈ S, dotProduct (x - y) z = 0 := by
    intro z hz
    rw [← he_span] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩; exact hy_orth_e j
    · simp
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [dotProduct_smul, ha, smul_zero]
  refine ⟨y, ⟨hy_mem, hy_orth⟩, ?_⟩
  rintro y' ⟨hy'_mem, hy'_orth⟩
  have hdiff_mem : y' - y ∈ S := S.sub_mem hy'_mem hy_mem
  have h0 : dotProduct (y' - y) (y' - y) = 0 := by
    have h1 := hy_orth (y' - y) hdiff_mem
    have h2 := hy'_orth (y' - y) hdiff_mem
    have hsub : (x - y) - (x - y') = y' - y := by abel
    calc dotProduct (y' - y) (y' - y)
        = dotProduct ((x - y) - (x - y')) (y' - y) := by rw [hsub]
      _ = dotProduct (x - y) (y' - y) - dotProduct (x - y') (y' - y) := sub_dotProduct _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp h0)

/-- Every submodule of `ι → ℝ` is closed (via explicit continuous orthogonal projection). -/
lemma submodule_isClosed_pi (S : Submodule ℝ (ι → ℝ)) : IsClosed (S : Set (ι → ℝ)) := by
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule S
  let P : (ι → ℝ) → (ι → ℝ) := fun x => ∑ i, dotProduct x (e i) • e i
  have hP_cont : Continuous P := by
    refine continuous_finset_sum _ fun i _ => Continuous.smul ?_ continuous_const
    simp only [dotProduct]
    exact continuous_finset_sum _ fun k _ => (continuous_apply k).mul continuous_const
  have hEq : (S : Set (ι → ℝ)) = { x | x = P x } := by
    ext x
    constructor
    · intro hx
      have huniq := exists_unique_orthProj S x
      have hPx_mem : P x ∈ S := Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
      have hPx_orth : ∀ z ∈ S, dotProduct (x - P x) z = 0 := by
        intro z hz
        rw [← he_span] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨j, rfl⟩
          simp only [P, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          have hsum : ∑ i, dotProduct x (e i) * dotProduct (e i) (e j) = dotProduct x (e j) := by
            rw [Finset.sum_eq_single j]
            · simp [he_orth j j]
            · intro i _ hij; simp [he_orth i j, hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          linarith
        · simp
        · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
        · intro c a _ ha; rw [dotProduct_smul, ha, smul_zero]
      have hx_orth : ∀ z ∈ S, dotProduct (x - x) z = 0 := fun z _ => by simp
      have h1 := huniq.choose_spec.2 x ⟨hx, hx_orth⟩
      have h2 := huniq.choose_spec.2 (P x) ⟨hPx_mem, hPx_orth⟩
      exact h1.trans h2.symm
    · intro hx
      rw [Set.mem_setOf_eq] at hx
      rw [SetLike.mem_coe, hx]
      exact Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
  rw [hEq]
  exact isClosed_eq continuous_id hP_cont

/-- Elementary matrix rank: `finrank ℝ (range A.mulVecLin)`. -/
noncomputable def matRank {α β : Type*} [Fintype β] (A : Matrix α β ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range A.mulVecLin)

lemma matRank_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matRank (A * B) ≤ matRank A := by
  simp only [matRank]
  have hrange : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  exact Submodule.finrank_mono hrange

lemma matRank_mul_le_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matRank (A * B) ≤ matRank B := by
  simp only [matRank]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end EuclideanFinite

/-! ## Section 1: Tensor Space, Mode Unfolding, Tucker Manifold, and Tucker Decomposition -/

section TensorBasics

variable {m : ℕ} {d : Fin m → ℕ}

/-- Multi-index set `[d₁] × ⋯ × [dₘ]`. -/
abbrev TensorIdx (d : Fin m → ℕ) := ∀ j : Fin m, Fin (d j)

/-- Ambient tensor space `ℝ^{d₁ × ⋯ × dₘ}`. -/
abbrev Tensor (d : Fin m → ℕ) := TensorIdx d → ℝ

/-- Total number of tensor entries `d* := ∏ j, d j`. -/
def dStar (d : Fin m → ℕ) : ℕ := ∏ j : Fin m, d j

lemma card_tensorIdx (d : Fin m → ℕ) : Fintype.card (TensorIdx d) = dStar d := by
  simp [TensorIdx, dStar, Fintype.card_pi]

lemma dStar_pos (hd : ∀ j : Fin m, 1 ≤ d j) : 0 < dStar d :=
  Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j)

/-- Frobenius inner product `⟨A, B⟩ = ∑ idx, A idx * B idx`. -/
def frobInner (A B : Tensor d) : ℝ := ∑ idx : TensorIdx d, A idx * B idx

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩`. -/
def frobNormSq (A : Tensor d) : ℝ := frobInner A A

/-- Frobenius norm `‖A‖_F = √⟨A, A⟩`. -/
noncomputable def frobNorm (A : Tensor d) : ℝ := Real.sqrt (frobNormSq A)

/-- Entrywise (Hadamard) product `A ⊙ B`. -/
def hadamard (A B : Tensor d) : Tensor d := fun idx => A idx * B idx

lemma frobInner_eq_dotProduct (A B : Tensor d) : frobInner A B = dotProduct A B := rfl

lemma frobInner_comm (A B : Tensor d) : frobInner A B = frobInner B A := by
  simp [frobInner, mul_comm]

lemma frobInner_add_left (A B C : Tensor d) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right (A B C : Tensor d) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, mul_add, Finset.sum_add_distrib]

lemma frobInner_sub_left (A B C : Tensor d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right (A B C : Tensor d) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, mul_sub, Finset.sum_sub_distrib]

lemma frobInner_smul_left (c : ℝ) (A B : Tensor d) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, Finset.mul_sum, mul_assoc]

lemma frobInner_smul_right (c : ℝ) (A B : Tensor d) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Finset.mul_sum, mul_left_comm]

lemma frobInner_neg_left (A B : Tensor d) :
    frobInner (-A) B = -frobInner A B := by
  simp [frobInner]

lemma frobInner_neg_right (A B : Tensor d) :
    frobInner A (-B) = -frobInner A B := by
  simp [frobInner]

lemma frobInner_zero_left (B : Tensor d) : frobInner (0 : Tensor d) B = 0 := by
  simp [frobInner]

lemma frobInner_zero_right (A : Tensor d) : frobInner A (0 : Tensor d) = 0 := by
  simp [frobInner]

lemma frobInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tensor d) (B : Tensor d) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, frobInner_add_left, ih]

lemma frobInner_sum_right {ι : Type*} (s : Finset ι) (A : Tensor d) (f : ι → Tensor d) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => frobInner_comm _ _

lemma frobNormSq_nonneg (A : Tensor d) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma frobNorm_nonneg (A : Tensor d) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frobNorm_sq (A : Tensor d) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma frobNormSq_eq_sum_sq (A : Tensor d) :
    frobNormSq A = ∑ idx : TensorIdx d, A idx ^ 2 := by
  simp [frobNormSq, frobInner, sq]

lemma frobNormSq_eq_zero_iff (A : Tensor d) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h; ext idx; exact sq_eq_zero_iff.mp (h idx (Finset.mem_univ _))
  · rintro rfl idx _; simp

lemma frobNorm_eq_zero_iff (A : Tensor d) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

lemma frobInner_sq_le (A B : Tensor d) :
    frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
  simpa [frobInner, frobNormSq, sq] using
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ A B

lemma abs_frobInner_le (A B : Tensor d) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have h1 : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact frobInner_sq_le A B
  have h2 : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_abs (frobInner A B), abs_nonneg (frobInner A B)]

lemma frobNormSq_add (A B : Tensor d) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_comm B A]
  ring

lemma frobNormSq_sub (A B : Tensor d) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_comm B A]
  ring

lemma frobNorm_add_le (A B : Tensor d) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have h1 : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, frobNormSq_add, add_sq, frobNorm_sq, frobNorm_sq]
    have hcs := abs_frobInner_le A B
    linarith [le_abs_self (frobInner A B)]
  have h2 : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [frobNorm_nonneg (A + B)]

/-- Canonical orthogonal projection of a tensor onto any linear subspace `S ≤ Tensor d` under the
Frobenius inner product (defined uniquely via `exists_unique_orthProj`). -/
noncomputable def projSubspace (S : Submodule ℝ (Tensor d)) (X : Tensor d) : Tensor d :=
  Classical.choose (exists_unique_orthProj S X)

lemma projSubspace_spec (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    projSubspace S X ∈ S ∧ ∀ Z ∈ S, frobInner (X - projSubspace S X) Z = 0 :=
  (Classical.choose_spec (exists_unique_orthProj S X)).1

lemma projSubspace_mem (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    projSubspace S X ∈ S := (projSubspace_spec S X).1

lemma projSubspace_orth (S : Submodule ℝ (Tensor d)) (X : Tensor d) {Z : Tensor d} (hZ : Z ∈ S) :
    frobInner (X - projSubspace S X) Z = 0 := (projSubspace_spec S X).2 Z hZ

lemma projSubspace_eq_iff (S : Submodule ℝ (Tensor d)) (X Y : Tensor d) :
    projSubspace S X = Y ↔ Y ∈ S ∧ ∀ Z ∈ S, frobInner (X - Y) Z = 0 := by
  constructor
  · rintro rfl; exact projSubspace_spec S X
  · intro hY; exact ((Classical.choose_spec (exists_unique_orthProj S X)).2 Y hY).symm

lemma projSubspace_add (S : Submodule ℝ (Tensor d)) (X Y : Tensor d) :
    projSubspace S (X + Y) = projSubspace S X + projSubspace S Y := by
  rw [projSubspace_eq_iff]
  refine ⟨S.add_mem (projSubspace_mem S X) (projSubspace_mem S Y), fun Z hZ => ?_⟩
  have hsub : X + Y - (projSubspace S X + projSubspace S Y) =
      (X - projSubspace S X) + (Y - projSubspace S Y) := by abel
  rw [hsub, frobInner_add_left, projSubspace_orth S X hZ, projSubspace_orth S Y hZ, add_zero]

lemma projSubspace_smul (S : Submodule ℝ (Tensor d)) (c : ℝ) (X : Tensor d) :
    projSubspace S (c • X) = c • projSubspace S X := by
  rw [projSubspace_eq_iff]
  refine ⟨S.smul_mem c (projSubspace_mem S X), fun Z hZ => ?_⟩
  have hsub : c • X - c • projSubspace S X = c • (X - projSubspace S X) := by
    rw [smul_sub]
  rw [hsub, frobInner_smul_left, projSubspace_orth S X hZ, mul_zero]

lemma projSubspace_self (S : Submodule ℝ (Tensor d)) {X : Tensor d} (hX : X ∈ S) :
    projSubspace S X = X :=
  (projSubspace_eq_iff S X X).mpr ⟨hX, fun Z _ => by simp [frobInner_zero_left]⟩

lemma projSubspace_inner_eq (S : Submodule ℝ (Tensor d)) (X : Tensor d) {Z : Tensor d}
    (hZ : Z ∈ S) : frobInner Z (projSubspace S X) = frobInner Z X := by
  have h := projSubspace_orth S X hZ
  rw [frobInner_comm, frobInner_sub_right] at h
  linarith

lemma projSubspace_inner_self (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    frobInner (projSubspace S X) X = frobNormSq (projSubspace S X) :=
  (projSubspace_inner_eq S X (projSubspace_mem S X)).symm

/-- Complementary multi-index set `∏_{k ≠ j} [d_k]` for mode-`j` matricization. -/
abbrev ModeComplIdx (d : Fin m → ℕ) (j : Fin m) := ∀ k : {k : Fin m // k ≠ j}, Fin (d k.1)

/-- Combine a mode-`j` index `a` and complementary index `b` into a full tensor multi-index. -/
def joinIdx (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j) : TensorIdx d :=
  fun k => if h : k = j then h ▸ a else b ⟨k, h⟩

/-- Split a full tensor multi-index into its mode-`j` coordinate and complementary coordinates. -/
def splitIdx (j : Fin m) (idx : TensorIdx d) : Fin (d j) × ModeComplIdx d j :=
  (idx j, fun k => idx k.1)

/-- Equivalence between `TensorIdx d` and `Fin (d j) × ModeComplIdx d j`. -/
def splitIdxEquiv (j : Fin m) : TensorIdx d ≃ Fin (d j) × ModeComplIdx d j where
  toFun := splitIdx j
  invFun p := joinIdx j p.1 p.2
  left_inv idx := by
    ext k
    simp only [joinIdx, splitIdx]
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp [joinIdx, splitIdx]
    · rename_i k
      simp [joinIdx, splitIdx, k.2]

@[simp] lemma joinIdx_self (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j) :
    joinIdx j a b j = a := by simp [joinIdx]

@[simp] lemma joinIdx_ne (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j)
    {k : Fin m} (hk : k ≠ j) : joinIdx j a b k = b ⟨k, hk⟩ := by
  simp [joinIdx, hk]

/-- Mode-`j` matricization `mat_j(T) ∈ ℝ^{d_j × d_{-j}}`. -/
def modeUnfold (j : Fin m) (T : Tensor d) : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ :=
  fun a b => T (joinIdx j a b)

/-- Inverse of mode-`j` matricization. -/
def modeFold (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ) : Tensor d :=
  fun idx => M (idx j) (fun k => idx k.1)

lemma modeUnfold_modeFold (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ) :
    modeUnfold j (modeFold j M) = M := by
  ext a b
  simp only [modeUnfold, modeFold, joinIdx_self]
  congr 1
  funext k
  exact joinIdx_ne j a b k.2

lemma modeFold_modeUnfold (j : Fin m) (T : Tensor d) :
    modeFold j (modeUnfold j T) = T := by
  ext idx
  simp only [modeFold, modeUnfold]
  exact congrArg T ((splitIdxEquiv j).left_inv idx)

lemma modeUnfold_add (j : Fin m) (A B : Tensor d) :
    modeUnfold j (A + B) = modeUnfold j A + modeUnfold j B := rfl

lemma modeUnfold_smul (j : Fin m) (c : ℝ) (A : Tensor d) :
    modeUnfold j (c • A) = c • modeUnfold j A := rfl

lemma frobInner_eq_modeUnfold (j : Fin m) (A B : Tensor d) :
    frobInner A B = ∑ a : Fin (d j), ∑ b : ModeComplIdx d j,
      modeUnfold j A a b * modeUnfold j B a b := by
  rw [frobInner, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx => ?_)
  have hinv : joinIdx j (idx j) (fun k => idx k.1) = idx := (splitIdxEquiv j).left_inv idx
  simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, modeUnfold, hinv]

/-- Mode-`j` matricization rank `rank_j(T) := finrank ℝ (range (modeUnfold j T).mulVecLin)`. -/
noncomputable def modeRank (j : Fin m) (T : Tensor d) : ℕ := matRank (modeUnfold j T)

/-- Fixed multilinear-rank Tucker manifold `M_r := { T | ∀ j, rank_j(T) = r j }`. -/
def tuckerManifold (r : Fin m → ℕ) : Set (Tensor d) :=
  { T : Tensor d | ∀ j : Fin m, modeRank j T = r j }

/-! ### Smallest Mode Singular Value `σ_min(T)` (Canonical, Gauge-Independent) -/

/-- Minimum positive mode-`j` singular value `σ_{r_j}(mat_j(T))` defined variationally on the
column space `im(mat_j(T))`. -/
noncomputable def modeMinSV (j : Fin m) (T : Tensor d) : ℝ :=
  sInf { x : ℝ | ∃ u : Fin (d j) → ℝ,
    u ∈ LinearMap.range (modeUnfold j T).mulVecLin ∧
    (∑ i, u i ^ 2 = 1) ∧
    x = Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) }

/-- Minimum mode singular value `σ_min(T) := min_j σ_{r_j}(mat_j(T))`. -/
noncomputable def sigmaMin (hm : 0 < m) (T : Tensor d) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun j => modeMinSV j T)

/-- Matrix Frobenius squared norm. -/
def matFrobSq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ :=
  ∑ a, ∑ b, M a b ^ 2

lemma matFrobSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matFrobSq_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B := by
  simp only [matFrobSq, Matrix.mul_apply]
  calc ∑ a, ∑ c, (∑ b, A a b * B b c) ^ 2
      ≤ ∑ a, ∑ c, (∑ b, A a b ^ 2) * (∑ b, B b c ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
        exact sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun b => A a b) (fun b => B b c)
    _ = (∑ a, ∑ b, A a b ^ 2) * (∑ b, ∑ c, B b c ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm

lemma frobNormSq_eq_matFrobSq (j : Fin m) (T : Tensor d) :
    frobNormSq T = matFrobSq (modeUnfold j T) := by
  rw [frobNormSq, frobInner_eq_modeUnfold j]
  simp [matFrobSq, sq]

lemma modeMinSV_le_mulVec (j : Fin m) (T : Tensor d) (u : Fin (d j) → ℝ)
    (hu : u ∈ LinearMap.range (modeUnfold j T).mulVecLin) :
    modeMinSV j T * Real.sqrt (∑ i, u i ^ 2) ≤
      Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := by
  by_cases h0 : ∑ i, u i ^ 2 = 0
  · simp [h0, Real.sqrt_nonneg]
  · have hpos : 0 < ∑ i, u i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    set s := Real.sqrt (∑ i, u i ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    set u' : Fin (d j) → ℝ := s⁻¹ • u
    have hu'mem : u' ∈ LinearMap.range (modeUnfold j T).mulVecLin :=
      Submodule.smul_mem _ _ hu
    have hu'norm : ∑ i, u' i ^ 2 = 1 := by
      simp only [u', Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hbdd : BddBelow { x : ℝ | ∃ v : Fin (d j) → ℝ,
        v ∈ LinearMap.range (modeUnfold j T).mulVecLin ∧
        (∑ i, v i ^ 2 = 1) ∧
        x = Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec v b) ^ 2) } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hle : modeMinSV j T ≤ Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u' b) ^ 2) :=
      csInf_le hbdd ⟨u', hu'mem, hu'norm, rfl⟩
    have hscale : Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u' b) ^ 2) =
        s⁻¹ * Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := by
      have hmv : (modeUnfold j T)ᵀ.mulVec u' = s⁻¹ • (modeUnfold j T)ᵀ.mulVec u :=
        Matrix.mulVec_smul _ _ _
      simp only [hmv, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    rw [hscale] at hle
    have := mul_le_mul_of_nonneg_right hle hs.le
    rw [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at this
    exact this

lemma modeMinSV_pos {r : Fin m → ℕ} (j : Fin m) {T : Tensor d}
    (hr : 1 ≤ r j) (hT : modeRank j T = r j) : 0 < modeMinSV j T := by
  let M := modeUnfold j T
  let R := LinearMap.range M.mulVecLin
  let S : Set (Fin (d j) → ℝ) := { u | u ∈ R ∧ ∑ i, u i ^ 2 = 1 }
  have hS_closed : IsClosed S := by
    have hR : IsClosed (R : Set (Fin (d j) → ℝ)) := submodule_isClosed_pi R
    have hEq : IsClosed { u : Fin (d j) → ℝ | ∑ i, u i ^ 2 = 1 } :=
      isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    exact hR.inter hEq
  have hS_sub_box : S ⊆ Set.univ.pi (fun _ : Fin (d j) => Set.Icc (-1 : ℝ) 1) := by
    intro u hu i _
    have hle : u i ^ 2 ≤ ∑ k, u k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
    rw [hu.2] at hle
    exact ⟨by nlinarith, by nlinarith⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub_box
  have hS_nonempty : S.Nonempty := by
    have hdim : 0 < Module.finrank ℝ R := by
      have : Module.finrank ℝ R = r j := hT
      omega
    obtain ⟨v, hvR, hv0⟩ : ∃ v ∈ R, v ≠ 0 := by
      by_contra h
      push_neg at h
      have hbot : R = ⊥ := (Submodule.eq_bot_iff R).mpr h
      rw [hbot, finrank_bot] at hdim
      exact lt_irrefl 0 hdim
    have hvsq : 0 < ∑ i, v i ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      intro heq
      apply hv0
      ext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp heq.symm i (Finset.mem_univ _))
    refine ⟨(Real.sqrt (∑ i, v i ^ 2))⁻¹ • v, Submodule.smul_mem _ _ hvR, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hvsq.le, inv_mul_cancel₀ hvsq.ne']
  let f : (Fin (d j) → ℝ) → ℝ := fun u => Real.sqrt (∑ b, (Mᵀ.mulVec u b) ^ 2)
  have hf_cont : Continuous f := by
    refine Real.continuous_sqrt.comp (continuous_finset_sum _ fun b _ => ?_)
    refine Continuous.pow ?_ 2
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
  have hfu₀_pos : 0 < f u₀ := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
    intro hzero
    have hMT : Mᵀ.mulVec u₀ = 0 := by
      ext b
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm b (Finset.mem_univ _))
    rcases hu₀S.1 with ⟨w, hw⟩
    have hdot : dotProduct u₀ u₀ = 0 := by
      calc dotProduct u₀ u₀ = dotProduct u₀ (M.mulVec w) := by rw [← hw]; rfl
        _ = dotProduct (Mᵀ.mulVec u₀) w := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hMT, zero_dotProduct]
    have hsum0 : ∑ i, u₀ i ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    linarith [hu₀S.2]
  have hle_sInf : f u₀ ≤ modeMinSV j T := by
    refine le_csInf ?_ ?_
    · exact ⟨f u₀, u₀, hu₀S.1, hu₀S.2, rfl⟩
    · rintro x ⟨v, hvR, hv1, rfl⟩
      exact hu₀min ⟨hvR, hv1⟩
  exact lt_of_lt_of_le hfu₀_pos hle_sInf

lemma sigmaMin_pos {r : Fin m → ℕ} (hm : 0 < m) {T : Tensor d}
    (hr : ∀ j, 1 ≤ r j) (hT : T ∈ tuckerManifold r) : 0 < sigmaMin hm T := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [sigmaMin, Finset.lt_inf'_iff]
  intro j _
  exact modeMinSV_pos j (hr j) (hT j)

/-! ### Tucker Product, Mode Unfolding, Inner-Product Identity, and Tucker Decomposition -/

/-- Multilinear Tucker product `C ×₁ U₁ ⋯ ×ₘ Uₘ`. -/
def tuckerProd {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) : Tensor d :=
  fun idx => ∑ α : TensorIdx r, C α * ∏ j : Fin m, U j (idx j) (α j)

/-- Kronecker product of all factor matrices except mode `j`: `U_{-j} ∈ ℝ^{d_{-j} × r_{-j}}`. -/
def kronCompl {r : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r k)) ℝ) :
    Matrix (ModeComplIdx d j) (ModeComplIdx r j) ℝ :=
  fun b β => ∏ k : {k : Fin m // k ≠ j}, U k.1 (b k) (β k)

lemma modeUnfold_tuckerProd {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m) :
    modeUnfold j (tuckerProd C U) = U j * modeUnfold j C * (kronCompl j U)ᵀ := by
  ext a b
  simp only [modeUnfold, tuckerProd, Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
  have hrhs : ∑ β : ModeComplIdx r j,
      (∑ γ : Fin (r j), U j a γ * C (joinIdx j γ β)) *
        ∏ k : {k : Fin m // k ≠ j}, U k.1 (b k) (β k) =
      ∑ p : Fin (r j) × ModeComplIdx r j,
        C (joinIdx j p.1 p.2) *
          (U j a p.1 * ∏ k : {k : Fin m // k ≠ j}, U k.1 (b k) (p.2 k)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrhs]
  refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun α => ?_
  simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx]
  have hprod : ∏ k : Fin m, U k (joinIdx j a b k) (α k) =
      U j a (α j) * ∏ k : {k : Fin m // k ≠ j}, U k.1 (b k) (α k.1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), joinIdx_self]
    congr 1
    refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk => by rw [joinIdx_ne j a b (Finset.mem_erase.mp hk).1])
  rw [hprod]
  have hC : C α = C (joinIdx j (α j) (fun k => α k.1)) :=
    congrArg C ((splitIdxEquiv j).left_inv α).symm
  rw [hC]

lemma kronCompl_mul_transpose {r₁ r₂ : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r₁ k)) ℝ)
    (V : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r₂ k)) ℝ) :
    (kronCompl j U)ᵀ * kronCompl j V =
      fun α β => ∏ k : {k : Fin m // k ≠ j}, ((U k.1)ᵀ * V k.1) (α k) (β k) := by
  ext α β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
  have h1 : ∀ b : ModeComplIdx d j,
      (∏ k : {k : Fin m // k ≠ j}, U k.1 (b k) (α k)) *
      (∏ k : {k : Fin m // k ≠ j}, V k.1 (b k) (β k)) =
      ∏ k : {k : Fin m // k ≠ j}, (U k.1 (b k) (α k) * V k.1 (b k) (β k)) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.1)) =>
    U k.1 i (α k) * V k.1 i (β k))).symm

lemma kronCompl_transpose_mul_self {r : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r k)) ℝ)
    (hU : ∀ k, (U k)ᵀ * U k = 1) :
    (kronCompl j U)ᵀ * kronCompl j U = 1 := by
  rw [kronCompl_mul_transpose]
  ext α β
  simp_rw [hU]
  by_cases h : α = β
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Master Frobenius inner-product identity for Tucker products. -/
lemma frobInner_tuckerProd {r₁ r₂ : Fin m → ℕ}
    (C₁ : Tensor r₁) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₁ j)) ℝ)
    (C₂ : Tensor r₂) (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₂ j)) ℝ) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ V) =
      ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
        C₁ α * C₂ β * ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) := by
  simp only [frobInner, tuckerProd]
  calc ∑ idx : TensorIdx d,
        (∑ α : TensorIdx r₁, C₁ α * ∏ j, U j (idx j) (α j)) *
        (∑ β : TensorIdx r₂, C₂ β * ∏ j, V j (idx j) (β j))
      = ∑ idx : TensorIdx d, ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          (C₁ α * C₂ β) * ∏ j, (U j (idx j) (α j) * V j (idx j) (β j)) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.prod_mul_distrib]; ring
    _ = ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          (C₁ α * C₂ β) * ∑ idx : TensorIdx d, ∏ j, (U j (idx j) (α j) * V j (idx j) (β j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          C₁ α * C₂ β * ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        congr 1
        rw [(Fintype.prod_sum (fun (j : Fin m) (i : Fin (d j)) => U j i (α j) * V j i (β j))).symm]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Matrix.mul_apply, Matrix.transpose_apply]

lemma frobInner_tuckerProd_orthonormal {r : Fin m → ℕ}
    (C₁ C₂ : Tensor r) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hU : ∀ j, (U j)ᵀ * U j = 1) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ U) = frobInner C₁ C₂ := by
  rw [frobInner_tuckerProd]
  simp_rw [hU]
  rw [frobInner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ β j := by
      by_contra h; push_neg at h; exact hβα (funext h).symm
    have h0 : (∏ k : Fin m, (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ) (α k) (β k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ α) h

lemma frobInner_tuckerProd_eq_zero_of_orth {r₁ r₂ : Fin m → ℕ}
    (C₁ : Tensor r₁) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₁ j)) ℝ)
    (C₂ : Tensor r₂) (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₂ j)) ℝ)
    (j₀ : Fin m) (horth : (U j₀)ᵀ * V j₀ = 0) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ V) = 0 := by
  rw [frobInner_tuckerProd]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  have h0 : ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [horth])
  simp [h0]

lemma tuckerProd_add_core {r : Fin m → ℕ} (C₁ C₂ : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (C₁ + C₂) U = tuckerProd C₁ U + tuckerProd C₂ U := by
  ext idx
  simp [tuckerProd, add_mul, Finset.sum_add_distrib]

lemma tuckerProd_smul_core {r : Fin m → ℕ} (c : ℝ) (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (c • C) U = c • tuckerProd C U := by
  ext idx
  simp [tuckerProd, Finset.mul_sum, mul_assoc]

lemma tuckerProd_zero_core {r : Fin m → ℕ}
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (0 : Tensor r) U = 0 := by
  ext idx
  simp [tuckerProd]

lemma tuckerProd_update_add {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m)
    (A B : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd C (Function.update U j (A + B)) =
      tuckerProd C (Function.update U j A) + tuckerProd C (Function.update U j B) := by
  ext idx
  simp only [tuckerProd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsplit : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      ∏ k : Fin m, Function.update U j M k (idx k) (α k) =
        M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, U k (idx k) (α k) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit (A + B), hsplit A, hsplit B]
  simp only [Matrix.add_apply]
  ring

lemma tuckerProd_update_smul {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m)
    (c : ℝ) (A : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd C (Function.update U j (c • A)) =
      c • tuckerProd C (Function.update U j A) := by
  ext idx
  simp only [tuckerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsplit : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      ∏ k : Fin m, Function.update U j M k (idx k) (α k) =
        M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, U k (idx k) (α k) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit (c • A), hsplit A]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma tuckerProd_update_zero {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m) :
    tuckerProd C (Function.update U j 0) = 0 := by
  ext idx
  simp only [tuckerProd, Pi.zero_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  have h0 : ∏ k : Fin m, Function.update U j 0 k (idx k) (α k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  simp [h0]

/-- An orthonormal Tucker decomposition `T = C ×₁ U₁ ⋯ ×ₘ Uₘ` with `U_jᵀ U_j = I_{r_j}` and
full mode-`j` core rank `rank_j(C) = r_j`. -/
structure TuckerDecomp (r : Fin m → ℕ) (T : Tensor d) where
  core : Tensor r
  factor : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ
  orthonormal : ∀ j : Fin m, (factor j)ᵀ * factor j = 1
  reconstruct : tuckerProd core factor = T
  core_rank : ∀ j : Fin m, modeRank j core = r j

/-- Existence of an orthonormal Tucker decomposition for every tensor `T ∈ M_r`. -/
theorem exists_tuckerDecomp {r : Fin m → ℕ} {T : Tensor d} (hT : T ∈ tuckerManifold r) :
    Nonempty (TuckerDecomp r T) := by
  have hU_exists : ∀ j : Fin m,
      ∃ Uj : Matrix (Fin (d j)) (Fin (r j)) ℝ,
        Ujᵀ * Uj = 1 ∧ Uj * Ujᵀ * modeUnfold j T = modeUnfold j T := by
    intro j
    let M := modeUnfold j T
    let R := LinearMap.range M.mulVecLin
    obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule R
    have hdim : Module.finrank ℝ R = r j := hT j
    let e' : Fin (r j) → (Fin (d j) → ℝ) := fun α => e (finCongr hdim.symm α)
    let Uj : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun a α => e' α a
    have he'_orth : ∀ α β, dotProduct (e' α) (e' β) = if α = β then 1 else 0 := by
      intro α β
      simp only [e', he_orth, Equiv.apply_eq_iff_eq]
    refine ⟨Uj, ?_, ?_⟩
    · ext α β
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Uj, Matrix.one_apply]
      simpa [dotProduct] using he'_orth α β
    · ext a col
      let v : Fin (d j) → ℝ := fun i => M i col
      have hvR : v ∈ R := ⟨Pi.single col 1, by
        ext i
        simp only [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single col]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ col) h⟩
      have hproj_eq : ∑ α : Fin (r j), dotProduct v (e' α) • e' α = v := by
        have hsum_eq : ∑ α : Fin (r j), dotProduct v (e' α) • e' α =
            ∑ i : Fin (Module.finrank ℝ R), dotProduct v (e i) • e i :=
          Fintype.sum_equiv (finCongr hdim.symm) _ _ fun _ => rfl
        rw [hsum_eq]
        have hdiff_mem : v - ∑ i, dotProduct v (e i) • e i ∈ R :=
          R.sub_mem hvR (Submodule.sum_mem R fun i _ => Submodule.smul_mem R _ (he_mem i))
        have hdiff_orth_e : ∀ j₀, dotProduct (v - ∑ i, dotProduct v (e i) • e i) (e j₀) = 0 := by
          intro j₀
          simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          have hs : ∑ i, dotProduct v (e i) * dotProduct (e i) (e j₀) = dotProduct v (e j₀) := by
            rw [Finset.sum_eq_single j₀]
            · simp [he_orth j₀ j₀]
            · intro i _ hij; simp [he_orth i j₀, hij]
            · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
          linarith
        have hdiff_orth : ∀ z ∈ R, dotProduct (v - ∑ i, dotProduct v (e i) • e i) z = 0 := by
          intro z hz
          rw [← he_span] at hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨j₀, rfl⟩; exact hdiff_orth_e j₀
          · simp
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
        have h0 := hdiff_orth _ hdiff_mem
        exact (sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp h0)).symm
      have hpt := congrFun hproj_eq a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt
      have hcol : (Uj * Ujᵀ * M) a col = ∑ α : Fin (r j), dotProduct v (e' α) * e' α a := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Uj, v, dotProduct]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hcol, hpt]
  choose U hUorth hUproj using hU_exists
  let C : Tensor r := fun α => ∑ idx : TensorIdx d, T idx * ∏ j : Fin m, U j (idx j) (α j)
  let applySet (s : Finset (Fin m)) : Tensor d :=
    fun idx => ∑ idx' : TensorIdx d, T idx' *
      ∏ j : Fin m, if j ∈ s then (U j * (U j)ᵀ) (idx j) (idx' j)
                   else if idx j = idx' j then 1 else 0
  have happly_empty : applySet ∅ = T := by
    ext idx
    simp only [applySet, Finset.notMem_empty, ↓reduceIte]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro idx' _ hne
      obtain ⟨j, hj⟩ : ∃ j, idx j ≠ idx' j := by
        by_contra h; push_neg at h; exact hne (funext h).symm
      have h0 : (∏ k : Fin m, if idx k = idx' k then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have happly_insert : ∀ (s : Finset (Fin m)) (j : Fin m), j ∉ s →
      applySet s = T → applySet (insert j s) = T := by
    intro s j hj hs
    ext idx
    have hrewrite : applySet (insert j s) idx =
        ∑ a' : Fin (d j), (U j * (U j)ᵀ) (idx j) a' *
          applySet s (joinIdx j a' (fun k => idx k.1)) := by
      simp only [applySet, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Finset.sum_eq_single (idx' j)]
      · rw [← mul_assoc, mul_comm ((U j * (U j)ᵀ) (idx j) (idx' j)) (T idx'), mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => if k ∈ s then _ else _) (Finset.mem_univ j)]
        simp only [Finset.mem_insert_self, ↓reduceIte, hj, joinIdx_self]
        rw [one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Finset.mem_insert, hkj]
      · intro a' _ ha'
        have h0 : (∏ k : Fin m, if k ∈ s then
            (U k * (U k)ᵀ) (joinIdx j a' (fun k => idx k.1) k) (idx' k)
            else if joinIdx j a' (fun k => idx k.1) k = idx' k then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, ha'])
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrewrite, hs]
    have hrow := congrFun (congrFun (hUproj j) (idx j)) (fun k => idx k.1)
    have hinv : joinIdx j (idx j) (fun k => idx k.1) = idx := (splitIdxEquiv j).left_inv idx
    simpa [Matrix.mul_apply, modeUnfold, hinv] using hrow
  have happly_univ : applySet Finset.univ = T := by
    suffices ∀ s : Finset (Fin m), applySet s = T from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact happly_empty
    | insert j s hj ih => exact happly_insert s j hj ih
  have hreconstruct : tuckerProd C U = T := by
    rw [← happly_univ]
    ext idx
    simp only [tuckerProd, C, applySet, Finset.mem_univ, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hprod_mul : ∀ α : TensorIdx r,
        (∏ j : Fin m, U j (idx' j) (α j)) * (∏ j : Fin m, U j (idx j) (α j)) =
          ∏ j : Fin m, (U j (idx j) (α j) * U j (idx' j) (α j)) := by
      intro α
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => mul_comm _ _
    simp_rw [hprod_mul]
    rw [(Fintype.prod_sum (fun (j : Fin m) (αj : Fin (r j)) =>
      U j (idx j) αj * U j (idx' j) αj)).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hcore_rank : ∀ j : Fin m, modeRank j C = r j := by
    intro j
    have h1 : modeUnfold j T = U j * modeUnfold j C * (kronCompl j U)ᵀ := by
      rw [← hreconstruct, modeUnfold_tuckerProd]
    have h2 : modeUnfold j C = (U j)ᵀ * modeUnfold j T * kronCompl j U := by
      rw [h1]
      calc modeUnfold j C
          = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ) * modeUnfold j C *
              (1 : Matrix (ModeComplIdx r j) (ModeComplIdx r j) ℝ) := by simp
        _ = ((U j)ᵀ * U j) * modeUnfold j C * ((kronCompl j U)ᵀ * kronCompl j U) := by
            rw [hUorth j, kronCompl_transpose_mul_self j U hUorth]
        _ = (U j)ᵀ * (U j * modeUnfold j C * (kronCompl j U)ᵀ) * kronCompl j U := by
            simp [Matrix.mul_assoc]
    have hle1 : modeRank j T ≤ modeRank j C := by
      simp only [modeRank, h1]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    have hle2 : modeRank j C ≤ modeRank j T := by
      simp only [modeRank, h2]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    rw [← hT j]
    exact le_antisymm hle2 hle1
  exact ⟨⟨C, U, hUorth, hreconstruct, hcore_rank⟩⟩

/-- Every orthonormal Tucker decomposition preserves `σ_min`: `σ_min(T) ≤ ‖C_{(j)}ᵀ v‖₂ / ‖v‖₂`. -/
lemma sigmaMin_le_core_mulVec {r : Fin m → ℕ} (hm : 0 < m) {T : Tensor d}
    (td : TuckerDecomp r T) (j : Fin m) (v : Fin (r j) → ℝ) :
    sigmaMin hm T * Real.sqrt (∑ α, v α ^ 2) ≤
      Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsmin_le : sigmaMin hm T ≤ modeMinSV j T := Finset.inf'_le _ (Finset.mem_univ j)
  let u : Fin (d j) → ℝ := (td.factor j).mulVec v
  have hunfold : modeUnfold j T = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
    have h := congrArg (modeUnfold j) td.reconstruct
    rw [modeUnfold_tuckerProd] at h
    exact h.symm
  have hu_mem : u ∈ LinearMap.range (modeUnfold j T).mulVecLin := by
    have hsurj : Function.Surjective (modeUnfold j td.core).mulVecLin := by
      have hfin : Module.finrank ℝ (LinearMap.range (modeUnfold j td.core).mulVecLin) =
          Module.finrank ℝ (Fin (r j) → ℝ) := by
        simpa [modeRank, matRank] using td.core_rank j
      have htop := Submodule.eq_top_of_finrank_eq hfin
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨w, hw⟩ := hsurj v
    refine ⟨(kronCompl j td.factor).mulVec w, ?_⟩
    change (modeUnfold j T).mulVec ((kronCompl j td.factor).mulVec w) = u
    rw [hunfold, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    simpa [u, Matrix.mulVecLin_apply] using congrArg (td.factor j).mulVec hw
  have hu_norm : ∑ i, u i ^ 2 = ∑ α, v α ^ 2 := by
    have hdot : dotProduct u u = dotProduct v v := by
      calc dotProduct ((td.factor j).mulVec v) ((td.factor j).mulVec v)
          = dotProduct ((td.factor j)ᵀ.mulVec ((td.factor j).mulVec v)) v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (((td.factor j)ᵀ * td.factor j).mulVec v) v := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [td.orthonormal j, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hMTu_norm : ∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2 =
      ∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2 := by
    have hvec : (modeUnfold j T)ᵀ.mulVec u =
        (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec v) := by
      rw [hunfold]
      simp only [u, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      rw [td.orthonormal j, Matrix.mul_one]
    rw [hvec]
    set z := (modeUnfold j td.core)ᵀ.mulVec v
    have hdot : dotProduct ((kronCompl j td.factor).mulVec z) ((kronCompl j td.factor).mulVec z) =
        dotProduct z z := by
      calc dotProduct ((kronCompl j td.factor).mulVec z) ((kronCompl j td.factor).mulVec z)
          = dotProduct ((kronCompl j td.factor)ᵀ.mulVec ((kronCompl j td.factor).mulVec z)) z := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (((kronCompl j td.factor)ᵀ * kronCompl j td.factor).mulVec z) z := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct z z := by
            rw [kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  calc sigmaMin hm T * Real.sqrt (∑ α, v α ^ 2)
      ≤ modeMinSV j T * Real.sqrt (∑ α, v α ^ 2) :=
        mul_le_mul_of_nonneg_right hsmin_le (Real.sqrt_nonneg _)
    _ = modeMinSV j T * Real.sqrt (∑ i, u i ^ 2) := by rw [hu_norm]
    _ ≤ Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := modeMinSV_le_mulVec j T u hu_mem
    _ = Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) := by rw [hMTu_norm]

/-- Row-wise coercivity: `σ_min(T)² ‖M‖_F² ≤ ‖M C_{(j)}‖_F²` for any matrix `M`. -/
lemma sigmaMin_sq_mul_matFrobSq_le {r : Fin m → ℕ} {α : Type*} [Fintype α]
    (hm : 0 < m) {T : Tensor d} (td : TuckerDecomp r T) (j : Fin m)
    (M : Matrix α (Fin (r j)) ℝ) (hsmin : 0 ≤ sigmaMin hm T) :
    sigmaMin hm T ^ 2 * matFrobSq M ≤ matFrobSq (M * modeUnfold j td.core) := by
  simp only [matFrobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hrow := sigmaMin_le_core_mulVec hm td j (fun k => M a k)
  have hsq : (sigmaMin hm T * Real.sqrt (∑ k, M a k ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec (fun k => M a k) β) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hsmin (Real.sqrt_nonneg _)) hrow 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum] at hsq
  refine hsq.trans_eq ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]

end TensorBasics

/-! ## Section 2: Geometric Tangent Space, Second Fundamental Form, Minimality, and Curvature Bounds -/

section CalculusHelpers

/-- Elementary 1D derivative rules derived directly from `HasFDerivAt` / `HasDerivAt`
(so we stay strictly within the pre-built Mathlib olean cache). -/
lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.add hg using 1
  ext; simp

lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.sub hg using 1
  ext; simp

lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.mul hg using 1
  ext; simp; ring

lemma hasDerivAt_const_mul' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  simpa using hasDerivAt_mul' (hasDerivAt_const x c) hf

lemma hasDerivAt_pi' {ι : Type*} [Fintype ι] {f : ℝ → (ι → ℝ)} {f' : ι → ℝ} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun t => f t i) (f' i) x := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext t; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  simp_rw [hasDerivAt_iff_hasFDerivAt]

lemma contDiff_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := by
  have hEq : deriv f = fun x => fderiv ℝ f x 1 := by ext x; rfl
  rw [hEq]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma contDiffAt_deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (deriv f) x := by
  have hEq : deriv f = fun t => fderiv ℝ f t 1 := by ext t; rfl
  rw [hEq]
  exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasDerivAt_add' (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hmul := hasDerivAt_mul' h1 h2
      convert hmul using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hia
      rw [herase, Finset.prod_insert (by simp [ha])]
      ring

/-- Second derivative of a product `f * g` at `0` when `f 0 = 0` and `g 0 = 0` equals `2 * f' 0 * g' 0`. -/
lemma hasDerivAt_deriv_mul_of_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t => deriv (fun s => f s * g s) t) (2 * deriv f 0 * deriv g 0) 0 := by
  have hfg_diff : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 f t :=
      (hf.of_le (by norm_num)).eventually (by decide)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g t :=
      (hg.of_le (by norm_num)).eventually (by decide)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1.differentiableAt (by norm_num), ht2.differentiableAt (by norm_num)⟩
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t := by
    filter_upwards [hfg_diff] with t ⟨htf, htg⟩
    exact (hasDerivAt_mul' htf.hasDerivAt htg.hasDerivAt).deriv
  have hderiv_f : DifferentiableAt ℝ (deriv f) 0 :=
    (contDiffAt_deriv' (n := 1) (by simpa using hf)).differentiableAt (by norm_num)
  have hderiv_g : DifferentiableAt ℝ (deriv g) 0 :=
    (contDiffAt_deriv' (n := 1) (by simpa using hg)).differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hsum : HasDerivAt (fun t => deriv f t * g t + f t * deriv g t)
      ((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) +
       (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 :=
    hasDerivAt_add' (hasDerivAt_mul' hderiv_f.hasDerivAt hg1.hasDerivAt)
      (hasDerivAt_mul' hf1.hasDerivAt hderiv_g.hasDerivAt)
  rw [hf0, hg0] at hsum
  have hval : (deriv (deriv f) 0 * 0 + deriv f 0 * deriv g 0) +
      (deriv f 0 * deriv g 0 + 0 * deriv (deriv g) 0) = 2 * deriv f 0 * deriv g 0 := by ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq hderiv_ev

end CalculusHelpers

section TuckerGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- Smooth curve `γ : ℝ → Tensor d` staying in the Tucker manifold `M_r` on a neighborhood of `0`
with basepoint `γ 0 = T₀`. -/
def IsSmoothCurveIn (r : Fin m → ℕ) (T₀ : Tensor d) (γ : ℝ → Tensor d) : Prop :=
  ContDiff ℝ ⊤ γ ∧ γ 0 = T₀ ∧ ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ tuckerManifold r

/-- Geometric tangent set of `M_r` at `T₀`: velocities `γ'(0)` of smooth curves in `M_r`. -/
def geometricTangentSet (r : Fin m → ℕ) (T₀ : Tensor d) : Set (Tensor d) :=
  { V : Tensor d | ∃ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ ∧ HasDerivAt γ V 0 }

/-- Unique Tucker tangent-space gauge `(dC, dU₁, ..., dUₘ)` with `U_jᵀ dU_j = 0`. -/
structure TangentGauge {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) where
  dCore : Tensor r
  dFactor : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ
  orth : ∀ j : Fin m, (td.factor j)ᵀ * dFactor j = 0

/-- Map a tangent gauge `(dC, dU)` to its ambient tangent tensor
`dC × U + ∑_j C ×_j dU_j ×_{k ≠ j} U_k`. -/
def gaugeToTangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : Tensor d :=
  tuckerProd g.dCore td.factor +
    ∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))

/-- Zero tangent gauge. -/
def TangentGauge.zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    TangentGauge td where
  dCore := 0
  dFactor := fun _ => 0
  orth := fun j => by simp

/-- Sum of two tangent gauges. -/
def TangentGauge.add {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (g₁ g₂ : TangentGauge td) : TangentGauge td where
  dCore := g₁.dCore + g₂.dCore
  dFactor := fun j => g₁.dFactor j + g₂.dFactor j
  orth := fun j => by rw [Matrix.mul_add, g₁.orth j, g₂.orth j, add_zero]

/-- Difference of two tangent gauges. -/
def TangentGauge.sub {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (g₁ g₂ : TangentGauge td) : TangentGauge td where
  dCore := g₁.dCore - g₂.dCore
  dFactor := fun j => g₁.dFactor j - g₂.dFactor j
  orth := fun j => by rw [Matrix.mul_sub, g₁.orth j, g₂.orth j, sub_self]

/-- Scalar multiple of a tangent gauge. -/
def TangentGauge.smul {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (c : ℝ) (g : TangentGauge td) : TangentGauge td where
  dCore := c • g.dCore
  dFactor := fun j => c • g.dFactor j
  orth := fun j => by rw [Matrix.mul_smul, g.orth j, smul_zero]

lemma gaugeToTangent_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    gaugeToTangent td (TangentGauge.zero td) = 0 := by
  simp [gaugeToTangent, TangentGauge.zero, tuckerProd_zero_core, tuckerProd_update_zero]

lemma gaugeToTangent_add {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    gaugeToTangent td (g₁.add g₂) = gaugeToTangent td g₁ + gaugeToTangent td g₂ := by
  simp only [gaugeToTangent, TangentGauge.add, tuckerProd_add_core, tuckerProd_update_add,
    Finset.sum_add_distrib]
  abel

lemma gaugeToTangent_smul {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (c : ℝ) (g : TangentGauge td) :
    gaugeToTangent td (g.smul c) = c • gaugeToTangent td g := by
  simp only [gaugeToTangent, TangentGauge.smul, tuckerProd_smul_core, tuckerProd_update_smul,
    Finset.smul_sum, smul_add]

lemma gaugeToTangent_sub {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    gaugeToTangent td (g₁.sub g₂) = gaugeToTangent td g₁ - gaugeToTangent td g₂ := by
  have h : g₁.sub g₂ = g₁.add (g₂.smul (-1)) := by
    cases g₁; cases g₂
    simp only [TangentGauge.sub, TangentGauge.add, TangentGauge.smul, sub_eq_add_neg, neg_one_smul]
  rw [h, gaugeToTangent_add, gaugeToTangent_smul, neg_one_smul, sub_eq_add_neg]

/-- Explicit Tucker tangent subspace `T_{T₀} M_r` associated with a Tucker decomposition `td`. -/
def tuckerTangentSubspace {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    Submodule ℝ (Tensor d) where
  carrier := { V | ∃ g : TangentGauge td, gaugeToTangent td g = V }
  add_mem' := by
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₁.add g₂, gaugeToTangent_add td g₁ g₂⟩
  zero_mem' := ⟨TangentGauge.zero td, gaugeToTangent_zero td⟩
  smul_mem' := by
    rintro c _ ⟨g, rfl⟩
    exact ⟨g.smul c, gaugeToTangent_smul td c g⟩

lemma frobNormSq_tuckerProd_update {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    frobNormSq (tuckerProd td.core (Function.update td.factor j M)) =
      matFrobSq (M * modeUnfold j td.core) := by
  rw [frobNormSq_eq_matFrobSq j, modeUnfold_tuckerProd]
  have hup : Function.update td.factor j M j = M := Function.update_self j M td.factor
  have hkron : kronCompl j (Function.update td.factor j M) = kronCompl j td.factor := by
    ext b β
    simp only [kronCompl]
    exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
  rw [hup, hkron]
  set A := M * modeUnfold j td.core
  set K := kronCompl j td.factor
  have hK : Kᵀ * K = 1 := kronCompl_transpose_mul_self j td.factor td.orthonormal
  simp only [matFrobSq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdot : dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β)) =
      dotProduct (fun β => A a β) (fun β => A a β) := by
    calc dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β))
        = dotProduct (Kᵀ.mulVec (K.mulVec (fun β => A a β))) (fun β => A a β) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct ((Kᵀ * K).mulVec (fun β => A a β)) (fun β => A a β) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (fun β => A a β) (fun β => A a β) := by rw [hK, Matrix.one_mulVec]
  have hlhs : ∑ b : ModeComplIdx d j, (A * Kᵀ) a b ^ 2 =
      dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum : ∑ x : ModeComplIdx r j, A a x * K b x =
        ∑ x : ModeComplIdx r j, K b x * A a x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum]
  rw [hlhs, hdot]
  simp [dotProduct, sq]

lemma frobInner_gaugeToTangent_orth_core_factor {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (dC : Tensor r) (j : Fin m)
    (dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ) (horth : (td.factor j)ᵀ * dUj = 0) :
    frobInner (tuckerProd dC td.factor) (tuckerProd td.core (Function.update td.factor j dUj)) = 0 :=
  frobInner_tuckerProd_eq_zero_of_orth dC td.factor td.core (Function.update td.factor j dUj) j
    (by simpa [Function.update_self] using horth)

lemma frobInner_gaugeToTangent_orth_factors {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) {j ℓ : Fin m} (hjℓ : j ≠ ℓ)
    (dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ) (dUℓ : Matrix (Fin (d ℓ)) (Fin (r ℓ)) ℝ)
    (horth_j : (td.factor j)ᵀ * dUj = 0) :
    frobInner (tuckerProd td.core (Function.update td.factor j dUj))
      (tuckerProd td.core (Function.update td.factor ℓ dUℓ)) = 0 := by
  refine frobInner_tuckerProd_eq_zero_of_orth td.core (Function.update td.factor j dUj)
    td.core (Function.update td.factor ℓ dUℓ) j ?_
  rw [Function.update_self, Function.update_of_ne hjℓ]
  have hT := congrArg Matrix.transpose horth_j
  simpa [Matrix.transpose_mul] using hT

/-- Exact orthogonal-block Frobenius norm identity for Tucker tangent vectors:
`‖V‖_F² = ‖dC‖_F² + ∑_j ‖dU_j C_{(j)}‖_F²`. -/
lemma frobNormSq_gaugeToTangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) :
    frobNormSq (gaugeToTangent td g) =
      frobNormSq g.dCore + ∑ j : Fin m, matFrobSq (g.dFactor j * modeUnfold j td.core) := by
  rw [gaugeToTangent, frobNormSq_add]
  have hcross : frobInner (tuckerProd g.dCore td.factor)
      (∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))) = 0 := by
    rw [frobInner_sum_right]
    exact Finset.sum_eq_zero fun j _ =>
      frobInner_gaugeToTangent_orth_core_factor td g.dCore j (g.dFactor j) (g.orth j)
  have hcore : frobNormSq (tuckerProd g.dCore td.factor) = frobNormSq g.dCore :=
    frobInner_tuckerProd_orthonormal g.dCore g.dCore td.factor td.orthonormal
  have hfactors : frobNormSq (∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))) =
      ∑ j : Fin m, matFrobSq (g.dFactor j * modeUnfold j td.core) := by
    rw [frobNormSq, frobInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_sum_right, Finset.sum_eq_single j]
    · exact frobNormSq_tuckerProd_update td j (g.dFactor j)
    · intro ℓ _ hℓj
      exact frobInner_gaugeToTangent_orth_factors td hℓj.symm (g.dFactor j) (g.dFactor ℓ) (g.orth j)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcross, hcore, hfactors]
  ring

/-- Uniqueness of tangent gauge for every `V ∈ tuckerTangentSubspace td`. -/
lemma gaugeToTangent_injective {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    {g₁ g₂ : TangentGauge td} (heq : gaugeToTangent td g₁ = gaugeToTangent td g₂) :
    g₁.dCore = g₂.dCore ∧ ∀ j, g₁.dFactor j = g₂.dFactor j := by
  have hdiff : gaugeToTangent td (g₁.sub g₂) = 0 := by
    rw [gaugeToTangent_sub, heq, sub_self]
  have hns : frobNormSq (g₁.sub g₂).dCore +
      ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 := by
    rw [← frobNormSq_gaugeToTangent td (g₁.sub g₂), hdiff]
    simp [frobNormSq, frobInner_zero_left]
  have hcore0 : frobNormSq (g₁.sub g₂).dCore = 0 := by
    have h1 := frobNormSq_nonneg (g₁.sub g₂).dCore
    have h2 : 0 ≤ ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) :=
      Finset.sum_nonneg fun _ _ => matFrobSq_nonneg _
    linarith
  have hsum0 : ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 := by
    linarith
  have hdC : g₁.dCore = g₂.dCore :=
    sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hcore0)
  have hsmin_pos : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  refine ⟨hdC, fun j => ?_⟩
  have hj0 : matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => matFrobSq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
  have hcoerc := sigmaMin_sq_mul_matFrobSq_le hm td j ((g₁.sub g₂).dFactor j) hsmin_pos.le
  rw [hj0] at hcoerc
  have hM0 : matFrobSq ((g₁.sub g₂).dFactor j) = 0 := by
    have hnn := matFrobSq_nonneg ((g₁.sub g₂).dFactor j)
    nlinarith [sq_pos_of_pos hsmin_pos]
  ext a α
  have ha0 : ∑ β : Fin (r j), ((g₁.sub g₂).dFactor j a β) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      hM0 a (Finset.mem_univ a)
  have hα0 : ((g₁.sub g₂).dFactor j a α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha0 α (Finset.mem_univ α)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hα0)

/-! ### Perturbation Membership in `M_r` and Explicit Polynomial Curves/Surfaces -/

/-- General perturbation lemma: if `‖ΔC‖_F < σ_min(T₀)` and `U_jᵀ ΔU_j = 0` for all `j`,
then `(C + ΔC) ×_j (U_j + ΔU_j) ∈ M_r`. -/
lemma tuckerProd_perturb_mem_tuckerManifold {r : Fin m → ℕ} (hm : 0 < m)
    {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (ΔC : Tensor r) (ΔU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hΔC : frobNorm ΔC < sigmaMin hm T₀)
    (hΔU : ∀ j : Fin m, (td.factor j)ᵀ * ΔU j = 0) :
    tuckerProd (td.core + ΔC) (fun j => td.factor j + ΔU j) ∈ tuckerManifold r := by
  let W : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ := fun j => td.factor j + ΔU j
  -- Each W j has a left inverse L j = (W_jᵀ W_j)⁻¹ W_jᵀ
  have hleft_inv : ∀ j : Fin m, ∃ L : Matrix (Fin (r j)) (Fin (d j)) ℝ, L * W j = 1 := by
    intro j
    let G : Matrix (Fin (r j)) (Fin (r j)) ℝ := (W j)ᵀ * W j
    have hG_eq : G = 1 + (ΔU j)ᵀ * ΔU j := by
      simp only [G, W, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, td.orthonormal j,
        hΔU j]
      have hT : (ΔU j)ᵀ * td.factor j = 0 := by
        have h := congrArg Matrix.transpose (hΔU j)
        simpa [Matrix.transpose_mul] using h
      rw [hT, zero_add, add_zero]
    have hG_inj : Function.Injective G.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdot : dotProduct v (G.mulVec v) = 0 := by
        change dotProduct v (G.mulVecLin v) = 0; rw [hv, dotProduct_zero]
      have hge : dotProduct v v ≤ dotProduct v (G.mulVec v) := by
        rw [hG_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        have hnn : 0 ≤ dotProduct v (((ΔU j)ᵀ * ΔU j).mulVec v) := by
          have heq : dotProduct v (((ΔU j)ᵀ * ΔU j).mulVec v) =
              dotProduct ((ΔU j).mulVec v) ((ΔU j).mulVec v) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
          rw [heq]
          exact dotProduct_self_nonneg _
        linarith
      exact (dotProduct_self_eq_zero_iff v).mp (le_antisymm (hdot ▸ hge) (dotProduct_self_nonneg v))
    have hG_bij : Function.Bijective G.mulVecLin :=
      ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
    let Ginv : Matrix (Fin (r j)) (Fin (r j)) ℝ :=
      LinearMap.toMatrix' (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm.toLinearMap
    have hGinvG : Ginv * G = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : Matrix.toLin' Ginv = (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm.toLinearMap :=
        Matrix.toLin'_toMatrix' _
      rw [h1]
      exact (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm_apply_apply v
    refine ⟨Ginv * (W j)ᵀ, ?_⟩
    rw [Matrix.mul_assoc, hGinvG]
  choose L hL using hleft_inv
  -- Show modeRank j (tuckerProd (C + ΔC) W) = modeRank j (C + ΔC) = r j
  intro j
  let KL : Matrix (ModeComplIdx r j) (ModeComplIdx d j) ℝ :=
    fun α b => ∏ k : {k : Fin m // k ≠ j}, L k.1 (α k) (b k)
  have hKL : KL * kronCompl j W = 1 := by
    ext α β
    simp only [Matrix.mul_apply, KL, kronCompl]
    have h1 : ∀ b : ModeComplIdx d j,
        (∏ k : {k : Fin m // k ≠ j}, L k.1 (α k) (b k)) *
        (∏ k : {k : Fin m // k ≠ j}, W k.1 (b k) (β k)) =
        ∏ k : {k : Fin m // k ≠ j}, (L k.1 (α k) (b k) * W k.1 (b k) (β k)) :=
      fun b => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.1)) =>
      L k.1 (α k) i * W k.1 i (β k))).symm]
    have hmul : ∀ k : {k : Fin m // k ≠ j},
        ∑ i : Fin (d k.1), L k.1 (α k) i * W k.1 i (β k) =
          (1 : Matrix (Fin (r k.1)) (Fin (r k.1)) ℝ) (α k) (β k) := by
      intro k
      have hk := congrFun (congrFun (hL k.1) (α k)) (β k)
      simpa [Matrix.mul_apply] using hk
    simp_rw [hmul]
    by_cases h : α = β
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
        by_contra hall; push_neg at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  have h1 : modeUnfold j (tuckerProd (td.core + ΔC) W) =
      W j * modeUnfold j (td.core + ΔC) * (kronCompl j W)ᵀ :=
    modeUnfold_tuckerProd (td.core + ΔC) W j
  have h2 : modeUnfold j (td.core + ΔC) =
      L j * modeUnfold j (tuckerProd (td.core + ΔC) W) * KLᵀ := by
    rw [h1]
    have hKT : (kronCompl j W)ᵀ * KLᵀ = 1 := by
      rw [← Matrix.transpose_mul, hKL, Matrix.transpose_one]
    calc modeUnfold j (td.core + ΔC)
        = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ) * modeUnfold j (td.core + ΔC) *
            (1 : Matrix (ModeComplIdx r j) (ModeComplIdx r j) ℝ) := by simp
      _ = (L j * W j) * modeUnfold j (td.core + ΔC) * ((kronCompl j W)ᵀ * KLᵀ) := by
          rw [hL j, hKT]
      _ = L j * (W j * modeUnfold j (td.core + ΔC) * (kronCompl j W)ᵀ) * KLᵀ := by
          simp [Matrix.mul_assoc]
  have hrank_eq : modeRank j (tuckerProd (td.core + ΔC) W) = modeRank j (td.core + ΔC) := by
    refine le_antisymm ?_ ?_
    · simp only [modeRank, h1]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    · simp only [modeRank, h2]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
  rw [hrank_eq]
  -- Show modeRank j (td.core + ΔC) = r j by showing range (modeUnfold j (td.core + ΔC)).mulVecLin = ⊤
  let M := modeUnfold j (td.core + ΔC)
  have hrange_top : LinearMap.range M.mulVecLin = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : Fin (r j) → ℝ, x ∉ LinearMap.range M.mulVecLin := by
      by_contra hall; push_neg at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨y, ⟨hy_mem, hy_orth⟩, _⟩ := exists_unique_orthProj (LinearMap.range M.mulVecLin) x
    set v := x - y
    have hv_ne : v ≠ 0 := by
      intro hv0; exact hx (sub_eq_zero.mp hv0 ▸ hy_mem)
    have hv_MT : Mᵀ.mulVec v = 0 := by
      ext β
      have hcol : (fun a => M a β) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single β 1, by
        ext a
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single β]
        · simp
        · intro γ _ hγ; simp [Pi.single_eq_of_ne hγ]
        · intro h; exact absurd (Finset.mem_univ β) h⟩
      have horth := hy_orth _ hcol
      simpa [v, Matrix.mulVec, dotProduct, mul_comm] using horth
    -- Now contradict hΔC < sigmaMin using Mᵀ v = 0 => C_{(j)}ᵀ v = -(ΔC)_{(j)}ᵀ v
    have hC_eq : (modeUnfold j td.core)ᵀ.mulVec v = -((modeUnfold j ΔC)ᵀ.mulVec v) := by
      have hadd : (modeUnfold j td.core)ᵀ.mulVec v + (modeUnfold j ΔC)ᵀ.mulVec v = 0 := by
        simpa [M, modeUnfold_add, Matrix.transpose_add, Matrix.add_mulVec] using hv_MT
      exact eq_neg_of_add_eq_zero_left hadd
    have hv_norm_pos : 0 < Real.sqrt (∑ α, v α ^ 2) := by
      refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
      intro h0
      apply hv_ne
      ext α
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm α (Finset.mem_univ _))
    have hlb := sigmaMin_le_core_mulVec hm td j v
    have hub : Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) ≤
        frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) := by
      have hsq : ∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2 ≤
          frobNormSq ΔC * ∑ α, v α ^ 2 := by
        rw [frobNormSq_eq_matFrobSq j, matFrobSq]
        calc ∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2
            ≤ ∑ β, (∑ α, (modeUnfold j ΔC α β) ^ 2) * (∑ α, v α ^ 2) := by
              refine Finset.sum_le_sum fun β _ => ?_
              simpa [Matrix.mulVec, dotProduct] using
                sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun α => modeUnfold j ΔC α β) v
          _ = (∑ α, ∑ β, (modeUnfold j ΔC α β) ^ 2) * (∑ α, v α ^ 2) := by
              rw [← Finset.sum_mul, Finset.sum_comm]
      have hsq' : Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) ^ 2 ≤
          (frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, frobNorm_sq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hsq
      have hnn : 0 ≤ frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) :=
        mul_nonneg (frobNorm_nonneg ΔC) (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2)]
    have heq_norm : Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) =
        Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) := by
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hC_eq, Pi.neg_apply, neg_sq]
    rw [heq_norm] at hlb
    have hlt : frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) <
        sigmaMin hm T₀ * Real.sqrt (∑ α, v α ^ 2) :=
      mul_lt_mul_of_pos_right hΔC hv_norm_pos
    linarith
  change matRank M = r j
  rw [matRank, hrange_top, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Explicit polynomial curve `γ(s) = (C + s dC) ×_j (U_j + s dU_j)` through `T₀` with velocity `V`. -/
def polyCurve {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) (s : ℝ) : Tensor d :=
  tuckerProd (td.core + s • g.dCore) (fun j => td.factor j + s • g.dFactor j)

lemma polyCurve_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : polyCurve td g 0 = T₀ := by
  simp [polyCurve, td.reconstruct]

lemma polyCurve_contDiff {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : ContDiff ℝ ⊤ (polyCurve td g) := by
  rw [contDiff_pi]
  intro idx
  simp only [polyCurve, tuckerProd]
  refine ContDiff.sum fun α _ => ContDiff.mul ?_ ?_
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · refine contDiff_finset_prod' Finset.univ fun j _ => ?_
    exact contDiff_const.add (contDiff_id.mul contDiff_const)

lemma polyCurve_hasDerivAt {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : HasDerivAt (polyCurve td g) (gaugeToTangent td g) 0 := by
  rw [hasDerivAt_pi']
  intro idx
  simp only [polyCurve, tuckerProd, gaugeToTangent, Pi.add_apply, Finset.sum_apply]
  have hterm : ∀ α : TensorIdx r,
      HasDerivAt (fun s : ℝ => (td.core α + s * g.dCore α) *
        ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
        (g.dCore α * (∏ j : Fin m, td.factor j (idx j) (α j)) +
         td.core α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
           ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
    intro α
    have h1 : HasDerivAt (fun s : ℝ => td.core α + s * g.dCore α) (g.dCore α) 0 := by
      simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.core α))
        (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id (0 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ => ∏ j : Fin m,
        (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
        (∑ j : Fin m, g.dFactor j (idx j) (α j) *
          ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
      have hp := hasDerivAt_finset_prod' Finset.univ (x := (0 : ℝ))
        (f := fun j s => td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))
        (f' := fun j => g.dFactor j (idx j) (α j))
        fun j _ => by
          simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor j (idx j) (α j)))
            (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id (0 : ℝ)))
      simpa using hp
    simpa using hasDerivAt_mul' h1 h2
  have hsum := hasDerivAt_finset_sum' Finset.univ fun α _ => hterm α
  convert hsum using 1
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∏ k : Fin m, Function.update td.factor j (g.dFactor j) k (idx k) (α k) =
      g.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit]

lemma polyCurve_isSmoothCurveIn {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : IsSmoothCurveIn r T₀ (polyCurve td g) := by
  refine ⟨polyCurve_contDiff td g, polyCurve_zero td g, ?_⟩
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  have hcont : Continuous (fun s : ℝ => |s| * frobNorm g.dCore) :=
    continuous_abs.mul continuous_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * frobNorm g.dCore < sigmaMin hm T₀ := by
    have h0 : |(0 : ℝ)| * frobNorm g.dCore < sigmaMin hm T₀ := by simpa using hsmin
    exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [hev] with s hs
  refine tuckerProd_perturb_mem_tuckerManifold hm td (s • g.dCore) (fun j => s • g.dFactor j) ?_ ?_
  · have hnorm : frobNorm (s • g.dCore) = |s| * frobNorm g.dCore := by
      rw [frobNorm, frobNormSq, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]; rfl
    rw [hnorm]; exact hs
  · intro j; rw [Matrix.mul_smul, g.orth j, smul_zero]

/-! ### Normal-Orthogonality Characterization of `tuckerTangentSubspace` and Curve-Independence -/

/-- Projection of a tensor onto block `S ⊆ Fin m` (applying `P_j^⊥ = I - U_j U_jᵀ` on `j ∈ S`
and `P_j = U_j U_jᵀ` on `j ∉ S`). -/
def blockProj {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (S : Finset (Fin m)) (Y : Tensor d) : Tensor d :=
  fun idx => ∑ idx' : TensorIdx d, Y idx' *
    ∏ j : Fin m, (if j ∈ S then (1 - td.factor j * (td.factor j)ᵀ)
                  else (td.factor j * (td.factor j)ᵀ)) (idx j) (idx' j)

lemma sum_blockProj {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) (Y : Tensor d) :
    ∑ S : Finset (Fin m), blockProj td S Y = Y := by
  ext idx
  simp only [Finset.sum_apply, blockProj]
  rw [Finset.sum_comm]
  have hinner : ∀ idx' : TensorIdx d,
      ∑ S : Finset (Fin m), Y idx' *
        ∏ j : Fin m, (if j ∈ S then (1 - td.factor j * (td.factor j)ᵀ)
                      else (td.factor j * (td.factor j)ᵀ)) (idx j) (idx' j) =
      Y idx' * ∏ j : Fin m, (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) (idx j) (idx' j) := by
    intro idx'
    rw [← Finset.mul_sum]
    congr 1
    have hprod_add : ∏ j : Fin m,
        (((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) - td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) +
         (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) =
        ∑ S ∈ Finset.univ.powerset,
          (∏ j ∈ S, ((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) - td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) *
          (∏ j ∈ Finset.univ \ S, (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) :=
      Finset.prod_add _ _ _
    have h1 : ∀ j : Fin m,
        ((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) - td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) +
        (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) =
        (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) (idx j) (idx' j) := by
      intro j; simp [Matrix.sub_apply]
    simp_rw [h1] at hprod_add
    rw [hprod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
    have hf1 : Finset.filter (fun j => j ∈ S) Finset.univ = S := by ext j; simp
    have hf2 : Finset.filter (fun j => j ∉ S) Finset.univ = Finset.univ \ S := by ext j; simp
    rw [hf1, hf2]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by simp [hj]
    · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
  simp_rw [hinner]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro idx' _ hne
    obtain ⟨j, hj⟩ : ∃ j, idx j ≠ idx' j := by
      by_contra h; push_neg at h; exact hne (funext h).symm
    have h0 : (∏ k : Fin m, (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) (idx k) (idx' k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Every tangent vector `Z ∈ tuckerTangentSubspace td` annihilates all normal test pairs `(u, w)`
where `U_jᵀ u = 0` and `mat_j(T₀) w = 0`. -/
lemma tangent_normal_orth {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    {Z : Tensor d} (hZ : Z ∈ tuckerTangentSubspace td)
    (j : Fin m) (u : Fin (d j) → ℝ) (hu : (td.factor j)ᵀ.mulVec u = 0)
    (w : ModeComplIdx d j → ℝ) (hw : (modeUnfold j T₀).mulVec w = 0) :
    dotProduct u ((modeUnfold j Z).mulVec w) = 0 := by
  rcases hZ with ⟨g, rfl⟩
  have hUnfold_T0 : modeUnfold j T₀ =
      td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
    have h := congrArg (modeUnfold j) td.reconstruct
    rw [modeUnfold_tuckerProd] at h; exact h.symm
  have hCw : (modeUnfold j td.core * (kronCompl j td.factor)ᵀ).mulVec w = 0 := by
    have h := congrArg (td.factor j)ᵀ.mulVec hw
    rw [Matrix.mulVec_zero, hUnfold_T0, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, td.orthonormal j, Matrix.one_mul] at h
    exact h
  have hterm_core : dotProduct u ((modeUnfold j (tuckerProd g.dCore td.factor)).mulVec w) = 0 := by
    rw [modeUnfold_tuckerProd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  have hterm_fac : ∀ ℓ : Fin m,
      dotProduct u ((modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w) = 0 := by
    intro ℓ
    rw [modeUnfold_tuckerProd]
    by_cases hℓj : ℓ = j
    · subst hℓj
      rw [Function.update_self]
      have hk : kronCompl ℓ (Function.update td.factor ℓ (g.dFactor ℓ)) = kronCompl ℓ td.factor := by
        ext b β; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
      rw [hk, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_zero, dotProduct_zero]
    · rw [Function.update_of_ne (Ne.symm hℓj), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  have hsum : modeUnfold j (gaugeToTangent td g) =
      modeUnfold j (tuckerProd g.dCore td.factor) +
        ∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) := by
    ext a b
    simp [gaugeToTangent, modeUnfold, Matrix.sum_apply]
  rw [hsum, Matrix.add_mulVec, dotProduct_add, hterm_core, zero_add]
  have hmul_sum : (∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w =
      ∑ ℓ : Fin m, (modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmul_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun ℓ _ => hterm_fac ℓ

/-- Converse characterization: any tensor annihilating all normal test pairs `(u, w)` lies in
`tuckerTangentSubspace td`. -/
lemma mem_tuckerTangentSubspace_of_normal_orth {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (X : Tensor d)
    (hX : ∀ (j : Fin m) (u : Fin (d j) → ℝ), (td.factor j)ᵀ.mulVec u = 0 →
      ∀ (w : ModeComplIdx d j → ℝ), (modeUnfold j T₀).mulVec w = 0 →
        dotProduct u ((modeUnfold j X).mulVec w) = 0) :
    X ∈ tuckerTangentSubspace td := by
  let S := tuckerTangentSubspace td
  let Y := X - projSubspace S X
  suffices hY0 : Y = 0 by
    have hEq : X = projSubspace S X := sub_eq_zero.mp hY0
    rw [hEq]; exact projSubspace_mem S X
  have hY_orth_S : ∀ Z ∈ S, frobInner Y Z = 0 := fun Z hZ => projSubspace_orth S X hZ
  have hY_orth_norm : ∀ (j : Fin m) (u : Fin (d j) → ℝ), (td.factor j)ᵀ.mulVec u = 0 →
      ∀ (w : ModeComplIdx d j → ℝ), (modeUnfold j T₀).mulVec w = 0 →
        dotProduct u ((modeUnfold j Y).mulVec w) = 0 := by
    intro j u hu w hw
    have hsub : modeUnfold j Y = modeUnfold j X - modeUnfold j (projSubspace S X) := rfl
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub, hX j u hu w hw,
      tangent_normal_orth td (projSubspace_mem S X) j u hu w hw, sub_self]
  have hUnfold_T0 : ∀ j : Fin m, modeUnfold j T₀ =
      td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
    intro j; have h := congrArg (modeUnfold j) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
  -- Show blockProj td B Y = 0 for every B : Finset (Fin m)
  rw [← sum_blockProj td Y]
  refine Finset.sum_eq_zero fun B _ => ?_
  by_cases hB0 : B = ∅
  · subst hB0
    -- blockProj td ∅ Y = tuckerProd C' U for C' = Y × Uᵀ
    let C' : Tensor r := fun α => ∑ idx' : TensorIdx d, Y idx' * ∏ j : Fin m, td.factor j (idx' j) (α j)
    have hC'_zero : C' = 0 := by
      have hmem : tuckerProd C' td.factor ∈ S := by
        refine ⟨⟨C', fun _ => 0, fun _ => by simp⟩, ?_⟩
        simp [gaugeToTangent, tuckerProd_update_zero]
      have horth := hY_orth_S _ hmem
      have heq : frobInner Y (tuckerProd C' td.factor) = frobNormSq C' := by
        simp only [frobInner, tuckerProd, frobNormSq]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hl : ∑ idx : TensorIdx d, Y idx * (C' α * ∏ j : Fin m, td.factor j (idx j) (α j)) =
            C' α * ∑ idx : TensorIdx d, Y idx * ∏ j : Fin m, td.factor j (idx j) (α j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [hl]
      rw [heq] at horth
      exact (frobNormSq_eq_zero_iff C').mp horth
    ext idx
    simp only [blockProj, Finset.notMem_empty, ↓reduceIte, Pi.zero_apply]
    have hfact : ∑ idx' : TensorIdx d, Y idx' *
        ∏ j : Fin m, (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) =
        tuckerProd C' td.factor idx := by
      simp only [tuckerProd, C']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hmul : ∀ α : TensorIdx r,
          (∏ j : Fin m, td.factor j (idx' j) (α j)) * (∏ j : Fin m, td.factor j (idx j) (α j)) =
          ∏ j : Fin m, (td.factor j (idx j) (α j) * td.factor j (idx' j) (α j)) := by
        intro α; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => mul_comm _ _
      simp_rw [hmul]
      rw [(Fintype.prod_sum (fun (j : Fin m) (αj : Fin (r j)) =>
        td.factor j (idx j) αj * td.factor j (idx' j) αj)).symm]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfact, hC'_zero, tuckerProd_zero_core]; rfl
  · obtain ⟨j, hjB⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
    by_cases hB1 : B = {j}
    · subst hB1
      -- B = {j}: show N := (1 - U_j U_jᵀ) * mat_j(Y) * kronCompl j U = 0
      let PjPerp : Matrix (Fin (d j)) (Fin (d j)) ℝ := 1 - td.factor j * (td.factor j)ᵀ
      have hPj_orth : (td.factor j)ᵀ * PjPerp = 0 := by
        simp [PjPerp, Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal j]
      let N : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ := PjPerp * modeUnfold j Y * kronCompl j td.factor
      have hN0 : N = 0 := by
        ext a β
        -- Show row a of N is 0 by showing it is orthogonal to range C_{(j)}ᵀ and ker C_{(j)}
        let row : ModeComplIdx r j → ℝ := fun γ => N a γ
        let u : Fin (d j) → ℝ := fun i => PjPerp a i
        have hu : (td.factor j)ᵀ.mulVec u = 0 := by
          ext α
          have h := congrFun (congrFun hPj_orth α) a
          have hsym : ∀ x y, PjPerp x y = PjPerp y x := by
            intro x y
            have hs : PjPerpᵀ = PjPerp := by simp [PjPerp, Matrix.transpose_sub, Matrix.transpose_mul]
            exact (congrFun (congrFun hs y) x)
          simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym a i]
        have hrow_dot : ∀ q : ModeComplIdx r j → ℝ,
            dotProduct row q = dotProduct u ((modeUnfold j Y).mulVec ((kronCompl j td.factor).mulVec q)) := by
          intro q
          simp only [row, N, u, dotProduct, Matrix.mul_apply, Matrix.mulVec]
          calc ∑ γ, (∑ b, (∑ i, PjPerp a i * modeUnfold j Y i b) * kronCompl j td.factor b γ) * q γ
              = ∑ γ, ∑ b, ∑ i, PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) := by
                refine Finset.sum_congr rfl fun γ _ => ?_
                simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ b, ∑ γ, ∑ i, PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_comm
            _ = ∑ b, ∑ i, ∑ γ, PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ b, ∑ γ, PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_comm
            _ = ∑ i, PjPerp a i * ∑ b, modeUnfold j Y i b * ∑ γ, kronCompl j td.factor b γ * q γ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp_rw [← Finset.mul_sum]
        -- Orthogonal to ker C_{(j)}
        have hrow_ker : ∀ q : ModeComplIdx r j → ℝ, (modeUnfold j td.core).mulVec q = 0 →
            dotProduct row q = 0 := by
          intro q hq
          rw [hrow_dot q]
          refine hY_orth_norm j u hu ((kronCompl j td.factor).mulVec q) ?_
          rw [hUnfold_T0 j, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]
        -- Orthogonal to range C_{(j)}ᵀ
        have hrow_range : ∀ v : Fin (r j) → ℝ,
            dotProduct row ((modeUnfold j td.core)ᵀ.mulVec v) = 0 := by
          intro v
          let dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun i α => u i * v α
          have hdUj : (td.factor j)ᵀ * dUj = 0 := by
            ext α γ
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dUj, Matrix.zero_apply]
            have h1 : ∑ i, td.factor j i α * (u i * v γ) =
                ((td.factor j)ᵀ.mulVec u α) * v γ := by
              simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
            rw [h1, hu, Pi.zero_apply, zero_mul]
          have hmem : tuckerProd td.core (Function.update td.factor j dUj) ∈ S := by
            refine ⟨⟨0, Function.update (fun _ => 0) j dUj, fun k => ?_⟩, ?_⟩
            · by_cases hkj : k = j
              · subst hkj; simpa using hdUj
              · simp [Function.update_of_ne hkj]
            · simp only [gaugeToTangent, tuckerProd_zero_core, zero_add]
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [Function.update_of_ne hkj, tuckerProd_update_zero]
              · intro h; exact absurd (Finset.mem_univ j) h
          have horth := hY_orth_S _ hmem
          rw [frobInner_eq_modeUnfold j, modeUnfold_tuckerProd, Function.update_self] at horth
          have hk : kronCompl j (Function.update td.factor j dUj) = kronCompl j td.factor := by
            ext b γ; simp only [kronCompl]
            exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
          rw [hk] at horth
          rw [hrow_dot]
          have hEq : dotProduct u ((modeUnfold j Y).mulVec ((kronCompl j td.factor).mulVec
              ((modeUnfold j td.core)ᵀ.mulVec v))) =
              ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
                modeUnfold j Y i b * (dUj * modeUnfold j td.core * (kronCompl j td.factor)ᵀ) i b := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dUj]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            calc u i * (modeUnfold j Y i b * ∑ γ, kronCompl j td.factor b γ *
                    ∑ α, modeUnfold j td.core α γ * v α)
                = ∑ γ, ∑ α, u i * modeUnfold j Y i b * kronCompl j td.factor b γ *
                    modeUnfold j td.core α γ * v α := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => by ring
              _ = modeUnfold j Y i b * ∑ γ, (∑ α, u i * v α * modeUnfold j td.core α γ) *
                    kronCompl j td.factor b γ := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => by ring
          rw [hEq, horth]
        -- Split row = p + (row - p) with p ∈ range C_{(j)}ᵀ and (row - p) ∈ ker C_{(j)}
        let R := LinearMap.range (modeUnfold j td.core)ᵀ.mulVecLin
        obtain ⟨p, ⟨hpR, hp_orth⟩, _⟩ := exists_unique_orthProj R row
        have hker : (modeUnfold j td.core).mulVec (row - p) = 0 := by
          ext α
          have hmem : (fun γ => modeUnfold j td.core α γ) ∈ R := ⟨Pi.single α 1, by
            ext γ
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            rw [Finset.sum_eq_single α]
            · simp
            · intro δ _ hδ; simp [Pi.single_eq_of_ne hδ]
            · intro h; exact absurd (Finset.mem_univ α) h⟩
          have ho := hp_orth _ hmem
          simpa [Matrix.mulVec, dotProduct, mul_comm] using ho
        rcases hpR with ⟨v, hv⟩
        have hdot0 : dotProduct row row = 0 := by
          have hsplit : row = p + (row - p) := by abel
          calc dotProduct row row
              = dotProduct row (p + (row - p)) := by rw [← hsplit]
            _ = dotProduct row p + dotProduct row (row - p) := dotProduct_add _ _ _
            _ = dotProduct row ((modeUnfold j td.core)ᵀ.mulVec v) + dotProduct row (row - p) := by
                rw [← hv]; rfl
            _ = 0 := by rw [hrow_range v, hrow_ker (row - p) hker, add_zero]
        have hrow0 : row = 0 := (dotProduct_self_eq_zero_iff row).mp hdot0
        exact congrFun hrow0 β
      -- Show blockProj td {j} Y idx = (N * (kronCompl j U)ᵀ) (idx j) (fun k => idx k.1) = 0
      ext idx
      have hpt : blockProj td {j} Y idx = (N * (kronCompl j td.factor)ᵀ) (idx j) (fun k => idx k.1) := by
        simp only [blockProj, N, Matrix.mul_apply, Matrix.transpose_apply, kronCompl, modeUnfold]
        -- Rewrite RHS as sum over idx' using splitIdxEquiv j
        have hrhs : ∑ γ : ModeComplIdx r j,
            (∑ b : ModeComplIdx d j, (∑ i : Fin (d j), PjPerp (idx j) i * Y (joinIdx j i b)) *
              ∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (b k) (γ k)) *
            ∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (idx k.1) (γ k) =
            ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
              Y (joinIdx j i b) * (PjPerp (idx j) i *
                ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 * (td.factor k.1)ᵀ) (idx k.1) (b k)) := by
          calc ∑ γ : ModeComplIdx r j,
                (∑ b : ModeComplIdx d j, (∑ i : Fin (d j), PjPerp (idx j) i * Y (joinIdx j i b)) *
                  ∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (b k) (γ k)) *
                ∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (idx k.1) (γ k)
              = ∑ γ : ModeComplIdx r j, ∑ b : ModeComplIdx d j, ∑ i : Fin (d j),
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (idx k.1) (γ k) * td.factor k.1 (b k) (γ k)) := by
                refine Finset.sum_congr rfl fun γ _ => ?_
                simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
                have hcomm : (∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (b k) (γ k)) *
                    (∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (idx k.1) (γ k)) =
                    ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (idx k.1) (γ k) * td.factor k.1 (b k) (γ k)) := by
                  rw [← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun k _ => mul_comm _ _
                rw [mul_assoc (PjPerp (idx j) i * Y (joinIdx j i b)), hcomm]; ring
            _ = ∑ b : ModeComplIdx d j, ∑ γ : ModeComplIdx r j, ∑ i : Fin (d j),
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (idx k.1) (γ k) * td.factor k.1 (b k) (γ k)) :=
                Finset.sum_comm
            _ = ∑ b : ModeComplIdx d j, ∑ i : Fin (d j), ∑ γ : ModeComplIdx r j,
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (idx k.1) (γ k) * td.factor k.1 (b k) (γ k)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i : Fin (d j), ∑ b : ModeComplIdx d j, ∑ γ : ModeComplIdx r j,
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (idx k.1) (γ k) * td.factor k.1 (b k) (γ k)) :=
                Finset.sum_comm
            _ = ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
                  Y (joinIdx j i b) * (PjPerp (idx j) i *
                    ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 * (td.factor k.1)ᵀ) (idx k.1) (b k)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.mul_sum, mul_assoc]
                congr 2
                rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (αk : Fin (r k.1)) =>
                  td.factor k.1 (idx k.1) αk * td.factor k.1 (b k) αk)).symm]
                refine Finset.prod_congr rfl fun k _ => ?_
                simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hrhs, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx' => ?_
        have hinv : joinIdx j (idx' j) (fun k => idx' k.1) = idx' := (splitIdxEquiv j).left_inv idx'
        simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, hinv]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Finset.mem_singleton, ↓reduceIte, PjPerp]
        congr 1
        refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
      rw [hpt, hN0]; simp
    · -- Case |B| ≥ 2: pick ℓ ∈ B with ℓ ≠ j
      obtain ⟨ℓ, hℓB, hℓj⟩ : ∃ ℓ ∈ B, ℓ ≠ j := by
        by_contra h; push_neg at h
        apply hB1
        ext k; simp only [Finset.mem_singleton]
        exact ⟨h k, fun hk => hk ▸ hjB⟩
      ext idx
      simp only [blockProj, Pi.zero_apply]
      let PjPerp : Matrix (Fin (d j)) (Fin (d j)) ℝ := 1 - td.factor j * (td.factor j)ᵀ
      let u : Fin (d j) → ℝ := fun a => PjPerp (idx j) a
      let w : ModeComplIdx d j → ℝ := fun b =>
        ∏ k : {k : Fin m // k ≠ j},
          (if k.1 ∈ B then (1 - td.factor k.1 * (td.factor k.1)ᵀ)
           else (td.factor k.1 * (td.factor k.1)ᵀ)) (idx k.1) (b k)
      have hu : (td.factor j)ᵀ.mulVec u = 0 := by
        ext α
        have hPj_orth : (td.factor j)ᵀ * PjPerp = 0 := by
          simp [PjPerp, Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal j]
        have hsym : ∀ x y, PjPerp x y = PjPerp y x := by
          intro x y
          have hs : PjPerpᵀ = PjPerp := by simp [PjPerp, Matrix.transpose_sub, Matrix.transpose_mul]
          exact congrFun (congrFun hs y) x
        have h := congrFun (congrFun hPj_orth α) (idx j)
        simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl fun i _ => by rw [hsym (idx j) i]
      have hw : (modeUnfold j T₀).mulVec w = 0 := by
        rw [hUnfold_T0 j, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hKw : (kronCompl j td.factor)ᵀ.mulVec w = 0 := by
          ext β
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kronCompl, w, Pi.zero_apply]
          have h1 : ∀ b : ModeComplIdx d j,
              (∏ k : {k : Fin m // k ≠ j}, td.factor k.1 (b k) (β k)) *
              (∏ k : {k : Fin m // k ≠ j}, (if k.1 ∈ B then (1 - td.factor k.1 * (td.factor k.1)ᵀ)
                else (td.factor k.1 * (td.factor k.1)ᵀ)) (idx k.1) (b k)) =
              ∏ k : {k : Fin m // k ≠ j}, (td.factor k.1 (b k) (β k) *
                (if k.1 ∈ B then (1 - td.factor k.1 * (td.factor k.1)ᵀ)
                 else (td.factor k.1 * (td.factor k.1)ᵀ)) (idx k.1) (b k)) :=
            fun b => (Finset.prod_mul_distrib).symm
          simp_rw [h1]
          rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.1)) =>
            td.factor k.1 i (β k) *
              (if k.1 ∈ B then (1 - td.factor k.1 * (td.factor k.1)ᵀ)
               else (td.factor k.1 * (td.factor k.1)ᵀ)) (idx k.1) i)).symm]
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓj⟩ : {k : Fin m // k ≠ j})) ?_
          simp only [hℓB, ↓reduceIte]
          have hPℓ : (td.factor ℓ)ᵀ * (1 - td.factor ℓ * (td.factor ℓ)ᵀ) = 0 := by
            simp [Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal ℓ]
          have hsym : ∀ x y, ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ) x y =
              ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ) y x := by
            intro x y
            have hs : ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ)ᵀ =
                1 - td.factor ℓ * (td.factor ℓ)ᵀ := by simp [Matrix.transpose_sub, Matrix.transpose_mul]
            exact congrFun (congrFun hs y) x
          have h := congrFun (congrFun hPℓ (β ⟨ℓ, hℓj⟩)) (idx ℓ)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym (idx ℓ) i]
        rw [← Matrix.mulVec_mulVec, hKw, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hdot_eq : ∑ idx' : TensorIdx d, Y idx' *
          ∏ k : Fin m, (if k ∈ B then (1 - td.factor k * (td.factor k)ᵀ)
                        else (td.factor k * (td.factor k)ᵀ)) (idx k) (idx' k) =
          dotProduct u ((modeUnfold j Y).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, modeUnfold]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx' => ?_
        have hinv : joinIdx j (idx' j) (fun k => idx' k.1) = idx' := (splitIdxEquiv j).left_inv idx'
        simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, hinv, u, w]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [hjB, ↓reduceIte, PjPerp]
        have hprod : ∏ k ∈ Finset.univ.erase j,
            (if k ∈ B then (1 - td.factor k * (td.factor k)ᵀ)
             else (td.factor k * (td.factor k)ᵀ)) (idx k) (idx' k) =
            ∏ k : {k : Fin m // k ≠ j},
            (if k.1 ∈ B then (1 - td.factor k.1 * (td.factor k.1)ᵀ)
             else (td.factor k.1 * (td.factor k.1)ᵀ)) (idx k.1) (idx' k.1) :=
          Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hprod]; ring
      rw [hdot_eq]
      exact hY_orth_norm j u hu w hw

/-- Key local-rank Schur-complement identity along ANY smooth curve `γ` in `M_r`:
for any normal test pair `(u, w)` at mode `j`, `uᵀ mat_j(γ(s)) w = f(s) · h(s)` on a neighborhood
of `0`, where `f, h` are `C²` near `0` with `f(0) = 0`, `h(0) = 0`, and `f'(0), h'(0)` depend only
on `deriv γ 0`. -/
lemma smoothCurve_normal_factorization {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ)
    (j : Fin m) (u : Fin (d j) → ℝ) (hu : (td.factor j)ᵀ.mulVec u = 0)
    (w : ModeComplIdx d j → ℝ) (hw : (modeUnfold j T₀).mulVec w = 0) :
    ∃ (V : Matrix (ModeComplIdx d j) (Fin (r j)) ℝ)
      (A0inv : Matrix (Fin (r j)) (Fin (r j)) ℝ),
      dotProduct u ((modeUnfold j (deriv γ 0)).mulVec w) = 0 ∧
      dotProduct u ((modeUnfold j (deriv (deriv γ) 0)).mulVec w) =
        2 * dotProduct (((modeUnfold j (deriv γ 0) * V)ᵀ).mulVec u)
          (A0inv.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv γ 0)).mulVec w))) ∧
      (∀ γ₂ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ₂ → deriv γ₂ 0 = deriv γ 0 →
        dotProduct u ((modeUnfold j (deriv (deriv γ₂) 0)).mulVec w) =
          dotProduct u ((modeUnfold j (deriv (deriv γ) 0)).mulVec w)) := by
  -- Orthonormal basis V of the row space range (modeUnfold j T₀)ᵀ
  let M0 := modeUnfold j T₀
  let RowSp := LinearMap.range M0ᵀ.mulVecLin
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule RowSp
  -- Show finrank RowSp = r j
  have hdim_row : Module.finrank ℝ RowSp = r j := by
    have hUnfold : M0 = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    have hM0T : M0ᵀ = kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
      rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    -- Show M0ᵀ.mulVecLin is injective on range (td.factor j) and vanishes on its orthogonal complement
    have hCT_inj : Function.Injective (modeUnfold j td.core)ᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsurj : Function.Surjective (modeUnfold j td.core).mulVecLin := by
        have hfin : Module.finrank ℝ (LinearMap.range (modeUnfold j td.core).mulVecLin) =
            Module.finrank ℝ (Fin (r j) → ℝ) := by
          simpa [modeRank, matRank] using td.core_rank j
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)
      obtain ⟨z, hz⟩ := hsurj v
      have hdot : dotProduct v v = 0 := by
        calc dotProduct v v = dotProduct v ((modeUnfold j td.core).mulVec z) := by rw [← hz]; rfl
          _ = dotProduct ((modeUnfold j td.core)ᵀ.mulVec v) z := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = 0 := by change dotProduct ((modeUnfold j td.core)ᵀ.mulVecLin v) z = 0; rw [hv, zero_dotProduct]
      exact (dotProduct_self_eq_zero_iff v).mp hdot
    have hK_inj : Function.Injective (kronCompl j td.factor).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h := congrArg (kronCompl j td.factor)ᵀ.mulVec hv
      change (kronCompl j td.factor)ᵀ.mulVec ((kronCompl j td.factor).mulVec v) = _ at h
      rw [Matrix.mulVec_mulVec, kronCompl_transpose_mul_self j td.factor td.orthonormal,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have hUT_surj : Function.Surjective (td.factor j)ᵀ.mulVecLin := by
      intro v
      refine ⟨(td.factor j).mulVec v, ?_⟩
      change (td.factor j)ᵀ.mulVec ((td.factor j).mulVec v) = v
      rw [Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
    have hrange : RowSp = LinearMap.range (kronCompl j td.factor * (modeUnfold j td.core)ᵀ).mulVecLin := by
      simp only [RowSp, hM0T, Matrix.mulVecLin_mul, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr hUT_surj, Submodule.map_top]
    rw [hrange, Matrix.mulVecLin_mul]
    have hinj : Function.Injective ((kronCompl j td.factor).mulVecLin.comp (modeUnfold j td.core)ᵀ.mulVecLin) :=
      hK_inj.comp hCT_inj
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  let V : Matrix (ModeComplIdx d j) (Fin (r j)) ℝ := fun b α => e (finCongr hdim_row.symm α) b
  have hVT_V : Vᵀ * V = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.one_apply]
    simpa [dotProduct, Equiv.apply_eq_iff_eq] using he_orth (finCongr hdim_row.symm α) (finCongr hdim_row.symm β)
  -- Show A0 := U_jᵀ * M0 * V is invertible
  let A0 : Matrix (Fin (r j)) (Fin (r j)) ℝ := (td.factor j)ᵀ * M0 * V
  have hA0_inj : Function.Injective A0.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hUnfold : M0 = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    -- U_jᵀ M0 (V c) = 0 => M0 (V c) = U_j (U_jᵀ M0 (V c)) = 0
    have hM0Vc : M0.mulVec (V.mulVec c) = 0 := by
      have hproj : td.factor j * (td.factor j)ᵀ * M0 = M0 := by
        rw [hUnfold, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (td.factor j)ᵀ (td.factor j),
          td.orthonormal j, Matrix.one_mul, ← Matrix.mul_assoc]
      calc M0.mulVec (V.mulVec c)
          = (td.factor j * (td.factor j)ᵀ * M0).mulVec (V.mulVec c) := by rw [hproj]
        _ = (td.factor j).mulVec (A0.mulVec c) := by
            simp only [A0, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by change (td.factor j).mulVec (A0.mulVecLin c) = 0; rw [hc, Matrix.mulVec_zero]
    -- V c ∈ RowSp = range M0ᵀ, so V c = M0ᵀ z for some z
    have hVc_mem : V.mulVec c ∈ RowSp := by
      have hlin : V.mulVec c = ∑ α : Fin (r j), c α • e (finCongr hdim_row.symm α) := by
        ext b; simp [Matrix.mulVec, dotProduct, V, mul_comm]
      rw [hlin]
      exact Submodule.sum_mem RowSp fun α _ => Submodule.smul_mem RowSp _ (he_mem _)
    rcases hVc_mem with ⟨z, hz⟩
    have hVc0 : V.mulVec c = 0 := by
      have hdot : dotProduct (V.mulVec c) (V.mulVec c) = 0 := by
        calc dotProduct (V.mulVec c) (V.mulVec c)
            = dotProduct (M0ᵀ.mulVec z) (V.mulVec c) := by rw [← hz]; rfl
          _ = dotProduct z (M0.mulVec (V.mulVec c)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.transpose_transpose, dotProduct_comm]
          _ = 0 := by rw [hM0Vc, dotProduct_zero]
      exact (dotProduct_self_eq_zero_iff _).mp hdot
    have h := congrArg Vᵀ.mulVec hVc0
    rw [Matrix.mulVec_mulVec, hVT_V, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hA0_det : IsUnit A0.det := by
    have hbij : Function.Bijective A0.mulVecLin :=
      ⟨hA0_inj, LinearMap.injective_iff_surjective.mp hA0_inj⟩
    let B := LinearMap.toMatrix' (LinearEquiv.ofBijective A0.mulVecLin hbij).symm.toLinearMap
    have hBA0 : B * A0 = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : Matrix.toLin' B = (LinearEquiv.ofBijective A0.mulVecLin hbij).symm.toLinearMap :=
        Matrix.toLin'_toMatrix' _
      rw [h1]
      exact (LinearEquiv.ofBijective A0.mulVecLin hbij).symm_apply_apply v
    have hdet := congrArg Matrix.det hBA0
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact IsUnit.of_mul_eq_one_right B.det hdet
  -- Reusable core lemma for ANY smooth curve η in M_r at T₀ using the FIXED (V, A0⁻¹)
  have hcurve : ∀ η : ℝ → Tensor d, IsSmoothCurveIn r T₀ η →
      dotProduct u ((modeUnfold j (deriv η 0)).mulVec w) = 0 ∧
      dotProduct u ((modeUnfold j (deriv (deriv η) 0)).mulVec w) =
        2 * dotProduct (((modeUnfold j (deriv η 0) * V)ᵀ).mulVec u)
          (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w))) := by
    intro η ⟨hη_smooth, hη0, hη_mem⟩
    let M : ℝ → Matrix (Fin (d j)) (ModeComplIdx d j) ℝ := fun s => modeUnfold j (η s)
    let A : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℝ := fun s => (td.factor j)ᵀ * M s * V
    have hA_zero : A 0 = A0 := by simp [A, M, M0, hη0, A0]
    have hM_smooth : ∀ a b, ContDiff ℝ ⊤ (fun s => M s a b) := fun a b =>
      (contDiff_pi.mp hη_smooth) (joinIdx j a b)
    have hA_smooth : ∀ α β, ContDiff ℝ ⊤ (fun s => A s α β) := by
      intro α β
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
      refine ContDiff.sum fun b _ => ContDiff.mul ?_ contDiff_const
      refine ContDiff.sum fun a _ => ContDiff.mul contDiff_const (hM_smooth a b)
    have hdet_smooth : ContDiff ℝ ⊤ (fun s => (A s).det) := by
      have hEq : (fun s => (A s).det) =
          fun s => ∑ σ : Equiv.Perm (Fin (r j)), (Equiv.Perm.sign σ : ℝ) *
            ∏ α : Fin (r j), A s (σ α) α := by
        ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hEq]
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_finset_prod' Finset.univ fun α _ => hA_smooth (σ α) α)
    have hdet_ne : ∀ᶠ s in 𝓝 (0 : ℝ), (A s).det ≠ 0 :=
      hdet_smooth.continuous.continuousAt.eventually_ne (by rw [hA_zero]; exact hA0_det.ne_zero)
    -- Define f(s) = ((M s * V)ᵀ *ᵥ u) and h(s) = ((A s)⁻¹ *ᵥ (U_jᵀ *ᵥ (M s *ᵥ w)))
    let f : Fin (r j) → ℝ → ℝ := fun α s => ((M s * V)ᵀ.mulVec u) α
    let h : Fin (r j) → ℝ → ℝ := fun α s => ((A s)⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((M s).mulVec w))) α
    have hf_smooth : ∀ α, ContDiffAt ℝ 2 (f α) 0 := by
      intro α
      have hfull : ContDiff ℝ ⊤ (f α) := by
        simp only [f, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
        refine ContDiff.sum fun a _ => ContDiff.mul ?_ contDiff_const
        exact ContDiff.sum fun b _ => (hM_smooth a b).mul contDiff_const
      exact hfull.contDiffAt.of_le (by norm_num)
    have hinv_smooth : ∀ α β, ContDiffAt ℝ 2 (fun s => (A s)⁻¹ α β) 0 := by
      intro α β
      have hadj_smooth : ContDiff ℝ ⊤ (fun s => (A s).adjugate α β) := by
        have hEq : (fun s => (A s).adjugate α β) =
            fun s => (Matrix.updateRow (A s) β (Pi.single α 1)).det := by
          ext s; exact Matrix.adjugate_apply (A s) α β
        rw [hEq]
        have hEq2 : (fun s => (Matrix.updateRow (A s) β (Pi.single α 1)).det) =
            fun s => ∑ σ : Equiv.Perm (Fin (r j)), (Equiv.Perm.sign σ : ℝ) *
              ∏ γ : Fin (r j), Matrix.updateRow (A s) β (Pi.single α 1) (σ γ) γ := by
          ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [hEq2]
        refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod' Finset.univ fun γ _ => ?_)
        by_cases hγ : σ γ = β
        · simp [Matrix.updateRow_apply, hγ]; exact contDiff_const
        · simp [Matrix.updateRow_apply, hγ]; exact hA_smooth (σ γ) γ
      have hdet_inv : ContDiffAt ℝ 2 (fun s => ((A s).det)⁻¹) 0 :=
        (hdet_smooth.contDiffAt.of_le (by norm_num)).inv (by rw [hA_zero]; exact hA0_det.ne_zero)
      have hprod := hdet_inv.mul (hadj_smooth.contDiffAt.of_le (by norm_num))
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [hdet_ne] with s hs
      simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hs),
        Matrix.smul_apply, smul_eq_mul]
    have hh_smooth : ∀ α, ContDiffAt ℝ 2 (h α) 0 := by
      intro α
      simp only [h, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine ContDiffAt.sum fun β _ => (hinv_smooth α β).mul ?_
      refine ContDiffAt.sum fun a _ => contDiffAt_const.mul ?_
      exact ContDiffAt.sum fun b _ => ((hM_smooth a b).contDiffAt.of_le (by norm_num)).mul contDiffAt_const
    -- Show f α 0 = 0 and h α 0 = 0
    have hf0 : ∀ α, f α 0 = 0 := by
      intro α
      simp only [f, M, hη0]
      have hUnfold : modeUnfold j T₀ = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
        have h := congrArg (modeUnfold j) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
      have hvec : ((modeUnfold j T₀ * V)ᵀ.mulVec u) = 0 := by
        rw [hUnfold, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
          hu, Matrix.mulVec_zero]
      exact congrFun hvec α
    have hh0 : ∀ α, h α 0 = 0 := by
      intro α
      simp only [h, M, hη0, hw, Matrix.mulVec_zero, Pi.zero_apply]
    -- Show scalar identity u · (M s *ᵥ w) = ∑ α, f α s * h α s near 0
    have hscalar_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        dotProduct u ((M s).mulVec w) = ∑ α : Fin (r j), f α s * h α s := by
      filter_upwards [hη_mem, hdet_ne] with s hs_mem hs_det
      have hAs_unit : IsUnit (A s).det := isUnit_iff_ne_zero.mpr hs_det
      let φ : (Fin (r j) → ℝ) →ₗ[ℝ] (Fin (d j) → ℝ) := (M s * V).mulVecLin
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have h1 : (A s).mulVec c = 0 := by
          have : (td.factor j)ᵀ.mulVec ((M s * V).mulVec c) = 0 := by
            change (td.factor j)ᵀ.mulVec (φ c) = 0; rw [hc, Matrix.mulVec_zero]
          simpa [A, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
        have h2 := congrArg (A s)⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAs_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h2
        exact h2
      have hrange_le : LinearMap.range φ ≤ LinearMap.range (M s).mulVecLin := by
        simp only [φ, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      have hrange_eq : LinearMap.range φ = LinearMap.range (M s).mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq hrange_le ?_
        rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]
        exact (hs_mem j).symm
      have hw_mem : (M s).mulVec w ∈ LinearMap.range φ := by
        rw [hrange_eq]; exact ⟨w, rfl⟩
      rcases hw_mem with ⟨c, hc⟩
      have hc_eq : c = fun α => h α s := by
        have h1 : (A s).mulVec c = (td.factor j)ᵀ.mulVec ((M s).mulVec w) := by
          have := congrArg (td.factor j)ᵀ.mulVec hc
          simpa [φ, A, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
        have h2 := congrArg (A s)⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAs_unit, Matrix.one_mulVec] at h2
        exact h2
      calc dotProduct u ((M s).mulVec w)
          = dotProduct u ((M s * V).mulVec c) := by rw [← hc]; rfl
        _ = dotProduct ((M s * V)ᵀ.mulVec u) c := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ α : Fin (r j), f α s * h α s := by rw [hc_eq]; rfl
    -- Derivative of componentwise functions of η
    have hη_diff : ∀ s, DifferentiableAt ℝ η s := fun s => hη_smooth.differentiable (by simp) s
    have hη_deriv_coord : ∀ idx, HasDerivAt (fun s => η s idx) (deriv η 0 idx) 0 := fun idx =>
      (hasDerivAt_pi'.mp (hη_diff 0).hasDerivAt) idx
    have hd_smooth : ContDiff ℝ ⊤ (deriv η) := contDiff_deriv' (n := ⊤) (by simpa using hη_smooth)
    -- Left-hand side first and second derivatives
    let L : ℝ → ℝ := fun s => dotProduct u ((M s).mulVec w)
    have hL_deriv_all : ∀ s, HasDerivAt L (dotProduct u ((modeUnfold j (deriv η s)).mulVec w)) s := by
      intro s
      simp only [L, dotProduct, Matrix.mulVec, modeUnfold]
      refine hasDerivAt_finset_sum' Finset.univ fun a _ => hasDerivAt_const_mul' (u a) ?_
      refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
      have hd := (hasDerivAt_pi'.mp (hη_diff s).hasDerivAt) (joinIdx j a b)
      simpa [mul_comm] using hasDerivAt_const_mul' (w b) hd
    have hL_dderiv : HasDerivAt (deriv L) (dotProduct u ((modeUnfold j (deriv (deriv η) 0)).mulVec w)) 0 := by
      have hderiv_eq : deriv L = fun s => dotProduct u ((modeUnfold j (deriv η s)).mulVec w) := by
        ext s; exact (hL_deriv_all s).deriv
      rw [hderiv_eq]
      simp only [dotProduct, Matrix.mulVec, modeUnfold]
      refine hasDerivAt_finset_sum' Finset.univ fun a _ => hasDerivAt_const_mul' (u a) ?_
      refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
      have hd2 := (hasDerivAt_pi'.mp (hd_smooth.differentiable (by simp) 0).hasDerivAt) (joinIdx j a b)
      simpa [mul_comm] using hasDerivAt_const_mul' (w b) hd2
    -- First derivative of RHS at 0 is 0
    have hR_deriv0 : HasDerivAt (fun s => ∑ α : Fin (r j), f α s * h α s) 0 0 := by
      have hsum := hasDerivAt_finset_sum' Finset.univ fun α _ =>
        hasDerivAt_mul' ((hf_smooth α).differentiableAt (by norm_num)).hasDerivAt
          ((hh_smooth α).differentiableAt (by norm_num)).hasDerivAt
      simpa [hf0, hh0] using hsum
    have hfirst : dotProduct u ((modeUnfold j (deriv η 0)).mulVec w) = 0 :=
      (hL_deriv_all 0).unique (hR_deriv0.congr_of_eventuallyEq hscalar_ev)
    -- Compute deriv (f α) 0 and deriv (h α) 0
    have hdf0 : ∀ α, deriv (f α) 0 = ((modeUnfold j (deriv η 0) * V)ᵀ.mulVec u) α := by
      intro α
      have hd : HasDerivAt (f α) (((modeUnfold j (deriv η 0) * V)ᵀ.mulVec u) α) 0 := by
        simp only [f, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, M, modeUnfold]
        refine hasDerivAt_finset_sum' Finset.univ fun a _ => ?_
        have h1 : HasDerivAt (fun s => ∑ b, η s (joinIdx j a b) * V b α)
            (∑ b, deriv η 0 (joinIdx j a b) * V b α) 0 :=
          hasDerivAt_finset_sum' Finset.univ fun b _ => by
            simpa [mul_comm] using hasDerivAt_const_mul' (V b α) (hη_deriv_coord (joinIdx j a b))
        simpa [mul_comm] using hasDerivAt_const_mul' (u a) h1
      exact hd.deriv
    have hdh0 : ∀ α, deriv (h α) 0 =
        (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w))) α := by
      intro α
      let q : Fin (r j) → ℝ → ℝ := fun β s => ((td.factor j)ᵀ.mulVec ((M s).mulVec w)) β
      have hq0 : ∀ β, q β 0 = 0 := fun β => by simp only [q, M, hη0, hw, Matrix.mulVec_zero, Pi.zero_apply]
      have hq_deriv : ∀ β, HasDerivAt (q β)
          (((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)) β) 0 := by
        intro β
        simp only [q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, modeUnfold]
        refine hasDerivAt_finset_sum' Finset.univ fun a _ => hasDerivAt_const_mul' (td.factor j a β) ?_
        refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
        simpa [mul_comm] using hasDerivAt_const_mul' (w b) (hη_deriv_coord (joinIdx j a b))
      have hd : HasDerivAt (h α)
          (∑ β, (A0⁻¹ α β) * ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)) β) 0 := by
        have hsum := hasDerivAt_finset_sum' Finset.univ fun β _ =>
          hasDerivAt_mul' ((hinv_smooth α β).differentiableAt (by norm_num)).hasDerivAt (hq_deriv β)
        convert hsum using 1
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hq0 β, mul_zero, zero_add, hA_zero]
      exact hd.deriv
    -- Second derivative of RHS at 0
    have hR_dderiv0 : HasDerivAt (deriv (fun s => ∑ α : Fin (r j), f α s * h α s))
        (2 * dotProduct (((modeUnfold j (deriv η 0) * V)ᵀ).mulVec u)
          (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)))) 0 := by
      have hderiv_sum_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
          deriv (fun s => ∑ α : Fin (r j), f α s * h α s) t =
          ∑ α : Fin (r j), deriv (fun s => f α s * h α s) t := by
        have hdiff_all : ∀ α : Fin (r j), ∀ᶠ t in 𝓝 (0 : ℝ),
            DifferentiableAt ℝ (fun s => f α s * h α s) t := by
          intro α
          have h1 := ((hf_smooth α).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
          have h2 := ((hh_smooth α).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
          filter_upwards [h1, h2] with t ht1 ht2
          exact (hasDerivAt_mul' (ht1.differentiableAt (by norm_num)).hasDerivAt
            (ht2.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
        have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ α : Fin (r j),
            DifferentiableAt ℝ (fun s => f α s * h α s) t :=
          eventually_all.mpr hdiff_all
        filter_upwards [hall] with t ht
        exact (hasDerivAt_finset_sum' Finset.univ fun α _ => (ht α).hasDerivAt).deriv
      have h2 := hasDerivAt_finset_sum' Finset.univ fun α _ =>
        hasDerivAt_deriv_mul_of_zero (hf_smooth α) (hh_smooth α) (hf0 α) (hh0 α)
      have h2' := h2.congr_of_eventuallyEq hderiv_sum_ev
      convert h2' using 1
      simp only [dotProduct, Finset.mul_sum, hdf0, hdh0]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hscalar_eq : L =ᶠ[𝓝 0] (fun s => ∑ α : Fin (r j), f α s * h α s) := hscalar_ev
    have hderiv_LR_ev : deriv L =ᶠ[𝓝 0] deriv (fun s => ∑ α : Fin (r j), f α s * h α s) :=
      Filter.EventuallyEq.deriv hscalar_eq
    have hsecond := hL_dderiv.unique (hR_dderiv0.congr_of_eventuallyEq hderiv_LR_ev)
    exact ⟨hfirst, hsecond⟩
  obtain ⟨h1, h2⟩ := hcurve γ hγ
  refine ⟨V, A0⁻¹, h1, h2, fun γ₂ hγ₂ hderiv_eq => ?_⟩
  rw [(hcurve γ₂ hγ₂).2, h2, hderiv_eq]

/-- **Exact equivalence of the geometric tangent space of `M_r` and the explicit Tucker tangent
subspace `tuckerTangentSubspace td`.** -/
theorem geometricTangentSet_eq_tuckerTangentSubspace {r : Fin m → ℕ} (hm : 0 < m)
    (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀) :
    geometricTangentSet r T₀ = (tuckerTangentSubspace td : Set (Tensor d)) := by
  ext V
  constructor
  · rintro ⟨γ, hγ, hV⟩
    have hVd : deriv γ 0 = V := hV.deriv
    rw [SetLike.mem_coe, ← hVd]
    refine mem_tuckerTangentSubspace_of_normal_orth td (deriv γ 0) fun j u hu w hw => ?_
    exact (smoothCurve_normal_factorization td hγ j u hu w hw).choose_spec.choose_spec.1
  · rintro ⟨g, rfl⟩
    exact ⟨polyCurve td g, polyCurve_isSmoothCurveIn hm hr hT₀ td g, polyCurve_hasDerivAt td g⟩

/-- Canonical tangent space `T_{T₀} M_r` as a linear subspace of `Tensor d`
(independent of the choice of Tucker decomposition; equal to `geometricTangentSet r T₀`). -/
noncomputable def tangentSpace (r : Fin m → ℕ) (T₀ : Tensor d) : Submodule ℝ (Tensor d) :=
  Submodule.span ℝ (geometricTangentSet r T₀)

theorem tangentSpace_eq_tuckerTangentSubspace {r : Fin m → ℕ} (hm : 0 < m)
    (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀) :
    tangentSpace r T₀ = tuckerTangentSubspace td := by
  rw [tangentSpace, geometricTangentSet_eq_tuckerTangentSubspace hm hr hT₀ td, Submodule.span_eq]

theorem mem_tangentSpace_iff_geometric {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (V : Tensor d) :
    V ∈ tangentSpace r T₀ ↔ V ∈ geometricTangentSet r T₀ := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td,
    geometricTangentSet_eq_tuckerTangentSubspace hm hr hT₀ td]
  rfl

/-- Canonical orthogonal projector `P_{T₀} : Tensor d → T_{T₀} M_r` under the Frobenius metric. -/
noncomputable def projTangent (r : Fin m → ℕ) (T₀ : Tensor d) (X : Tensor d) : Tensor d :=
  projSubspace (tangentSpace r T₀) X

/-- Canonical normal projector `P_{T₀}^⊥(X) := X - P_{T₀}(X)`. -/
noncomputable def projNormal (r : Fin m → ℕ) (T₀ : Tensor d) (X : Tensor d) : Tensor d :=
  X - projTangent r T₀ X

/-! ### Closed-Form General-Rank Second Fundamental Form `II_{T₀}`, Minimality, and Curvature Bounds -/

/-- Row-wise orthogonal projection onto `ker(C_{(j)})` for the purely general-rank core-factor
normal blocks `H_{j}` (corresponding to right-multiplication by `Q_j^⊥ = I - C_{(j)}^+ C_{(j)}`). -/
noncomputable def projRowsKer {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    Matrix (Fin (d j)) (ModeComplIdx r j) ℝ :=
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  fun a => Classical.choose (exists_unique_orthProj K (fun β => M a β))

lemma projRowsKer_mem_ker {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) (a : Fin (d j)) :
    (modeUnfold j td.core).mulVec (projRowsKer td j M a) = 0 :=
  (Classical.choose_spec (exists_unique_orthProj
    (LinearMap.ker (modeUnfold j td.core).mulVecLin) (fun β => M a β))).1.1

lemma projRowsKer_sub_orth {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) (a : Fin (d j))
    (q : ModeComplIdx r j → ℝ) (hq : (modeUnfold j td.core).mulVec q = 0) :
    dotProduct ((fun β => M a β) - projRowsKer td j M a) q = 0 :=
  (Classical.choose_spec (exists_unique_orthProj
    (LinearMap.ker (modeUnfold j td.core).mulVecLin) (fun β => M a β))).1.2 q hq

lemma projRowsKer_norm_le {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    matFrobSq (projRowsKer td j M) ≤ matFrobSq M := by
  simp only [matFrobSq]
  refine Finset.sum_le_sum fun a _ => ?_
  set r_a : ModeComplIdx r j → ℝ := fun β => M a β
  set p_a : ModeComplIdx r j → ℝ := projRowsKer td j M a
  have horth : dotProduct (r_a - p_a) p_a = 0 :=
    projRowsKer_sub_orth td j M a p_a (projRowsKer_mem_ker td j M a)
  have hpyth : dotProduct r_a r_a = dotProduct (r_a - p_a) (r_a - p_a) + dotProduct p_a p_a := by
    have hsplit : r_a = (r_a - p_a) + p_a := by abel
    conv_lhs => rw [hsplit]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm p_a (r_a - p_a), horth]
    ring
  have hnn := dotProduct_self_nonneg (r_a - p_a)
  have hle : dotProduct p_a p_a ≤ dotProduct r_a r_a := by linarith
  simpa [dotProduct, sq, p_a, r_a] using hle

lemma projRowsKer_add {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M₁ M₂ : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    projRowsKer td j (M₁ + M₂) = projRowsKer td j M₁ + projRowsKer td j M₂ := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun γ => (M₁ + M₂) a γ))).2
    (projRowsKer td j M₁ a + projRowsKer td j M₂ a)
  have hmem : projRowsKer td j M₁ a + projRowsKer td j M₂ a ∈ K :=
    K.add_mem (projRowsKer_mem_ker td j M₁ a) (projRowsKer_mem_ker td j M₂ a)
  have horth : ∀ q ∈ K, dotProduct ((fun γ => (M₁ + M₂) a γ) -
      (projRowsKer td j M₁ a + projRowsKer td j M₂ a)) q = 0 := by
    intro q hq
    have hsub : (fun γ => (M₁ + M₂) a γ) - (projRowsKer td j M₁ a + projRowsKer td j M₂ a) =
        ((fun γ => M₁ a γ) - projRowsKer td j M₁ a) +
        ((fun γ => M₂ a γ) - projRowsKer td j M₂ a) := by ext γ; simp; ring
    rw [hsub, add_dotProduct, projRowsKer_sub_orth td j M₁ a q hq,
      projRowsKer_sub_orth td j M₂ a q hq, add_zero]
  exact congrFun (huniq ⟨hmem, horth⟩).symm β

lemma projRowsKer_smul {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (c : ℝ) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    projRowsKer td j (c • M) = c • projRowsKer td j M := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun γ => (c • M) a γ))).2
    (c • projRowsKer td j M a)
  have hmem : c • projRowsKer td j M a ∈ K := K.smul_mem c (projRowsKer_mem_ker td j M a)
  have horth : ∀ q ∈ K, dotProduct ((fun γ => (c • M) a γ) - c • projRowsKer td j M a) q = 0 := by
    intro q hq
    have hsub : (fun γ => (c • M) a γ) - c • projRowsKer td j M a =
        c • ((fun γ => M a γ) - projRowsKer td j M a) := by ext γ; simp; ring
    rw [hsub, smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
  exact congrFun (huniq ⟨hmem, horth⟩).symm β

lemma projRowsKer_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) (j : Fin m) :
    projRowsKer td j 0 = 0 := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun _ => (0 : ℝ)))).2 0
    ⟨K.zero_mem, fun q _ => by simp⟩
  exact congrFun huniq.symm β

/-- Exact closed-form general-rank second fundamental form in gauge coordinates:
`II_{T₀}(V, W) = ∑_j mat_j⁻¹((W_U_j V_C_(j) + V_U_j W_C_(j)) Q_j^⊥) ×_{k≠j} U_k`
`               + ∑_{j ≠ ℓ} C ×_j V_U_j ×_ℓ W_U_ℓ ×_{k≠j,ℓ} U_k`. -/
noncomputable def secondFundFormCorePart {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) (j : Fin m) : Tensor d :=
  modeFold j (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
    g₁.dFactor j * modeUnfold j g₂.dCore) * (kronCompl j td.factor)ᵀ)

noncomputable def secondFundFormFactorPart {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) (j ℓ : Fin m) : Tensor d :=
  tuckerProd td.core (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ))

noncomputable def secondFundFormGauge {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) : Tensor d :=
  (∑ j : Fin m, secondFundFormCorePart td g₁ g₂ j) +
  (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ)

lemma secondFundFormGauge_symm {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    secondFundFormGauge td g₁ g₂ = secondFundFormGauge td g₂ g₁ := by
  simp only [secondFundFormGauge]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, add_comm]
  · -- Swap indices (j, ℓ) ↔ (ℓ, j) in the off-diagonal sum
    have hswap : ∀ j ℓ : Fin m, j ≠ ℓ →
        secondFundFormFactorPart td g₁ g₂ j ℓ = secondFundFormFactorPart td g₂ g₁ ℓ j := by
      intro j ℓ hjℓ
      simp only [secondFundFormFactorPart]
      congr 1
      exact Function.update_comm hjℓ _ _ td.factor
    calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ
        = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ ≠ j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]; congr 1; ext ℓ; simp
      _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ ≠ j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
          Finset.sum_comm
      _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.erase ℓ, secondFundFormFactorPart td g₂ g₁ ℓ j := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_filter]
          have hf : Finset.filter (fun j : Fin m => ℓ ≠ j) Finset.univ = Finset.univ.erase ℓ := by
            ext j; simp [ne_comm]
          rw [hf]
          refine Finset.sum_congr rfl fun j hj => hswap j ℓ (Finset.mem_erase.mp hj).1

/-- Every `secondFundFormCorePart` lies in `H_{j}` and hence is orthogonal to `tuckerTangentSubspace td`. -/
lemma secondFundFormCorePart_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g : TangentGauge td) (j : Fin m) :
    frobInner (secondFundFormCorePart td g₁ g₂ j) (gaugeToTangent td g) = 0 := by
  let A := projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore)
  -- First note U_jᵀ * A = 0 since every row of g₂.dFactor j * ... lies in ker U_jᵀ?
  -- Carefully: columns of (g₂.dFactor j * M + g₁.dFactor j * N) lie in (im U_j)⊥, i.e. U_jᵀ * M = 0.
  -- Because projRowsKer acts ROW-WISE (linearly across rows: it commutes with left multiplication by U_jᵀ!),
  -- U_jᵀ * A = 0! Let's prove this directly in 6 lines!
  have hUA : (td.factor j)ᵀ * A = 0 := by
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    have hUM : (td.factor j)ᵀ * M = 0 := by
      simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul, add_zero]
    ext α β
    -- Show row α of (U_jᵀ * A) is the projection onto ker C_{(j)} of row α of (U_jᵀ * M) = 0!
    let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
    let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * A) α γ
    have hrowA_mem : rowA ∈ K := by
      have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
        ext γ; simp [rowA, A, M, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hlin]
      exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
    have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
      intro q hq
      have h0M : (fun γ => ((td.factor j)ᵀ * M) α γ) = 0 := by ext γ; simp [hUM]
      have hsub : (0 - rowA) = ∑ a : Fin (d j), td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
        ext γ
        have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
          have := congrFun (congrFun hUM α) γ; simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        simp only [Pi.sub_apply, Pi.zero_apply, rowA, A, M, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
      rw [hsub, sum_dotProduct]
      exact Finset.sum_eq_zero fun a _ => by
        rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
    have h0 := hrowA_orth rowA hrowA_mem
    have hdot0 : dotProduct rowA rowA = 0 := by simpa [sub_eq_add_neg, neg_dotProduct] using h0
    exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
  -- Now compute frobInner (modeFold j (A * (kronCompl j U)ᵀ)) (gaugeToTangent td g)
  rw [frobInner_eq_modeUnfold j, secondFundFormCorePart, modeUnfold_modeFold]
  have hsum_unfold : modeUnfold j (gaugeToTangent td g) =
      modeUnfold j (tuckerProd g.dCore td.factor) +
        ∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) := by
    ext a b; simp [gaugeToTangent, modeUnfold, Matrix.sum_apply]
  rw [hsum_unfold]
  -- Helper: ⟨A * Kᵀ, X * Y * K'ᵀ⟩ = 0 if Aᵀ * X = 0
  have hmat_inner : ∀ (B : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ),
      (∑ a, ∑ b, (A * (kronCompl j td.factor)ᵀ) a b * B a b) =
        ∑ a, ∑ β, A a β * (B * kronCompl j td.factor) a β := by
    intro B
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hmat_inner]
  simp only [Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hcore0 : ∑ a, ∑ β, A a β * (modeUnfold j (tuckerProd g.dCore td.factor) * kronCompl j td.factor) a β = 0 := by
    rw [modeUnfold_tuckerProd, Matrix.mul_assoc, Matrix.mul_assoc,
      kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one]
    simp only [Matrix.mul_apply]
    have hEq : ∑ a, ∑ β, A a β * ∑ α, td.factor j a α * modeUnfold j g.dCore α β =
        ∑ α, ∑ β, ((td.factor j)ᵀ * A) α β * modeUnfold j g.dCore α β := by
      calc ∑ a, ∑ β, A a β * ∑ α, td.factor j a α * modeUnfold j g.dCore α β
          = ∑ a, ∑ β, ∑ α, td.factor j a α * A a β * modeUnfold j g.dCore α β := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ a, ∑ α, ∑ β, td.factor j a α * A a β * modeUnfold j g.dCore α β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ β, td.factor j a α * A a β * modeUnfold j g.dCore α β := Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ a, td.factor j a α * A a β * modeUnfold j g.dCore α β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ β, ((td.factor j)ᵀ * A) α β * modeUnfold j g.dCore α β := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hEq, hUA]; simp
  have hfac0 : ∑ a, ∑ β, A a β *
      ((∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))) *
        kronCompl j td.factor) a β = 0 := by
    have hdist : (∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))) *
        kronCompl j td.factor =
        ∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor := by
      ext a β
      simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hdist]
    have hsw : ∀ a, ∑ β, A a β *
        (∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor) a β =
        ∑ ℓ : Fin m, ∑ β, A a β *
        (modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor) a β := by
      intro a
      simp_rw [Matrix.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [modeUnfold_tuckerProd]
    by_cases hℓj : ℓ = j
    · subst hℓj
      have hk : kronCompl ℓ (Function.update td.factor ℓ (g.dFactor ℓ)) = kronCompl ℓ td.factor := by
        ext b γ; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
      rw [Function.update_self, hk, Matrix.mul_assoc, Matrix.mul_assoc,
        kronCompl_transpose_mul_self ℓ td.factor td.orthonormal, Matrix.mul_one]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hker := projRowsKer_mem_ker td ℓ (g₂.dFactor ℓ * modeUnfold ℓ g₁.dCore +
        g₁.dFactor ℓ * modeUnfold ℓ g₂.dCore) a
      have hsum_row : ∑ β, A a β * (g.dFactor ℓ * modeUnfold ℓ td.core) a β =
          ∑ α, g.dFactor ℓ a α * ((modeUnfold ℓ td.core).mulVec (A a) α) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hsum_row]
      exact Finset.sum_eq_zero fun α _ => by
        have h0 : (modeUnfold ℓ td.core).mulVec (A a) α = 0 := congrFun hker α
        simp [h0]
    · have hk0 : (kronCompl j (Function.update td.factor ℓ (g.dFactor ℓ)))ᵀ * kronCompl j td.factor = 0 := by
        rw [kronCompl_mul_transpose]
        ext γ β
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓj⟩ : {k : Fin m // k ≠ j})) ?_
        rw [Function.update_self]
        have hT : (g.dFactor ℓ)ᵀ * td.factor ℓ = 0 := by
          have h := congrArg Matrix.transpose (g.orth ℓ)
          simpa [Matrix.transpose_mul] using h
        exact congrFun (congrFun hT (γ ⟨ℓ, hℓj⟩)) (β ⟨ℓ, hℓj⟩)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hk0, Matrix.mul_zero, Matrix.mul_zero]
      simp
  rw [hcore0, hfac0, add_zero]

/-- Every `secondFundFormFactorPart` (`j ≠ ℓ`) lies in `E_{j, ℓ}` and is orthogonal to `tuckerTangentSubspace td`. -/
lemma secondFundFormFactorPart_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g : TangentGauge td) {j ℓ : Fin m} (hjℓ : j ≠ ℓ) :
    frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ) (gaugeToTangent td g) = 0 := by
  rw [gaugeToTangent, frobInner_add_right, frobInner_sum_right]
  have h1 : frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ) (tuckerProd g.dCore td.factor) = 0 := by
    refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
    rw [Function.update_of_ne hjℓ, Function.update_self]
    have hT := congrArg Matrix.transpose (g₁.orth j)
    simpa [Matrix.transpose_mul] using hT
  have h2 : ∀ k : Fin m,
      frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ)
        (tuckerProd td.core (Function.update td.factor k (g.dFactor k))) = 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
      rw [Function.update_self, Function.update_of_ne hjℓ.symm]
      have hT := congrArg Matrix.transpose (g₂.orth ℓ)
      simpa [Matrix.transpose_mul] using hT
    · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
      rw [Function.update_of_ne hjℓ, Function.update_self, Function.update_of_ne (Ne.symm hkj)]
      have hT := congrArg Matrix.transpose (g₁.orth j)
      simpa [Matrix.transpose_mul] using hT
  rw [h1, Finset.sum_eq_zero fun k _ => h2 k, add_zero]

lemma secondFundFormGauge_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) {Z : Tensor d} (hZ : Z ∈ tuckerTangentSubspace td) :
    frobInner (secondFundFormGauge td g₁ g₂) Z = 0 := by
  rcases hZ with ⟨g, rfl⟩
  rw [secondFundFormGauge, frobInner_add_left, frobInner_sum_left, frobInner_sum_left]
  rw [Finset.sum_eq_zero fun j _ => secondFundFormCorePart_orth_tangent td g₁ g₂ g j, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [frobInner_sum_left]
  exact Finset.sum_eq_zero fun ℓ hℓ =>
    secondFundFormFactorPart_orth_tangent td g₁ g₂ g (Finset.mem_erase.mp hℓ).1.symm

/-- Normal projection of the second derivative of `polyCurve td g` at `0` equals
`secondFundFormGauge td g g`. -/
lemma polyCurve_normal_second_deriv {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g : TangentGauge td) :
    projNormal r T₀ (deriv (deriv (polyCurve td g)) 0) = secondFundFormGauge td g g := by
  -- Compute deriv (deriv (polyCurve td g)) 0 explicitly
  let accel : Tensor d :=
    (2 : ℝ) • (∑ j : Fin m, tuckerProd g.dCore (Function.update td.factor j (g.dFactor j))) +
    ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g g j ℓ
  have haccel : deriv (deriv (polyCurve td g)) 0 = accel := by
    -- Compute deriv (polyCurve td g) s at every s, then differentiate at s = 0
    have hderiv_s : ∀ s : ℝ, deriv (polyCurve td g) s = fun idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) := by
      intro s
      have hd : HasDerivAt (polyCurve td g) (fun idx =>
          ∑ α : TensorIdx r,
            (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
             (td.core α + s * g.dCore α) *
               ∑ j : Fin m, g.dFactor j (idx j) (α j) *
                 ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))) s := by
        rw [hasDerivAt_pi']
        intro idx
        simp only [polyCurve, tuckerProd]
        refine hasDerivAt_finset_sum' Finset.univ fun α _ => ?_
        have h1 : HasDerivAt (fun t : ℝ => td.core α + t * g.dCore α) (g.dCore α) s := by
          simpa using hasDerivAt_add' (hasDerivAt_const s (td.core α))
            (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id s))
        have h2 : HasDerivAt (fun t : ℝ => ∏ j : Fin m, (td.factor j (idx j) (α j) + t * g.dFactor j (idx j) (α j)))
            (∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) s :=
          hasDerivAt_finset_prod' Finset.univ fun j _ => by
            simpa using hasDerivAt_add' (hasDerivAt_const s (td.factor j (idx j) (α j)))
              (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id s))
        exact hasDerivAt_mul' h1 h2
      exact hd.deriv
    have hderiv_fun : deriv (polyCurve td g) = fun s idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) :=
      funext hderiv_s
    rw [hderiv_fun]
    have hd2 : HasDerivAt (fun s idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))))
        accel 0 := by
      rw [hasDerivAt_pi']
      intro idx
      have hterm : ∀ α : TensorIdx r,
          HasDerivAt (fun s : ℝ =>
            g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
            (td.core α + s * g.dCore α) *
              ∑ j : Fin m, g.dFactor j (idx j) (α j) *
                ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))
            (2 * (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
             td.core α * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
               g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
               ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) 0 := by
        intro α
        have ha1 : HasDerivAt (fun s : ℝ => g.dCore α *
            ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
            (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
          refine hasDerivAt_const_mul' (g.dCore α) ?_
          simpa using hasDerivAt_finset_prod' Finset.univ (x := (0 : ℝ))
            (f := fun j s => td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))
            (f' := fun j => g.dFactor j (idx j) (α j))
            fun j _ => by
              simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor j (idx j) (α j)))
                (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id (0 : ℝ)))
        have hb1 : HasDerivAt (fun s : ℝ => td.core α + s * g.dCore α) (g.dCore α) 0 := by
          simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.core α))
            (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id (0 : ℝ)))
        have hb2 : HasDerivAt (fun s : ℝ => ∑ j : Fin m, g.dFactor j (idx j) (α j) *
            ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))
            (∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∑ ℓ ∈ Finset.univ.erase j, g.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) 0 := by
          refine hasDerivAt_finset_sum' Finset.univ fun j _ => hasDerivAt_const_mul' _ ?_
          simpa using hasDerivAt_finset_prod' (Finset.univ.erase j) (x := (0 : ℝ))
            (f := fun k s => td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))
            (f' := fun k => g.dFactor k (idx k) (α k))
            fun k _ => by
              simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor k (idx k) (α k)))
                (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dFactor k (idx k) (α k)) (hasDerivAt_id (0 : ℝ)))
        have hsum := hasDerivAt_add' ha1 (hasDerivAt_mul' hb1 hb2)
        convert hsum using 1
        simp only [zero_mul, add_zero]
        have h2t : 2 * (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
            ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) =
            g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) +
            g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by ring
        have hfac : td.core α * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) =
            td.core α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∑ ℓ ∈ Finset.univ.erase j, g.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by ring
        rw [h2t, hfac, add_assoc]
      have htot := hasDerivAt_finset_sum' Finset.univ fun α _ => hterm α
      convert htot using 1
      simp only [accel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, tuckerProd,
        secondFundFormFactorPart]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        have hsp : ∏ k : Fin m, Function.update td.factor j (g.dFactor j) k (idx k) (α k) =
            g.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hsp]
      · trans (∑ j : Fin m, ∑ α : TensorIdx r, ∑ ℓ ∈ Finset.univ.erase j,
          td.core α * ∏ k : Fin m,
            Function.update (Function.update td.factor j (g.dFactor j)) ℓ (g.dFactor ℓ) k (idx k) (α k))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
        have hsp : ∏ k : Fin m,
            Function.update (Function.update td.factor j (g.dFactor j)) ℓ (g.dFactor ℓ) k (idx k) (α k) =
            g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
            ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hℓ,
            Function.update_of_ne hℓj.symm, Function.update_self, Function.update_self, ← mul_assoc]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkℓ : k ≠ ℓ := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj]
        rw [hsp]
    exact hd2.deriv
  rw [haccel, projNormal, projTangent, tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
  -- Show accel - secondFundFormGauge td g g ∈ tuckerTangentSubspace td and secondFundFormGauge td g g ⊥ T
  have htang_diff : accel - secondFundFormGauge td g g ∈ tuckerTangentSubspace td := by
    -- The factor-factor parts cancel identically!
    -- The remaining term is ∑ j, (2 • (dC ×_j dU_j) - secondFundFormCorePart td g g j)
    -- For each j, its rows lie in (ker C_{(j)})⊥ = range C_{(j)}ᵀ, so it equals C ×_j ddU_j with U_jᵀ ddU_j = 0!
    have hdiff_eq : accel - secondFundFormGauge td g g =
        ∑ j : Fin m, ((2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
          secondFundFormCorePart td g g j) := by
      simp only [accel, secondFundFormGauge, Finset.smul_sum]
      rw [Finset.sum_sub_distrib]; abel
    rw [hdiff_eq]
    refine Submodule.sum_mem _ fun j _ => ?_
    -- Show each j-term lies in tuckerTangentSubspace td via mem_tuckerTangentSubspace_of_normal_orth!
    let M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ :=
      (2 : ℝ) • (g.dFactor j * modeUnfold j g.dCore) -
        projRowsKer td j (g.dFactor j * modeUnfold j g.dCore + g.dFactor j * modeUnfold j g.dCore)
    have hterm_eq : (2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
        secondFundFormCorePart td g g j = modeFold j (M * (kronCompl j td.factor)ᵀ) := by
      rw [← modeFold_modeUnfold j ((2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
        secondFundFormCorePart td g g j)]
      congr 1
      have h1 : modeUnfold j ((2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
          secondFundFormCorePart td g g j) =
          (2 : ℝ) • modeUnfold j (tuckerProd g.dCore (Function.update td.factor j (g.dFactor j))) -
          modeUnfold j (secondFundFormCorePart td g g j) := rfl
      rw [h1, modeUnfold_tuckerProd, Function.update_self, secondFundFormCorePart, modeUnfold_modeFold]
      have hk : kronCompl j (Function.update td.factor j (g.dFactor j)) = kronCompl j td.factor := by
        ext b β; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
      rw [hk, Matrix.sub_mul, Matrix.smul_mul]
    rw [hterm_eq]
    -- Show modeFold j (M * (kronCompl j U)ᵀ) annihilates all normal test pairs (u, w)!
    refine mem_tuckerTangentSubspace_of_normal_orth td _ fun k u hu w hw => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [modeUnfold_modeFold]
      have hUnfold : modeUnfold k T₀ = td.factor k * modeUnfold k td.core * (kronCompl k td.factor)ᵀ := by
        have h := congrArg (modeUnfold k) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
      set q := (kronCompl k td.factor)ᵀ.mulVec w
      have hq_ker : (modeUnfold k td.core).mulVec q = 0 := by
        have h := congrArg (td.factor k)ᵀ.mulVec hw
        rw [Matrix.mulVec_zero, hUnfold, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, td.orthonormal k, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h
        exact h
      have hMq : M.mulVec q = 0 := by
        ext a
        have h2eq : (2 : ℝ) • (g.dFactor k * modeUnfold k g.dCore) =
            g.dFactor k * modeUnfold k g.dCore + g.dFactor k * modeUnfold k g.dCore := by
          ext i β; simp [two_mul]
        have horth := projRowsKer_sub_orth td k (g.dFactor k * modeUnfold k g.dCore +
          g.dFactor k * modeUnfold k g.dCore) a q hq_ker
        have hrow_eq : (fun β => M a β) =
            (fun β => (g.dFactor k * modeUnfold k g.dCore + g.dFactor k * modeUnfold k g.dCore) a β) -
            projRowsKer td k (g.dFactor k * modeUnfold k g.dCore + g.dFactor k * modeUnfold k g.dCore) a := by
          ext β; simp [M, h2eq]
        change dotProduct (fun β => M a β) q = 0
        rw [hrow_eq]
        exact horth
      rw [← Matrix.mulVec_mulVec, hMq, dotProduct_zero]
    · -- For k ≠ j, mode k of modeFold j (M * (kronCompl j U)ᵀ) has factor td.factor k, so U_kᵀ u = 0 kills it!
      simp only [dotProduct, Matrix.mulVec, modeUnfold, modeFold, Matrix.mul_apply,
        Matrix.transpose_apply, kronCompl]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hpull : ∀ a : Fin (d k),
          u a * (M (joinIdx k a b j) β *
            (∏ l : {l : Fin m // l ≠ j}, td.factor l.1 (joinIdx k a b l.1) (β l)) * w b) =
          (u a * td.factor k a (β ⟨k, hkj⟩)) *
            (w b * M (b ⟨j, Ne.symm hkj⟩) β *
              ∏ l ∈ (Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j})).attach,
                td.factor l.1.1 (b ⟨l.1.1, fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h)⟩) (β l.1)) := by
        intro a
        rw [joinIdx_ne k a b (Ne.symm hkj)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hkj⟩ : {l : Fin m // l ≠ j}))]
        simp only [joinIdx_self]
        have hprod_eq : ∏ l ∈ Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j}),
            td.factor l.1 (joinIdx k a b l.1) (β l) =
            ∏ l ∈ (Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j})).attach,
              td.factor l.1.1 (b ⟨l.1.1, fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h)⟩) (β l.1) := by
          rw [← Finset.prod_attach]
          exact Finset.prod_congr rfl fun l _ => by
            rw [joinIdx_ne k a b (fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h))]
        rw [hprod_eq]; ring
      simp_rw [hpull, ← Finset.sum_mul]
      have hu0 : ∑ a : Fin (d k), u a * td.factor k a (β ⟨k, hkj⟩) = 0 := by
        have := congrFun hu (β ⟨k, hkj⟩)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
      rw [hu0, zero_mul]
  -- Conclude using projSubspace_eq_iff!
  have hproj : projSubspace (tuckerTangentSubspace td) accel = accel - secondFundFormGauge td g g := by
    rw [projSubspace_eq_iff]
    refine ⟨htang_diff, fun Z hZ => ?_⟩
    have hsub : accel - (accel - secondFundFormGauge td g g) = secondFundFormGauge td g g := by abel
    rw [hsub]
    exact secondFundFormGauge_orth_tangent td g g hZ
  rw [hproj]; abel

/-! ### Canonical Curve-Independent Second Fundamental Form, Minimality, Ricci, and Curvature Bounds -/

/-- Curve-independent geometric characterization: for EVERY smooth curve `γ` in `M_r` with
`γ 0 = T₀` and `γ'(0) = gaugeToTangent td g`, the normal projection of its acceleration equals
`secondFundFormGauge td g g`. -/
theorem smoothCurve_normal_second_deriv {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ)
    {g : TangentGauge td} (hg : gaugeToTangent td g = deriv γ 0) :
    projNormal r T₀ (deriv (deriv γ) 0) = secondFundFormGauge td g g := by
  have hpoly := polyCurve_isSmoothCurveIn hm hr hT₀ td g
  have hpoly_d : deriv (polyCurve td g) 0 = deriv γ 0 := by
    rw [(polyCurve_hasDerivAt td g).deriv, hg]
  have hdiff_tang : deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0 ∈ tuckerTangentSubspace td := by
    refine mem_tuckerTangentSubspace_of_normal_orth td _ fun j u hu w hw => ?_
    have hsub : modeUnfold j (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) =
        modeUnfold j (deriv (deriv γ) 0) - modeUnfold j (deriv (deriv (polyCurve td g)) 0) := rfl
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub]
    have hEq := (smoothCurve_normal_factorization td hγ j u hu w hw).choose_spec.choose_spec.2.2
      (polyCurve td g) hpoly hpoly_d
    linarith
  have htang_eq := tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td
  have hproj_diff : projTangent r T₀ (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) =
      deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0 := by
    rw [projTangent, htang_eq]
    exact projSubspace_self _ hdiff_tang
  have hproj_sub : projNormal r T₀ (deriv (deriv γ) 0) -
      projNormal r T₀ (deriv (deriv (polyCurve td g)) 0) = 0 := by
    have hlin : projTangent r T₀ (deriv (deriv γ) 0) -
        projTangent r T₀ (deriv (deriv (polyCurve td g)) 0) =
        projTangent r T₀ (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) := by
      rw [projTangent, projTangent, projTangent, sub_eq_add_neg (deriv (deriv γ) 0),
        ← neg_one_smul ℝ (deriv (deriv (polyCurve td g)) 0), projSubspace_add, projSubspace_smul,
        neg_one_smul, ← sub_eq_add_neg]
    simp only [projNormal]
    have h1 : (deriv (deriv γ) 0 - projTangent r T₀ (deriv (deriv γ) 0)) -
        (deriv (deriv (polyCurve td g)) 0 - projTangent r T₀ (deriv (deriv (polyCurve td g)) 0)) =
        (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) -
        (projTangent r T₀ (deriv (deriv γ) 0) - projTangent r T₀ (deriv (deriv (polyCurve td g)) 0)) := by
      abel
    rw [h1, hlin, hproj_diff, sub_self]
  rw [sub_eq_zero.mp hproj_sub]
  exact polyCurve_normal_second_deriv hm hr hT₀ td g

/-- Canonical geometric second fundamental form `II_{T₀} : Tensor d → Tensor d → Tensor d`
defined intrinsically by polarizing the normal acceleration of smooth curves in `M_r`
(evaluated on the tangent projections `P_{T₀}(V), P_{T₀}(W)`). -/
noncomputable def secondFundForm (r : Fin m → ℕ) (T₀ : Tensor d) (V W : Tensor d) : Tensor d :=
  open Classical in
  if hT₀ : T₀ ∈ tuckerManifold r then
    let td := Classical.choice (exists_tuckerDecomp hT₀)
    let gv := Classical.choose (projSubspace_mem (tuckerTangentSubspace td) V)
    let gw := Classical.choose (projSubspace_mem (tuckerTangentSubspace td) W)
    secondFundFormGauge td gv gw
  else 0

lemma secondFundFormGauge_add_left {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g₃ : TangentGauge td) :
    secondFundFormGauge td (g₁.add g₂) g₃ =
      secondFundFormGauge td g₁ g₃ + secondFundFormGauge td g₂ g₃ := by
  simp only [secondFundFormGauge]
  have h1 : ∑ j : Fin m, secondFundFormCorePart td (g₁.add g₂) g₃ j =
      (∑ j : Fin m, secondFundFormCorePart td g₁ g₃ j) +
      (∑ j : Fin m, secondFundFormCorePart td g₂ g₃ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, TangentGauge.add, modeUnfold_add, Matrix.mul_add, Matrix.add_mul]
    have hrearr : g₃.dFactor j * modeUnfold j g₁.dCore + g₃.dFactor j * modeUnfold j g₂.dCore +
        (g₁.dFactor j * modeUnfold j g₃.dCore + g₂.dFactor j * modeUnfold j g₃.dCore) =
        (g₃.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₃.dCore) +
        (g₃.dFactor j * modeUnfold j g₂.dCore + g₂.dFactor j * modeUnfold j g₃.dCore) := by abel
    rw [hrearr, projRowsKer_add, Matrix.add_mul]
    ext idx; simp [modeFold]
  have h2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td (g₁.add g₂) g₃ j ℓ =
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₃ j ℓ) +
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₂ g₃ j ℓ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    simp only [secondFundFormFactorPart, TangentGauge.add]
    rw [Function.update_comm hℓj.symm (g₁.dFactor j + g₂.dFactor j) (g₃.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₁.dFactor j) (g₃.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₂.dFactor j) (g₃.dFactor ℓ) td.factor]
    exact tuckerProd_update_add td.core (Function.update td.factor ℓ (g₃.dFactor ℓ)) j
      (g₁.dFactor j) (g₂.dFactor j)
  rw [h1, h2]; abel

lemma secondFundFormGauge_smul_left {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (c : ℝ) (g₁ g₂ : TangentGauge td) :
    secondFundFormGauge td (g₁.smul c) g₂ = c • secondFundFormGauge td g₁ g₂ := by
  simp only [secondFundFormGauge, smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, TangentGauge.smul, modeUnfold_smul, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, projRowsKer_smul]
    ext idx; simp [modeFold]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    simp only [secondFundFormFactorPart, TangentGauge.smul]
    rw [Function.update_comm hℓj.symm (c • g₁.dFactor j) (g₂.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₁.dFactor j) (g₂.dFactor ℓ) td.factor]
    exact tuckerProd_update_smul td.core (Function.update td.factor ℓ (g₂.dFactor ℓ)) j c (g₁.dFactor j)

/-- Gauge-independence of `secondFundForm`: for ANY Tucker decomposition `td` of `T₀ ∈ M_r` and
any gauges `g₁, g₂`, `secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂)` equals
`secondFundFormGauge td g₁ g₂`. -/
theorem secondFundForm_eq_gauge {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      secondFundFormGauge td g₁ g₂ := by
  -- First prove the diagonal case g₁ = g₂ using curve-independence!
  have hdiag : ∀ g : TangentGauge td,
      secondFundForm r T₀ (gaugeToTangent td g) (gaugeToTangent td g) =
        secondFundFormGauge td g g := by
    intro g
    simp only [secondFundForm, dif_pos hT₀]
    set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
    have hmem_td : gaugeToTangent td g ∈ tuckerTangentSubspace td := ⟨g, rfl⟩
    have hmem_td₀ : gaugeToTangent td g ∈ tuckerTangentSubspace td₀ := by
      rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀,
          tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
      exact hmem_td
    have hproj_eq : projSubspace (tuckerTangentSubspace td₀) (gaugeToTangent td g) =
        gaugeToTangent td g := projSubspace_self _ hmem_td₀
    set g₀ := Classical.choose (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
    have hg₀ : gaugeToTangent td₀ g₀ = gaugeToTangent td g := by
      have h := Classical.choose_spec (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
      exact h.trans hproj_eq
    have hpoly := polyCurve_isSmoothCurveIn hm hr hT₀ td g
    have hderiv : deriv (polyCurve td g) 0 = gaugeToTangent td g := (polyCurve_hasDerivAt td g).deriv
    have h1 := smoothCurve_normal_second_deriv hm hr hT₀ td₀ hpoly (hg₀.trans hderiv.symm)
    have h2 := polyCurve_normal_second_deriv hm hr hT₀ td g
    exact h1.symm.trans h2
  -- Now polarize using symmetry and bilinearity of secondFundFormGauge!
  have hpol_gauge : ∀ {td' : TuckerDecomp r T₀} (a b : TangentGauge td'),
      (4 : ℝ) • secondFundFormGauge td' a b =
        secondFundFormGauge td' (a.add b) (a.add b) -
        secondFundFormGauge td' (a.sub b) (a.sub b) := by
    intro td' a b
    have hsub_eq : a.sub b = a.add (b.smul (-1)) := by
      cases a; cases b
      simp [TangentGauge.sub, TangentGauge.add, TangentGauge.smul, sub_eq_add_neg]
    rw [hsub_eq]
    have hadd_right : ∀ u v w : TangentGauge td',
        secondFundFormGauge td' u (v.add w) =
          secondFundFormGauge td' u v + secondFundFormGauge td' u w := fun u v w => by
      rw [secondFundFormGauge_symm, secondFundFormGauge_add_left,
        secondFundFormGauge_symm td' v u, secondFundFormGauge_symm td' w u]
    have hsmul_right : ∀ (c : ℝ) (u v : TangentGauge td'),
        secondFundFormGauge td' u (v.smul c) = c • secondFundFormGauge td' u v := fun c u v => by
      rw [secondFundFormGauge_symm, secondFundFormGauge_smul_left, secondFundFormGauge_symm]
    rw [secondFundFormGauge_add_left, hadd_right, hadd_right,
      secondFundFormGauge_add_left, hadd_right, hadd_right,
      secondFundFormGauge_smul_left, hsmul_right, hsmul_right, secondFundFormGauge_smul_left,
      secondFundFormGauge_symm td' b a]
    ext idx; simp; ring
  have hpol_rhs := hpol_gauge g₁ g₂
  have hpol_lhs : (4 : ℝ) • secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      secondFundForm r T₀ (gaugeToTangent td (g₁.add g₂)) (gaugeToTangent td (g₁.add g₂)) -
      secondFundForm r T₀ (gaugeToTangent td (g₁.sub g₂)) (gaugeToTangent td (g₁.sub g₂)) := by
    simp only [secondFundForm, dif_pos hT₀]
    set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
    have hmem : ∀ g : TangentGauge td, gaugeToTangent td g ∈ tuckerTangentSubspace td₀ := fun g => by
      rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀,
          tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
      exact ⟨g, rfl⟩
    let chooseG (g : TangentGauge td) : TangentGauge td₀ :=
      Classical.choose (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
    have hchooseG : ∀ g : TangentGauge td, gaugeToTangent td₀ (chooseG g) = gaugeToTangent td g := fun g =>
      (Classical.choose_spec (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))).trans
        (projSubspace_self _ (hmem g))
    have hgauge_ext : ∀ {a b : TangentGauge td₀},
        a.dCore = b.dCore → (∀ j, a.dFactor j = b.dFactor j) → a = b := by
      rintro ⟨c₁, f₁, _⟩ ⟨c₂, f₂, _⟩ hc hf
      simp only [TangentGauge.mk.injEq]
      exact ⟨hc, funext hf⟩
    have hadd_g : chooseG (g₁.add g₂) = (chooseG g₁).add (chooseG g₂) := by
      have heq : gaugeToTangent td₀ (chooseG (g₁.add g₂)) =
          gaugeToTangent td₀ ((chooseG g₁).add (chooseG g₂)) := by
        rw [hchooseG (g₁.add g₂), gaugeToTangent_add td₀, gaugeToTangent_add td,
          hchooseG g₁, hchooseG g₂]
      have hinj := gaugeToTangent_injective hm hr hT₀ td₀ heq
      exact hgauge_ext hinj.1 hinj.2
    have hsub_g : chooseG (g₁.sub g₂) = (chooseG g₁).sub (chooseG g₂) := by
      have heq : gaugeToTangent td₀ (chooseG (g₁.sub g₂)) =
          gaugeToTangent td₀ ((chooseG g₁).sub (chooseG g₂)) := by
        rw [hchooseG (g₁.sub g₂), gaugeToTangent_sub td₀, gaugeToTangent_sub td,
          hchooseG g₁, hchooseG g₂]
      have hinj := gaugeToTangent_injective hm hr hT₀ td₀ heq
      exact hgauge_ext hinj.1 hinj.2
    change (4 : ℝ) • secondFundFormGauge td₀ (chooseG g₁) (chooseG g₂) =
      secondFundFormGauge td₀ (chooseG (g₁.add g₂)) (chooseG (g₁.add g₂)) -
      secondFundFormGauge td₀ (chooseG (g₁.sub g₂)) (chooseG (g₁.sub g₂))
    rw [hadd_g, hsub_g]
    exact hpol_gauge (chooseG g₁) (chooseG g₂)
  rw [hdiag (g₁.add g₂), hdiag (g₁.sub g₂), ← hpol_rhs] at hpol_lhs
  ext idx
  have hpt := congrFun hpol_lhs idx
  simp only [Pi.smul_apply, smul_eq_mul] at hpt
  linarith

theorem secondFundForm_symm {r : Fin m → ℕ} (T₀ : Tensor d) (V W : Tensor d) :
    secondFundForm r T₀ V W = secondFundForm r T₀ W V := by
  by_cases hT₀ : T₀ ∈ tuckerManifold r
  · simp only [secondFundForm, dif_pos hT₀]
    exact secondFundFormGauge_symm _ _ _
  · simp [secondFundForm, dif_neg hT₀]

theorem secondFundForm_orth_tangent {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (V W : Tensor d)
    {Z : Tensor d} (hZ : Z ∈ tangentSpace r T₀) :
    frobInner (secondFundForm r T₀ V W) Z = 0 := by
  simp only [secondFundForm, dif_pos hT₀]
  set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀] at hZ
  exact secondFundFormGauge_orth_tangent td₀ _ _ hZ

theorem secondFundForm_eq_normal_accel {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ) :
    projNormal r T₀ (deriv (deriv γ) 0) = secondFundForm r T₀ (deriv γ 0) (deriv γ 0) := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hv_mem : deriv γ 0 ∈ tuckerTangentSubspace td := by
    rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td,
      mem_tangentSpace_iff_geometric hm hr hT₀]
    exact ⟨γ, hγ, (hγ.1.differentiable (by simp) 0).hasDerivAt⟩
  rcases hv_mem with ⟨g, hg⟩
  rw [smoothCurve_normal_second_deriv hm hr hT₀ td hγ hg, ← hg,
    secondFundForm_eq_gauge hm hr hT₀ td g g]

lemma secondFundForm_add_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V₁ V₂ W : Tensor d} (hV₁ : V₁ ∈ tangentSpace r T₀) (hV₂ : V₂ ∈ tangentSpace r T₀)
    (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (V₁ + V₂) W = secondFundForm r T₀ V₁ W + secondFundForm r T₀ V₂ W := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td] at hV₁ hV₂ hW
  rcases hV₁ with ⟨g₁, rfl⟩; rcases hV₂ with ⟨g₂, rfl⟩; rcases hW with ⟨gW, rfl⟩
  rw [← gaugeToTangent_add, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundForm_eq_gauge hm hr hT₀ td, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundFormGauge_add_left]

lemma secondFundForm_smul_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (c : ℝ)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (c • V) W = c • secondFundForm r T₀ V W := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td] at hV hW
  rcases hV with ⟨gV, rfl⟩; rcases hW with ⟨gW, rfl⟩
  rw [← gaugeToTangent_smul, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundForm_eq_gauge hm hr hT₀ td, secondFundFormGauge_smul_left]

lemma secondFundForm_add_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W₁ W₂ : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW₁ : W₁ ∈ tangentSpace r T₀)
    (hW₂ : W₂ ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (W₁ + W₂) = secondFundForm r T₀ V W₁ + secondFundForm r T₀ V W₂ := by
  rw [secondFundForm_symm, secondFundForm_add_left hm hr hT₀ hW₁ hW₂ hV,
    secondFundForm_symm T₀ W₁ V, secondFundForm_symm T₀ W₂ V]

lemma secondFundForm_smul_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (c : ℝ)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (c • W) = c • secondFundForm r T₀ V W := by
  rw [secondFundForm_symm, secondFundForm_smul_left hm hr hT₀ c hW hV, secondFundForm_symm]

lemma secondFundForm_sum_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {ι : Type*} (s : Finset ι)
    (f : ι → Tensor d) (hf : ∀ i ∈ s, f i ∈ tangentSpace r T₀)
    {W : Tensor d} (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (∑ i ∈ s, f i) W = ∑ i ∈ s, secondFundForm r T₀ (f i) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : secondFundForm r T₀ ((0 : ℝ) • W) W = (0 : ℝ) • secondFundForm r T₀ W W :=
        secondFundForm_smul_left hm hr hT₀ 0 hW hW
      simpa using h0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        secondFundForm_add_left hm hr hT₀ (hf a (Finset.mem_insert_self a s))
          (Submodule.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) hW,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma secondFundForm_sum_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {ι : Type*} (s : Finset ι)
    {V : Tensor d} (hV : V ∈ tangentSpace r T₀)
    (f : ι → Tensor d) (hf : ∀ i ∈ s, f i ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (∑ i ∈ s, f i) = ∑ i ∈ s, secondFundForm r T₀ V (f i) := by
  rw [secondFundForm_symm, secondFundForm_sum_left hm hr hT₀ s f hf hV]
  exact Finset.sum_congr rfl fun i _ => secondFundForm_symm T₀ (f i) V

/-- **Universal Minimality of Fixed-Rank Tucker Manifolds `M_r`:**
For every orthonormal basis `{e_a}` of `T_{T₀} M_r`, the mean curvature vector vanishes:
`H_{T₀} := ∑_a II_{T₀}(e_a, e_a) = 0`. -/
theorem tuckerManifold_minimal {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {k : ℕ}
    (e : Fin k → Tensor d) (he_mem : ∀ a, e a ∈ tangentSpace r T₀)
    (he_orth : ∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0)
    (he_span : Submodule.span ℝ (Set.range e) = tangentSpace r T₀) :
    ∑ a : Fin k, secondFundForm r T₀ (e a) (e a) = 0 := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  -- Build an adapted orthonormal basis on the orthogonal blocks E_∅ and T^(j) (j : Fin m)
  let S0 : Submodule ℝ (Tensor d) :=
    { carrier := { V | ∃ dC : Tensor r, tuckerProd dC td.factor = V }
      add_mem' := by rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩; exact ⟨C₁ + C₂, tuckerProd_add_core _ _ _⟩
      zero_mem' := ⟨0, tuckerProd_zero_core _⟩
      smul_mem' := by rintro c _ ⟨C₁, rfl⟩; exact ⟨c • C₁, tuckerProd_smul_core _ _ _⟩ }
  let Sj (j : Fin m) : Submodule ℝ (Tensor d) :=
    { carrier := { V | ∃ dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ,
        (td.factor j)ᵀ * dUj = 0 ∧ tuckerProd td.core (Function.update td.factor j dUj) = V }
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, by rw [Matrix.mul_add, hA, hB, add_zero], tuckerProd_update_add _ _ _ _ _⟩
      zero_mem' := ⟨0, by simp, tuckerProd_update_zero _ _ _⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, by rw [Matrix.mul_smul, hA, smul_zero], tuckerProd_update_smul _ _ _ _ _⟩ }
  obtain ⟨f0, hf0_mem, hf0_orth, hf0_span⟩ := exists_orthonormalBasis_submodule S0
  have hSj_basis : ∀ j : Fin m, ∃ fj : Fin (Module.finrank ℝ (Sj j)) → Tensor d,
      (∀ i, fj i ∈ Sj j) ∧ (∀ i₁ i₂, frobInner (fj i₁) (fj i₂) = if i₁ = i₂ then 1 else 0) ∧
      Submodule.span ℝ (Set.range fj) = Sj j :=
    fun j => exists_orthonormalBasis_submodule (Sj j)
  choose fj hfj_mem hfj_orth hfj_span using hSj_basis
  -- Index set for the adapted orthonormal basis: Fin (finrank S0) ⊕ Σ j, Fin (finrank (Sj j))
  let ι := Fin (Module.finrank ℝ S0) ⊕ Σ j : Fin m, Fin (Module.finrank ℝ (Sj j))
  let f : ι → Tensor d := Sum.elim f0 (fun p => fj p.1 p.2)
  have hf_mem : ∀ b : ι, f b ∈ tangentSpace r T₀ := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
    rintro (i | ⟨j, i⟩)
    · rcases hf0_mem i with ⟨dC, hdC⟩
      refine ⟨⟨dC, fun _ => 0, fun _ => by simp⟩, ?_⟩
      simp [gaugeToTangent, tuckerProd_update_zero, f, hdC]
    · rcases hfj_mem j i with ⟨dUj, hdUj, heq⟩
      refine ⟨⟨0, Function.update (fun _ => 0) j dUj, fun l => ?_⟩, ?_⟩
      · by_cases hlj : l = j
        · subst hlj; simpa using hdUj
        · simp [Function.update_of_ne hlj]
      · simp only [gaugeToTangent, tuckerProd_zero_core, zero_add, f, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simpa using heq
        · intro l _ hlj; simp [Function.update_of_ne hlj, tuckerProd_update_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hf_orth : ∀ b₁ b₂ : ι, frobInner (f b₁) (f b₂) = if b₁ = b₂ then 1 else 0 := by
    rintro (i₁ | ⟨j₁, i₁⟩) (i₂ | ⟨j₂, i₂⟩)
    · have hinj : (Sum.inl i₁ : ι) = Sum.inl i₂ ↔ i₁ = i₂ := by simp
      simpa [f, frobInner_eq_dotProduct, hinj] using hf0_orth i₁ i₂
    · rcases hf0_mem i₁ with ⟨dC, hdC⟩
      rcases hfj_mem j₂ i₂ with ⟨dU, hdU, heq⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, ← hdC, ← heq, reduceCtorEq, ↓reduceIte]
      exact frobInner_gaugeToTangent_orth_core_factor td dC j₂ dU hdU
    · rcases hf0_mem i₂ with ⟨dC, hdC⟩
      rcases hfj_mem j₁ i₁ with ⟨dU, hdU, heq⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, ← hdC, ← heq, reduceCtorEq, ↓reduceIte]
      rw [frobInner_comm]
      exact frobInner_gaugeToTangent_orth_core_factor td dC j₁ dU hdU
    · by_cases hj : j₁ = j₂
      · subst hj
        have hinj : (Sum.inr ⟨j₁, i₁⟩ : ι) = Sum.inr ⟨j₁, i₂⟩ ↔ i₁ = i₂ := by
          simp [Sum.inr.injEq]
        simpa [f, hinj] using hfj_orth j₁ i₁ i₂
      · rcases hfj_mem j₁ i₁ with ⟨dU₁, hdU₁, heq₁⟩
        rcases hfj_mem j₂ i₂ with ⟨dU₂, hdU₂, heq₂⟩
        have hne : (Sum.inr ⟨j₁, i₁⟩ : ι) ≠ Sum.inr ⟨j₂, i₂⟩ := fun h =>
          hj (congrArg Sigma.fst (Sum.inr.inj h))
        simp only [f, Sum.elim_inr, ← heq₁, ← heq₂, hne, ↓reduceIte]
        exact frobInner_gaugeToTangent_orth_factors td hj dU₁ dU₂ hdU₁
  -- Every V ∈ tangentSpace r T₀ expands in BOTH bases e and f!
  have hexp_e : ∀ V ∈ tangentSpace r T₀, V = ∑ a : Fin k, frobInner V (e a) • e a := by
    intro V hV
    have hproj : projSubspace (tangentSpace r T₀) V = ∑ a : Fin k, frobInner V (e a) • e a := by
      rw [projSubspace_eq_iff]
      refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he_mem a), fun Z hZ => ?_⟩
      rw [← he_span] at hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b, rfl⟩
        rw [frobInner_sub_left, frobInner_sum_left]
        have hs : ∑ a : Fin k, frobInner (frobInner V (e a) • e a) (e b) = frobInner V (e b) := by
          simp_rw [frobInner_smul_left, he_orth]
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; simp [hab]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        linarith
      · exact frobInner_zero_right _
      · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [frobInner_smul_right, hx, mul_zero]
    rw [projSubspace_self (tangentSpace r T₀) hV] at hproj
    exact hproj
  have hf_span : Submodule.span ℝ (Set.range f) = tangentSpace r T₀ := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hf_mem b)) ?_
    rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
    rintro _ ⟨g, rfl⟩
    rw [gaugeToTangent]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
    · have h0 : tuckerProd g.dCore td.factor ∈ S0 := ⟨g.dCore, rfl⟩
      rw [← hf0_span] at h0
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) h0
    · have hj : tuckerProd td.core (Function.update td.factor j (g.dFactor j)) ∈ Sj j :=
        ⟨g.dFactor j, g.orth j, rfl⟩
      rw [← hfj_span j] at hj
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr ⟨j, i⟩, rfl⟩) hj
  have hexp_f : ∀ V ∈ tangentSpace r T₀, V = ∑ b : ι, frobInner V (f b) • f b := by
    intro V hV
    have hproj : projSubspace (tangentSpace r T₀) V = ∑ b : ι, frobInner V (f b) • f b := by
      rw [projSubspace_eq_iff]
      refine ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hf_mem b), fun Z hZ => ?_⟩
      rw [← hf_span] at hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b₀, rfl⟩
        rw [frobInner_sub_left, frobInner_sum_left]
        have hs : ∑ b : ι, frobInner (frobInner V (f b) • f b) (f b₀) = frobInner V (f b₀) := by
          simp_rw [frobInner_smul_left, hf_orth]
          rw [Finset.sum_eq_single b₀]
          · simp
          · intro b _ hbb₀; simp [hbb₀]
          · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀
        linarith
      · exact frobInner_zero_right _
      · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [frobInner_smul_right, hx, mul_zero]
    rw [projSubspace_self (tangentSpace r T₀) hV] at hproj
    exact hproj
  -- Basis-invariance of trace: ∑ a, II(e a, e a) = ∑ b, II(f b, f b)
  have htrace_eq : ∑ a : Fin k, secondFundForm r T₀ (e a) (e a) =
      ∑ b : ι, secondFundForm r T₀ (f b) (f b) := by
    have hstep1 : ∀ a : Fin k, secondFundForm r T₀ (e a) (e a) =
        ∑ b₁ : ι, ∑ b₂ : ι, (frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) •
          secondFundForm r T₀ (f b₁) (f b₂) := by
      intro a
      conv_lhs => rw [hexp_f (e a) (he_mem a)]
      rw [secondFundForm_sum_left hm hr hT₀ Finset.univ _
        (fun b _ => Submodule.smul_mem _ _ (hf_mem b))
        (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hf_mem b))]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [secondFundForm_sum_right hm hr hT₀ Finset.univ
        (Submodule.smul_mem _ _ (hf_mem b₁)) _ (fun b _ => Submodule.smul_mem _ _ (hf_mem b))]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [secondFundForm_smul_left hm hr hT₀ _ (hf_mem b₁) (Submodule.smul_mem _ _ (hf_mem b₂)),
        secondFundForm_smul_right hm hr hT₀ _ (hf_mem b₁) (hf_mem b₂), smul_smul]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hswap : ∀ b₁ : ι, ∑ a : Fin k, ∑ b₂ : ι,
        (frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) • secondFundForm r T₀ (f b₁) (f b₂) =
        ∑ b₂ : ι, (∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) •
          secondFundForm r T₀ (f b₁) (f b₂) := by
      intro b₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_smul]
    simp_rw [hswap]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have horth_sum : ∀ b₂ : ι, ∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂) =
        if b₁ = b₂ then 1 else 0 := by
      intro b₂
      have h1 : frobInner (f b₁) (f b₂) =
          ∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂) := by
        conv_lhs => rw [hexp_e (f b₁) (hf_mem b₁)]
        rw [frobInner_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [frobInner_smul_left, frobInner_comm (f b₁) (e a)]
      rw [← h1, hf_orth b₁ b₂]
    simp_rw [horth_sum]
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
  rw [htrace_eq]
  -- Every single adapted basis vector f b lies in a totally asymptotic block (II(f b, f b) = 0)!
  refine Finset.sum_eq_zero fun b _ => ?_
  have hmodeFold0 : ∀ l : Fin m, modeFold l (0 : Matrix (Fin (d l)) (ModeComplIdx d l) ℝ) = 0 := fun l => by
    ext idx; rfl
  rcases b with i | ⟨j, i⟩
  · rcases hf0_mem i with ⟨dC, hdC⟩
    let g0 : TangentGauge td := ⟨dC, fun _ => 0, fun _ => by simp⟩
    have hg0 : gaugeToTangent td g0 = f (Sum.inl i) := by
      simp [gaugeToTangent, g0, tuckerProd_update_zero, f, hdC]
    rw [← hg0, secondFundForm_eq_gauge hm hr hT₀ td g0 g0]
    simp [secondFundFormGauge, secondFundFormCorePart, secondFundFormFactorPart, g0,
      projRowsKer_zero, hmodeFold0, tuckerProd_update_zero]
  · rcases hfj_mem j i with ⟨dUj, hdUj, heq⟩
    let gj : TangentGauge td := ⟨0, Function.update (fun _ => 0) j dUj, fun l => by
      by_cases hlj : l = j
      · subst hlj; simpa using hdUj
      · simp [Function.update_of_ne hlj]⟩
    have hgj : gaugeToTangent td gj = f (Sum.inr ⟨j, i⟩) := by
      simp only [gaugeToTangent, gj, tuckerProd_zero_core, zero_add, f, Sum.elim_inr]
      rw [Finset.sum_eq_single j]
      · simpa using heq
      · intro l _ hlj; simp [Function.update_of_ne hlj, tuckerProd_update_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hgj, secondFundForm_eq_gauge hm hr hT₀ td gj gj]
    have hcore0 : ∀ l : Fin m, secondFundFormCorePart td gj gj l = 0 := fun l => by
      have h0 : modeUnfold l gj.dCore = 0 := rfl
      simp [secondFundFormCorePart, h0, projRowsKer_zero, hmodeFold0]
    have hfac0 : ∀ l : Fin m, ∀ k ∈ Finset.univ.erase l, secondFundFormFactorPart td gj gj l k = 0 := by
      intro l k hk
      have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
      simp only [secondFundFormFactorPart, gj]
      by_cases hlj : l = j
      · subst hlj
        rw [Function.update_of_ne hkl]
        exact tuckerProd_update_zero _ _ k
      · rw [Function.update_of_ne hlj, Function.update_comm hkl.symm]
        exact tuckerProd_update_zero _ _ l
    simp only [secondFundFormGauge, Finset.sum_eq_zero fun l _ => hcore0 l, zero_add]
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k hk => hfac0 l k hk

/-- Gauss-equation Riemann curvature 4-tensor on the embedded submanifold `M_r ⊂ ℝ^{d*}`:
`⟨R(X, Y) Z, W⟩ = ⟨II(X, W), II(Y, Z)⟩ - ⟨II(X, Z), II(Y, W)⟩`. -/
noncomputable def riemannCurvature (r : Fin m → ℕ) (T₀ : Tensor d) (X Y Z W : Tensor d) : ℝ :=
  frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z) -
  frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)

/-- Sectional curvature `K_{T₀}(V, W) = ⟨II(V, V), II(W, W)⟩ - ‖II(V, W)‖_F²` for orthonormal
tangent vectors `V, W ∈ T_{T₀} M_r`. -/
noncomputable def sectionalCurvature (r : Fin m → ℕ) (T₀ : Tensor d) (V W : Tensor d) : ℝ :=
  frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) -
  frobNormSq (secondFundForm r T₀ V W)

/-- Ricci curvature `Ric_{T₀}(V, V) = ∑_a (⟨II(V, V), II(e_a, e_a)⟩ - ‖II(V, e_a)‖_F²)`. -/
noncomputable def ricciCurvature (r : Fin m → ℕ) (T₀ : Tensor d) {k : ℕ}
    (e : Fin k → Tensor d) (V : Tensor d) : ℝ :=
  ∑ a : Fin k, (frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ (e a) (e a)) -
    frobNormSq (secondFundForm r T₀ V (e a)))

/-- **Universal Non-Positive Ricci Curvature on Every Tucker Manifold `M_r`**
(even though sectional curvature takes strictly positive values for general rank `r ≥ 2`). -/
theorem tuckerManifold_ricci_nonpos {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {k : ℕ}
    (e : Fin k → Tensor d) (he_mem : ∀ a, e a ∈ tangentSpace r T₀)
    (he_orth : ∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0)
    (he_span : Submodule.span ℝ (Set.range e) = tangentSpace r T₀) (V : Tensor d) :
    ricciCurvature r T₀ e V ≤ 0 := by
  rw [ricciCurvature, Finset.sum_sub_distrib, ← frobInner_sum_right,
    tuckerManifold_minimal hm hr hT₀ e he_mem he_orth he_span, frobInner_zero_right, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun a _ => frobNormSq_nonneg _)

/-! ### Universal Dimension- and Rank-Free Curvature Envelope & Rank-1 Recovery -/

/-- Sharp elementary quadratic-form inequality on `Fin (m + 1)`:
`∑_{p < q} (x_p y_q + x_q y_p)² ≤ (2m / (m + 1)) ‖x‖² ‖y‖²` for `m ≥ 1`. -/
lemma sum_pair_sym_sq_le (m : ℕ) (hm : 1 ≤ m) (x y : Fin (m + 1) → ℝ) :
    ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q), (x p * y q + x q * y p) ^ 2 ≤
      (2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
  -- Express twice the upper-triangular sum as ∑_p ∑_q (x_p y_q + x_q y_p)² - ∑_p (2 x_p y_p)²
  have h2 : 2 * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
      (x p * y q + x q * y p) ^ 2 =
      2 * ((∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 - 2 * ∑ p, (x p * y p) ^ 2) := by
    have hfull : ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
        2 * (∑ p, x p ^ 2) * (∑ q, y q ^ 2) + 2 * (∑ p, x p * y p) ^ 2 := by
      have hexp : ∀ p q, (x p * y q + x q * y p) ^ 2 =
          x p ^ 2 * y q ^ 2 + x q ^ 2 * y p ^ 2 + 2 * ((x p * y p) * (x q * y q)) := fun p q => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hsplit : ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
        (∑ p : Fin (m + 1), (2 * (x p * y p)) ^ 2) +
        2 * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := by
      -- Partition univ × univ into diagonal, p < q, and q < p
      have hpart : ∀ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
          (2 * (x p * y p)) ^ 2 +
          (∑ q ∈ Finset.univ.filter (fun q => p < q), (x p * y q + x q * y p) ^ 2) +
          (∑ q ∈ Finset.univ.filter (fun q => q < p), (x p * y q + x q * y p) ^ 2) := by
        intro p
        have hdisj1 : Disjoint ({p} : Finset (Fin (m + 1))) (Finset.univ.filter (fun q => p < q)) := by
          simp
        have hdisj2 : Disjoint ({p} ∪ Finset.univ.filter (fun q => p < q))
            (Finset.univ.filter (fun q => q < p)) := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq1 hq2
          rcases hq1 with rfl | hlt
          · exact lt_irrefl _ hq2
          · exact lt_asymm hlt hq2
        have hunion : ({p} ∪ Finset.univ.filter (fun q => p < q)) ∪
            Finset.univ.filter (fun q => q < p) = Finset.univ := by
          ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy q p with h | rfl | h
          · exact Or.inr h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        congr 2; ring
      simp_rw [hpart, Finset.sum_add_distrib]
      have hsym : ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => q < p),
          (x p * y q + x q * y p) ^ 2 =
          ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := by
        calc ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => q < p), (x p * y q + x q * y p) ^ 2
            = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), if q < p then (x p * y q + x q * y p) ^ 2 else 0 :=
              Finset.sum_congr rfl fun p _ => Finset.sum_filter _ _
          _ = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1), if q < p then (x q * y p + x p * y q) ^ 2 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              split_ifs <;> ring
          _ = ∑ q : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p => q < p), (x q * y p + x p * y q) ^ 2 :=
              Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
      rw [hsym]; ring
    have hdiag4 : ∑ p : Fin (m + 1), (2 * (x p * y p)) ^ 2 = 4 * ∑ p : Fin (m + 1), (x p * y p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  -- Cauchy-Schwarz bounds: (∑ x_p y_p)² ≤ (m+1) ∑ (x_p y_p)² and (∑ x_p y_p)² ≤ (∑ x_p²)(∑ y_p²)
  have hcs1 : (∑ p : Fin (m + 1), x p * y p) ^ 2 ≤
      ((m : ℝ) + 1) * ∑ p : Fin (m + 1), (x p * y p) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun _ : Fin (m + 1) => (1 : ℝ)) (fun p => x p * y p)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcs2 : (∑ p : Fin (m + 1), x p * y p) ^ 2 ≤
      (∑ p : Fin (m + 1), x p ^ 2) * (∑ p : Fin (m + 1), y p ^ 2) :=
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ x y
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfinal : ((m : ℝ) + 1) * ((∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 -
      2 * ∑ p, (x p * y p) ^ 2) ≤ (2 * (m : ℝ)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
    nlinarith
  have hdiv : (∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 - 2 * ∑ p, (x p * y p) ^ 2 ≤
      (2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm1_pos]
    linarith
  linarith

/-- **Universal Dimension- and Rank-Free Bound on the Second Fundamental Form `II_{T₀}`:**
`‖II_{T₀}(V, W)‖_F² ≤ (2m / ((m + 1) σ_min(T₀)²)) ‖V‖_F² ‖W‖_F²`
for all `m ≥ 1`, all `d_j`, all feasible multilinear ranks `r_j ≥ 1`, all `T₀ ∈ M_r`,
and all `V, W ∈ T_{T₀} M_r`. -/
theorem secondFundForm_normSq_le {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    frobNormSq (secondFundForm r T₀ V W) ≤
      (2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) *
        frobNormSq V * frobNormSq W := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr hT₀ td] at hV hW
  rcases hV with ⟨g₁, rfl⟩
  rcases hW with ⟨g₂, rfl⟩
  rw [secondFundForm_eq_gauge hm0 hr hT₀ td g₁ g₂]
  set s := sigmaMin hm0 T₀
  have hs_pos : 0 < s := sigmaMin_pos hm0 hr hT₀
  -- Pairwise orthogonality of the m core parts A_j ∈ H_{j} and (m choose 2) factor parts B_{j,ℓ} ∈ E_{j,ℓ}
  let A : Fin m → Tensor d := fun j => secondFundFormCorePart td g₁ g₂ j
  let B : Fin m → Fin m → Tensor d := fun j ℓ =>
    secondFundFormFactorPart td g₁ g₂ j ℓ + secondFundFormFactorPart td g₁ g₂ ℓ j
  -- Rewrite secondFundFormGauge td g₁ g₂ = ∑ j, A j + ∑ j, ∑ ℓ > j, B j ℓ
  have hrewrite : secondFundFormGauge td g₁ g₂ =
      (∑ j : Fin m, A j) +
      ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ := by
    simp only [secondFundFormGauge, A, B]
    refine congrArg₂ (· + ·) rfl ?_
    have hsplit : ∀ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ =
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), secondFundFormFactorPart td g₁ g₂ j ℓ) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td g₁ g₂ j ℓ) := by
      intro j
      have hdisj : Disjoint (Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ => ℓ < j)) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hun : Finset.univ.filter (fun ℓ => j < ℓ) ∪ Finset.univ.filter (fun ℓ => ℓ < j) =
          Finset.univ.erase j := by
        ext ℓ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun h => h.elim (fun hlt => ne_of_gt hlt) (fun hlt => ne_of_lt hlt),
          fun hne => lt_or_gt_of_ne hne |>.symm⟩
      rw [← hun, Finset.sum_union hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
        secondFundFormFactorPart td g₁ g₂ j ℓ =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        secondFundFormFactorPart td g₁ g₂ ℓ j := by
      calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td g₁ g₂ j ℓ
          = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ < j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ < j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
            Finset.sum_comm
        _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.filter (fun j => ℓ < j), secondFundFormFactorPart td g₁ g₂ j ℓ :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
  -- Helper: mode-j factor orthogonality for A j (i.e., U_jᵀ * mat_j(A j) = 0, and U_k (k ≠ j) is on mode k)
  have hUA : ∀ j : Fin m, (td.factor j)ᵀ *
      projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) = 0 := by
    intro j
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    let P := projRowsKer td j M
    have hUM : (td.factor j)ᵀ * M = 0 := by
      simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul, add_zero]
    ext α β
    let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
    let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * P) α γ
    have hrowA_mem : rowA ∈ K := by
      have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
        ext γ; simp [rowA, P, M, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hlin]
      exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
    have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
      intro q hq
      have hsub : (0 - rowA) = ∑ a : Fin (d j), td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
        ext γ
        have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
          have := congrFun (congrFun hUM α) γ; simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        simp only [Pi.sub_apply, Pi.zero_apply, rowA, P, M, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
      rw [hsub, sum_dotProduct]
      exact Finset.sum_eq_zero fun a _ => by
        rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
    have hdot0 : dotProduct rowA rowA = 0 := by
      have h0 := hrowA_orth rowA hrowA_mem
      simpa [sub_eq_add_neg, neg_dotProduct] using h0
    exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
  -- Helper 1: `modeFold j (P * K_jᵀ)` is orthogonal to any `Y` whose mode-`j` unfolding is `U_j * Q` when `U_jᵀ * P = 0`
  have hfold_orth : ∀ (j : Fin m) (P : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ)
      (Y : Tensor d) (Q : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ),
      (td.factor j)ᵀ * P = 0 → modeUnfold j Y = td.factor j * Q →
      frobInner (modeFold j (P * (kronCompl j td.factor)ᵀ)) Y = 0 := by
    intro j P Y Q hUP hYQ
    rw [frobInner_eq_modeUnfold j, modeUnfold_modeFold, hYQ]
    let R := P * (kronCompl j td.factor)ᵀ
    have hUR : (td.factor j)ᵀ * R = 0 := by
      simp only [R, ← Matrix.mul_assoc, hUP, Matrix.zero_mul]
    calc ∑ a : Fin (d j), ∑ b : ModeComplIdx d j, R a b * (td.factor j * Q) a b
        = ∑ a, ∑ b, ∑ α, (td.factor j a α * R a b) * Q α b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ a, ∑ α, ∑ b, (td.factor j a α * R a b) * Q α b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α, ∑ a, ∑ b, (td.factor j a α * R a b) * Q α b := Finset.sum_comm
      _ = ∑ α, ∑ b, ((td.factor j)ᵀ * R) α b * Q α b := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = 0 := by simp [hUR]
  -- Helper 2: for k ≠ j, `modeUnfold j (modeFold k (Pk * K_kᵀ))` factors on the left through `td.factor j`
  have hfold_left_factor : ∀ (j k : Fin m), j ≠ k →
      ∀ (Pk : Matrix (Fin (d k)) (ModeComplIdx r k) ℝ),
      ∃ Q : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ,
        modeUnfold j (modeFold k (Pk * (kronCompl k td.factor)ᵀ)) = td.factor j * Q := by
    intro j k hjk Pk
    refine ⟨fun α b => ∑ γ : ModeComplIdx r k,
      if γ ⟨j, hjk⟩ = α then
        Pk (b ⟨k, hjk.symm⟩) γ *
        ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
          td.factor l.1.1 (b ⟨l.1.1, fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h)⟩) (γ l.1)
      else 0, ?_⟩
    ext a b
    simp only [modeUnfold, modeFold, Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
    have hsplit_lhs : ∑ γ : ModeComplIdx r k,
        Pk (joinIdx j a b k) γ * ∏ l : {l : Fin m // l ≠ k}, td.factor l.1 (joinIdx j a b l.1) (γ l) =
        ∑ γ : ModeComplIdx r k, td.factor j a (γ ⟨j, hjk⟩) *
          (Pk (b ⟨k, hjk.symm⟩) γ *
            ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
              td.factor l.1.1 (b ⟨l.1.1, fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h)⟩) (γ l.1)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [joinIdx_ne j a b hjk.symm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j, hjk⟩ : {l : Fin m // l ≠ k})),
        joinIdx_self]
      have hpeq : ∏ l ∈ Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k}),
          td.factor l.1 (joinIdx j a b l.1) (γ l) =
          ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
            td.factor l.1.1 (b ⟨l.1.1, fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h)⟩) (γ l.1) := by
        rw [← Finset.prod_attach]
        exact Finset.prod_congr rfl fun l _ => by
          rw [joinIdx_ne j a b (fun h => (Finset.mem_erase.mp l.2).1 (Subtype.ext h))]
      rw [hpeq]; ring
    rw [hsplit_lhs]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single (γ ⟨j, hjk⟩)]
    · simp
    · intro α _ hα; simp [hα.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper 3: `A j` is orthogonal to `secondFundFormFactorPart td g₁ g₂ k ℓ` for all `j` and `k ≠ ℓ`
  have hAF_orth : ∀ (j k ℓ : Fin m), k ≠ ℓ →
      frobInner (A j) (secondFundFormFactorPart td g₁ g₂ k ℓ) = 0 := by
    intro j k ℓ hkℓ
    by_cases hjk : j = k
    · subst hjk
      -- Mode ℓ has `g₂.dFactor ℓ` in F and `U ℓ` in A j!
      obtain ⟨Q, hQ⟩ := hfold_left_factor ℓ j hkℓ.symm
        (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore))
      rw [frobInner_comm, frobInner_eq_modeUnfold ℓ]
      have hF : modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ j ℓ) =
          g₂.dFactor ℓ * (modeUnfold ℓ td.core *
            (kronCompl ℓ (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ)))ᵀ) := by
        rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_self, Matrix.mul_assoc]
      change ∑ a, ∑ b, modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ j ℓ) a b *
        modeUnfold ℓ (modeFold j _) a b = 0
      rw [hF, hQ]
      let R := modeUnfold ℓ td.core *
        (kronCompl ℓ (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ)))ᵀ
      have hUT : (td.factor ℓ)ᵀ * g₂.dFactor ℓ = 0 := g₂.orth ℓ
      calc ∑ a, ∑ b, (g₂.dFactor ℓ * R) a b * (td.factor ℓ * Q) a b
          = ∑ a, ∑ b, ∑ α, ∑ β, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.mul_apply]
            calc (∑ α, g₂.dFactor ℓ a α * R α b) * ∑ β, td.factor ℓ a β * Q β b
                = ∑ α, ∑ β, (g₂.dFactor ℓ a α * R α b) * (td.factor ℓ a β * Q β b) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
              _ = ∑ α, ∑ β, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ b, ∑ α, ∑ β, ∑ a, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = 0 := by
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun α _ =>
              Finset.sum_eq_zero fun β _ => ?_
            rw [← Finset.sum_mul]
            have h0 : ∑ a, td.factor ℓ a β * g₂.dFactor ℓ a α = 0 := by
              have := congrFun (congrFun hUT β) α
              simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
            rw [h0, zero_mul]
    · by_cases hjℓ : j = ℓ
      · subst hjℓ
        -- Mode k has `g₁.dFactor k` in F and `U k` in A j!
        obtain ⟨Q, hQ⟩ := hfold_left_factor k j hkℓ
          (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore))
        rw [frobInner_comm, frobInner_eq_modeUnfold k]
        have hF : modeUnfold k (secondFundFormFactorPart td g₁ g₂ k j) =
            g₁.dFactor k * (modeUnfold k td.core *
              (kronCompl k (Function.update (Function.update td.factor k (g₁.dFactor k)) j (g₂.dFactor j)))ᵀ) := by
          rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_of_ne hkℓ,
            Function.update_self, Matrix.mul_assoc]
        change ∑ a, ∑ b, modeUnfold k (secondFundFormFactorPart td g₁ g₂ k j) a b *
          modeUnfold k (modeFold j _) a b = 0
        rw [hF, hQ]
        let R := modeUnfold k td.core *
          (kronCompl k (Function.update (Function.update td.factor k (g₁.dFactor k)) j (g₂.dFactor j)))ᵀ
        have hUT : (td.factor k)ᵀ * g₁.dFactor k = 0 := g₁.orth k
        calc ∑ a, ∑ b, (g₁.dFactor k * R) a b * (td.factor k * Q) a b
            = ∑ a, ∑ b, ∑ α, ∑ β, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp only [Matrix.mul_apply]
              calc (∑ α, g₁.dFactor k a α * R α b) * ∑ β, td.factor k a β * Q β b
                  = ∑ α, ∑ β, (g₁.dFactor k a α * R α b) * (td.factor k a β * Q β b) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
                _ = ∑ α, ∑ β, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) :=
                    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
          _ = ∑ b, ∑ α, ∑ β, ∑ a, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun α _ =>
                Finset.sum_eq_zero fun β _ => ?_
              rw [← Finset.sum_mul]
              have h0 : ∑ a, td.factor k a β * g₁.dFactor k a α = 0 := by
                have := congrFun (congrFun hUT β) α
                simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
              rw [h0, zero_mul]
      · -- j ≠ k and j ≠ ℓ: mode j of F has `td.factor j`!
        refine hfold_orth j _ _
          (modeUnfold j td.core *
            (kronCompl j (Function.update (Function.update td.factor k (g₁.dFactor k)) ℓ (g₂.dFactor ℓ)))ᵀ)
          (hUA j) ?_
        rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_of_ne hjℓ,
          Function.update_of_ne hjk, Matrix.mul_assoc]
  -- Pairwise orthogonalities of A j and B j ℓ
  have hAA_orth : ∀ j k : Fin m, j ≠ k → frobInner (A j) (A k) = 0 := by
    intro j k hjk
    obtain ⟨Q, hQ⟩ := hfold_left_factor j k hjk _
    exact hfold_orth j _ _ Q (hUA j) hQ
  have hAB_orth : ∀ j k ℓ : Fin m, k < ℓ → frobInner (A j) (B k ℓ) = 0 := by
    intro j k ℓ hkℓ
    rw [frobInner_add_right, hAF_orth j k ℓ (ne_of_lt hkℓ), hAF_orth j ℓ k (ne_of_gt hkℓ), add_zero]
  have hBB_orth : ∀ j ℓ j' ℓ' : Fin m, j < ℓ → j' < ℓ' → (j ≠ j' ∨ ℓ ≠ ℓ') →
      frobInner (B j ℓ) (B j' ℓ') = 0 := by
    intro j ℓ j' ℓ' hjℓ hj'ℓ' hne
    -- There exists p ∈ {j, ℓ} \ {j', ℓ'}
    have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
      by_cases h1 : j = j'
      · subst h1
        have hℓ : ℓ ≠ ℓ' := hne.resolve_left (not_not.mpr rfl)
        exact Or.inr ⟨ne_of_gt hjℓ, hℓ⟩
      · by_cases h2 : j = ℓ'
        · subst h2
          exact Or.inr ⟨ne_of_gt (lt_trans hj'ℓ' hjℓ), ne_of_gt hjℓ⟩
        · exact Or.inl ⟨h1, h2⟩
    have hFF : ∀ a b c e : Fin m, a ≠ b → c ≠ e →
        ((a ≠ c ∧ a ≠ e) ∨ (b ≠ c ∧ b ≠ e)) →
        frobInner (secondFundFormFactorPart td g₁ g₂ a b)
          (secondFundFormFactorPart td g₁ g₂ c e) = 0 := by
      intro a b c e hab hce hp
      rcases hp with ⟨hac, hae⟩ | ⟨hbc, hbe⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ a ?_
        rw [Function.update_of_ne hab, Function.update_self, Function.update_of_ne hae,
          Function.update_of_ne hac]
        have hT := congrArg Matrix.transpose (g₁.orth a)
        simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ b ?_
        rw [Function.update_self, Function.update_of_ne hbe, Function.update_of_ne hbc]
        have hT := congrArg Matrix.transpose (g₂.orth b)
        simpa [Matrix.transpose_mul] using hT
    simp only [B, frobInner_add_left, frobInner_add_right]
    rw [hFF j ℓ j' ℓ' (ne_of_lt hjℓ) (ne_of_lt hj'ℓ') hex,
        hFF j ℓ ℓ' j' (ne_of_lt hjℓ) (ne_of_gt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩]),
        hFF ℓ j j' ℓ' (ne_of_gt hjℓ) (ne_of_lt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩]),
        hFF ℓ j ℓ' j' (ne_of_gt hjℓ) (ne_of_gt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])]
    ring
  -- Pythagoras over all m + (m choose 2) orthogonal blocks
  have hpyth : frobNormSq (secondFundFormGauge td g₁ g₂) =
      (∑ j : Fin m, frobNormSq (A j)) +
      ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := by
    rw [hrewrite, frobNormSq_add]
    have hAB0 : frobInner (∑ j : Fin m, A j)
        (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ) = 0 := by
      rw [frobInner_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [frobInner_sum_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [frobInner_sum_right]
      exact Finset.sum_eq_zero fun ℓ hℓ => hAB_orth j k ℓ (Finset.mem_filter.mp hℓ).2
    have hA_sum : frobNormSq (∑ j : Fin m, A j) = ∑ j : Fin m, frobNormSq (A j) := by
      rw [frobNormSq, frobInner_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_sum_right, Finset.sum_eq_single j]
      · rfl
      · intro k _ hkj; exact hAA_orth j k hkj.symm
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hB_sum : frobNormSq (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ) =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := by
      rw [frobNormSq, frobInner_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_sum_left]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hjℓ : j < ℓ := (Finset.mem_filter.mp hℓ).2
      rw [frobInner_sum_right, Finset.sum_eq_single j]
      · rw [frobInner_sum_right, Finset.sum_eq_single ℓ]
        · rfl
        · intro ℓ' hℓ' hℓ'ℓ
          exact hBB_orth j ℓ j ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inr hℓ'ℓ.symm)
        · intro h; exact absurd hℓ h
      · intro j' _ hj'j
        rw [frobInner_sum_right]
        exact Finset.sum_eq_zero fun ℓ' hℓ' =>
          hBB_orth j ℓ j' ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inl hj'j.symm)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hAB0, hA_sum, hB_sum]; ring
  -- Define block norms x, y : Fin (m + 1) → ℝ
  let x : Fin (m + 1) → ℝ := Fin.cons (frobNorm g₁.dCore)
    (fun j : Fin m => Real.sqrt (matFrobSq (g₁.dFactor j * modeUnfold j td.core)))
  let y : Fin (m + 1) → ℝ := Fin.cons (frobNorm g₂.dCore)
    (fun j : Fin m => Real.sqrt (matFrobSq (g₂.dFactor j * modeUnfold j td.core)))
  have hx_sq : ∑ p : Fin (m + 1), x p ^ 2 = frobNormSq (gaugeToTangent td g₁) := by
    rw [Fin.sum_univ_succ, frobNormSq_gaugeToTangent]
    simp only [x, Fin.cons_zero, Fin.cons_succ, frobNorm_sq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (matFrobSq_nonneg _)
  have hy_sq : ∑ p : Fin (m + 1), y p ^ 2 = frobNormSq (gaugeToTangent td g₂) := by
    rw [Fin.sum_univ_succ, frobNormSq_gaugeToTangent]
    simp only [y, Fin.cons_zero, Fin.cons_succ, frobNorm_sq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (matFrobSq_nonneg _)
  -- Coercivity on factor matrices
  have hcoerc1 : ∀ j : Fin m, Real.sqrt (matFrobSq (g₁.dFactor j)) ≤ x j.succ / s := by
    intro j
    rw [le_div_iff₀ hs_pos]
    have h := sigmaMin_sq_mul_matFrobSq_le hm0 td j (g₁.dFactor j) hs_pos.le
    have hsq : (Real.sqrt (matFrobSq (g₁.dFactor j)) * s) ^ 2 ≤ x j.succ ^ 2 := by
      simp only [x, Fin.cons_succ, mul_pow, Real.sq_sqrt (matFrobSq_nonneg _)]
      linarith
    have hnn1 : 0 ≤ Real.sqrt (matFrobSq (g₁.dFactor j)) * s := mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
    have hnn2 : 0 ≤ x j.succ := Real.sqrt_nonneg _
    nlinarith
  have hcoerc2 : ∀ j : Fin m, Real.sqrt (matFrobSq (g₂.dFactor j)) ≤ y j.succ / s := by
    intro j
    rw [le_div_iff₀ hs_pos]
    have h := sigmaMin_sq_mul_matFrobSq_le hm0 td j (g₂.dFactor j) hs_pos.le
    have hsq : (Real.sqrt (matFrobSq (g₂.dFactor j)) * s) ^ 2 ≤ y j.succ ^ 2 := by
      simp only [y, Fin.cons_succ, mul_pow, Real.sq_sqrt (matFrobSq_nonneg _)]
      linarith
    have hnn1 : 0 ≤ Real.sqrt (matFrobSq (g₂.dFactor j)) * s := mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
    have hnn2 : 0 ≤ y j.succ := Real.sqrt_nonneg _
    nlinarith
  -- Norm bound on A j: frobNormSq (A j) ≤ ((x 0 * y j.succ + x j.succ * y 0) / s)²
  have hA_bound : ∀ j : Fin m, frobNormSq (A j) ≤ ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2 := by
    intro j
    let M1 := g₂.dFactor j * modeUnfold j g₁.dCore
    let M2 := g₁.dFactor j * modeUnfold j g₂.dCore
    have hAfrob : frobNormSq (A j) = matFrobSq (projRowsKer td j (M1 + M2)) := by
      rw [frobNormSq_eq_matFrobSq j, show A j = modeFold j (projRowsKer td j (M1 + M2) * (kronCompl j td.factor)ᵀ) from rfl,
        modeUnfold_modeFold]
      set P := projRowsKer td j (M1 + M2)
      set K := kronCompl j td.factor
      have hK : Kᵀ * K = 1 := kronCompl_transpose_mul_self j td.factor td.orthonormal
      simp only [matFrobSq]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdot : dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β)) =
          dotProduct (fun β => P a β) (fun β => P a β) := by
        calc dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β))
            = dotProduct ((Kᵀ * K).mulVec (fun β => P a β)) (fun β => P a β) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
          _ = dotProduct (fun β => P a β) (fun β => P a β) := by rw [hK, Matrix.one_mulVec]
      have hlhs : ∑ b, (P * Kᵀ) a b ^ 2 =
          dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hs : ∑ β, P a β * K b β = ∑ β, K b β * P a β := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hs]
      rw [hlhs, hdot]; simp [dotProduct, sq]
    have hstep1 : frobNormSq (A j) ≤ matFrobSq (M1 + M2) := by
      rw [hAfrob]; exact projRowsKer_norm_le td j (M1 + M2)
    have htri : Real.sqrt (matFrobSq (M1 + M2)) ≤
        Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2) := by
      have hcs : (∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2) ^ 2 ≤
          matFrobSq M1 * matFrobSq M2 := by
        have h := sum_mul_sq_le_sq_mul_sq_finset Finset.univ
            (fun p : Fin (d j) × ModeComplIdx r j => M1 p.1 p.2)
            (fun p : Fin (d j) × ModeComplIdx r j => M2 p.1 p.2)
        simpa only [matFrobSq, ← Fintype.sum_prod_type'] using h
      have hcross : ∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2 ≤
          Real.sqrt (matFrobSq M1) * Real.sqrt (matFrobSq M2) := by
        have hsq : (∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2) ^ 2 ≤
            (Real.sqrt (matFrobSq M1) * Real.sqrt (matFrobSq M2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (matFrobSq_nonneg _), Real.sq_sqrt (matFrobSq_nonneg _)]
          exact hcs
        have hnn := mul_nonneg (Real.sqrt_nonneg (matFrobSq M1)) (Real.sqrt_nonneg (matFrobSq M2))
        nlinarith
      have hexp : matFrobSq (M1 + M2) = matFrobSq M1 + matFrobSq M2 +
          2 * ∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2 := by
        rw [Fintype.sum_prod_type' (f := fun a b => M1 a b * M2 a b)]
        simp only [matFrobSq, Matrix.add_apply, add_sq, Finset.sum_add_distrib]
        have h2 : ∑ a : Fin (d j), ∑ b : ModeComplIdx r j, 2 * M1 a b * M2 a b =
            2 * ∑ a : Fin (d j), ∑ b : ModeComplIdx r j, M1 a b * M2 a b := by
          simp_rw [Finset.mul_sum, mul_assoc]
        linarith
      have hsq : Real.sqrt (matFrobSq (M1 + M2)) ^ 2 ≤
          (Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2)) ^ 2 := by
        rw [Real.sq_sqrt (matFrobSq_nonneg _), add_sq, Real.sq_sqrt (matFrobSq_nonneg _),
          Real.sq_sqrt (matFrobSq_nonneg _), hexp]
        linarith
      have hnn := add_nonneg (Real.sqrt_nonneg (matFrobSq M1)) (Real.sqrt_nonneg (matFrobSq M2))
      nlinarith [Real.sqrt_nonneg (matFrobSq (M1 + M2))]
    have hM1 : Real.sqrt (matFrobSq M1) ≤ x 0 * y j.succ / s := by
      have h1 : matFrobSq M1 ≤ matFrobSq (g₂.dFactor j) * frobNormSq g₁.dCore := by
        rw [frobNormSq_eq_matFrobSq j]; exact matFrobSq_mul_le _ _
      calc Real.sqrt (matFrobSq M1)
          ≤ Real.sqrt (matFrobSq (g₂.dFactor j) * frobNormSq g₁.dCore) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (matFrobSq (g₂.dFactor j)) * frobNorm g₁.dCore := by
            rw [Real.sqrt_mul (matFrobSq_nonneg _), frobNorm]
        _ ≤ (y j.succ / s) * x 0 := mul_le_mul_of_nonneg_right (hcoerc2 j) (frobNorm_nonneg _)
        _ = x 0 * y j.succ / s := by ring
    have hM2 : Real.sqrt (matFrobSq M2) ≤ x j.succ * y 0 / s := by
      have h1 : matFrobSq M2 ≤ matFrobSq (g₁.dFactor j) * frobNormSq g₂.dCore := by
        rw [frobNormSq_eq_matFrobSq j]; exact matFrobSq_mul_le _ _
      calc Real.sqrt (matFrobSq M2)
          ≤ Real.sqrt (matFrobSq (g₁.dFactor j) * frobNormSq g₂.dCore) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (matFrobSq (g₁.dFactor j)) * frobNorm g₂.dCore := by
            rw [Real.sqrt_mul (matFrobSq_nonneg _), frobNorm]
        _ ≤ (x j.succ / s) * y 0 := mul_le_mul_of_nonneg_right (hcoerc1 j) (frobNorm_nonneg _)
        _ = x j.succ * y 0 / s := by ring
    have hle_sqrt : Real.sqrt (matFrobSq (M1 + M2)) ≤ (x 0 * y j.succ + x j.succ * y 0) / s := by
      calc Real.sqrt (matFrobSq (M1 + M2))
          ≤ Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2) := htri
        _ ≤ x 0 * y j.succ / s + x j.succ * y 0 / s := add_le_add hM1 hM2
        _ = (x 0 * y j.succ + x j.succ * y 0) / s := by ring
    calc frobNormSq (A j)
        ≤ matFrobSq (M1 + M2) := hstep1
      _ = Real.sqrt (matFrobSq (M1 + M2)) ^ 2 := (Real.sq_sqrt (matFrobSq_nonneg _)).symm
      _ ≤ ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
  -- Norm bound on secondFundFormFactorPart td g₁ g₂ j ℓ (j ≠ ℓ):
  have hF_bound : ∀ (j ℓ : Fin m), j ≠ ℓ →
      frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ) ≤ x j.succ * y ℓ.succ / s := by
    intro j ℓ hjℓ
    let U' := Function.update td.factor ℓ (g₂.dFactor ℓ)
    let H : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ := modeUnfold j td.core * (kronCompl j U')ᵀ
    have hF_unfold : modeUnfold j (secondFundFormFactorPart td g₁ g₂ j ℓ) = g₁.dFactor j * H := by
      rw [secondFundFormFactorPart, Function.update_comm hjℓ, modeUnfold_tuckerProd,
        Function.update_self, Matrix.mul_assoc]
      congr 2
      ext β b; simp only [Matrix.transpose_apply, kronCompl, U']
      exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
    have hH_norm : matFrobSq H = matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core) := by
      rw [← frobNormSq_tuckerProd_update td ℓ (g₂.dFactor ℓ), frobNormSq_eq_matFrobSq j,
        modeUnfold_tuckerProd, Function.update_of_ne hjℓ, Matrix.mul_assoc]
      change matFrobSq H = matFrobSq (td.factor j * H)
      have hU := td.orthonormal j
      simp only [matFrobSq]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      -- Wait: sum over columns b first, then rows!
      calc ∑ α : Fin (r j), ∑ b : ModeComplIdx d j, H α b ^ 2
          = ∑ b : ModeComplIdx d j, ∑ α : Fin (r j), H α b ^ 2 := Finset.sum_comm
        _ = ∑ b : ModeComplIdx d j, ∑ a : Fin (d j), (td.factor j * H) a b ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hdot : dotProduct ((td.factor j).mulVec (fun α => H α b))
                ((td.factor j).mulVec (fun α => H α b)) =
                dotProduct (fun α => H α b) (fun α => H α b) := by
              calc dotProduct ((td.factor j).mulVec (fun α => H α b))
                    ((td.factor j).mulVec (fun α => H α b))
                  = dotProduct (((td.factor j)ᵀ * td.factor j).mulVec (fun α => H α b))
                    (fun α => H α b) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
                _ = dotProduct (fun α => H α b) (fun α => H α b) := by rw [hU, Matrix.one_mulVec]
            simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq] using hdot.symm
        _ = ∑ a : Fin (d j), ∑ b : ModeComplIdx d j, (td.factor j * H) a b ^ 2 := Finset.sum_comm
    have hmul : frobNormSq (secondFundFormFactorPart td g₁ g₂ j ℓ) ≤
        matFrobSq (g₁.dFactor j) * matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core) := by
      rw [frobNormSq_eq_matFrobSq j, hF_unfold, ← hH_norm]
      exact matFrobSq_mul_le (g₁.dFactor j) H
    calc frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ)
        ≤ Real.sqrt (matFrobSq (g₁.dFactor j) * matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (matFrobSq (g₁.dFactor j)) * y ℓ.succ := by
          rw [Real.sqrt_mul (matFrobSq_nonneg _)]; rfl
      _ ≤ (x j.succ / s) * y ℓ.succ := mul_le_mul_of_nonneg_right (hcoerc1 j) (Real.sqrt_nonneg _)
      _ = x j.succ * y ℓ.succ / s := by ring
  have hF_bound_symm : ∀ (j ℓ : Fin m), j ≠ ℓ →
      frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j) ≤ x ℓ.succ * y j.succ / s := by
    intro j ℓ hjℓ
    -- Symmetrically, unfold in mode ℓ!
    let U' := Function.update td.factor j (g₂.dFactor j)
    let H : Matrix (Fin (r ℓ)) (ModeComplIdx d ℓ) ℝ := modeUnfold ℓ td.core * (kronCompl ℓ U')ᵀ
    have hF_unfold : modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ ℓ j) = g₁.dFactor ℓ * H := by
      rw [secondFundFormFactorPart, Function.update_comm hjℓ.symm, modeUnfold_tuckerProd,
        Function.update_self, Matrix.mul_assoc]
      congr 2
      ext β b; simp only [Matrix.transpose_apply, kronCompl, U']
      exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
    have hH_norm : matFrobSq H = matFrobSq (g₂.dFactor j * modeUnfold j td.core) := by
      rw [← frobNormSq_tuckerProd_update td j (g₂.dFactor j), frobNormSq_eq_matFrobSq ℓ,
        modeUnfold_tuckerProd, Function.update_of_ne hjℓ.symm, Matrix.mul_assoc]
      change matFrobSq H = matFrobSq (td.factor ℓ * H)
      have hU := td.orthonormal ℓ
      simp only [matFrobSq]
      calc ∑ α : Fin (r ℓ), ∑ b : ModeComplIdx d ℓ, H α b ^ 2
          = ∑ b : ModeComplIdx d ℓ, ∑ α : Fin (r ℓ), H α b ^ 2 := Finset.sum_comm
        _ = ∑ b : ModeComplIdx d ℓ, ∑ a : Fin (d ℓ), (td.factor ℓ * H) a b ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hdot : dotProduct ((td.factor ℓ).mulVec (fun α => H α b))
                ((td.factor ℓ).mulVec (fun α => H α b)) =
                dotProduct (fun α => H α b) (fun α => H α b) := by
              calc dotProduct ((td.factor ℓ).mulVec (fun α => H α b))
                    ((td.factor ℓ).mulVec (fun α => H α b))
                  = dotProduct (((td.factor ℓ)ᵀ * td.factor ℓ).mulVec (fun α => H α b))
                    (fun α => H α b) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
                _ = dotProduct (fun α => H α b) (fun α => H α b) := by rw [hU, Matrix.one_mulVec]
            simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq] using hdot.symm
        _ = ∑ a : Fin (d ℓ), ∑ b : ModeComplIdx d ℓ, (td.factor ℓ * H) a b ^ 2 := Finset.sum_comm
    have hmul : frobNormSq (secondFundFormFactorPart td g₁ g₂ ℓ j) ≤
        matFrobSq (g₁.dFactor ℓ) * matFrobSq (g₂.dFactor j * modeUnfold j td.core) := by
      rw [frobNormSq_eq_matFrobSq ℓ, hF_unfold, ← hH_norm]
      exact matFrobSq_mul_le (g₁.dFactor ℓ) H
    calc frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j)
        ≤ Real.sqrt (matFrobSq (g₁.dFactor ℓ) * matFrobSq (g₂.dFactor j * modeUnfold j td.core)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (matFrobSq (g₁.dFactor ℓ)) * y j.succ := by
          rw [Real.sqrt_mul (matFrobSq_nonneg _)]; rfl
      _ ≤ (x ℓ.succ / s) * y j.succ := mul_le_mul_of_nonneg_right (hcoerc1 ℓ) (Real.sqrt_nonneg _)
      _ = x ℓ.succ * y j.succ / s := by ring
  have hB_bound : ∀ (j ℓ : Fin m), j < ℓ →
      frobNormSq (B j ℓ) ≤ ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2 := by
    intro j ℓ hjℓ
    have htri := frobNorm_add_le (secondFundFormFactorPart td g₁ g₂ j ℓ)
      (secondFundFormFactorPart td g₁ g₂ ℓ j)
    have hle : frobNorm (B j ℓ) ≤ (x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s := by
      calc frobNorm (B j ℓ)
          ≤ frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ) +
            frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j) := htri
        _ ≤ x j.succ * y ℓ.succ / s + x ℓ.succ * y j.succ / s :=
            add_le_add (hF_bound j ℓ (ne_of_lt hjℓ)) (hF_bound_symm j ℓ (ne_of_lt hjℓ))
        _ = (x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s := by ring
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
  -- Combine into ∑_{p < q} on Fin (m + 1) and apply sum_pair_sym_sq_le!
  have hsum_combine :
      (∑ j : Fin m, ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2) +
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2) =
      (s ^ 2)⁻¹ * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
        (x p * y q + x q * y p) ^ 2 := by
    rw [Fin.sum_univ_succ, mul_add]
    congr 1
    · have h0 : Finset.univ.filter (fun q : Fin (m + 1) => (0 : Fin (m + 1)) < q) =
          Finset.univ.image Fin.succ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases ?_ (fun j => ?_) q
        · simp
        · simp [Fin.succ_pos]
      rw [h0, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsucc : Finset.univ.filter (fun q : Fin (m + 1) => j.succ < q) =
          (Finset.univ.filter (fun ℓ : Fin m => j < ℓ)).image Fin.succ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases ?_ (fun ℓ => ?_) q
        · simp
        · simp [Fin.succ_lt_succ_iff]
      rw [hsucc, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
  calc frobNormSq (secondFundFormGauge td g₁ g₂)
      = (∑ j : Fin m, frobNormSq (A j)) +
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := hpyth
    _ ≤ (∑ j : Fin m, ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2) +
        (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2) :=
        add_le_add (Finset.sum_le_sum fun j _ => hA_bound j)
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ℓ hℓ =>
            hB_bound j ℓ (Finset.mem_filter.mp hℓ).2)
    _ = (s ^ 2)⁻¹ * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := hsum_combine
    _ ≤ (s ^ 2)⁻¹ * ((2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_pair_sym_sq_le m hm x y) (inv_nonneg.mpr (sq_nonneg s))
    _ = (2 * (m : ℝ) / (((m : ℝ) + 1) * s ^ 2)) *
          frobNormSq (gaugeToTangent td g₁) * frobNormSq (gaugeToTangent td g₂) := by
        rw [hx_sq, hy_sq]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hs_pos.ne', hm1]

/-- **Universal Dimension- and Rank-Free Sectional Curvature Envelope on `M_r`:**
For all `m ≥ 1`, all `d_j`, all feasible multilinear ranks `r_j ≥ 1`, all `T₀ ∈ M_r`,
and all orthonormal tangent vectors `V, W ∈ T_{T₀} M_r`:
`-4m / ((m + 1) σ_min(T₀)²) ≤ K_{T₀}(V, W) ≤ 2m / ((m + 1) σ_min(T₀)²)`. -/
theorem sectionalCurvature_bounds {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀)
    (hV1 : frobNormSq V = 1) (hW1 : frobNormSq W = 1) :
    -(4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) ≤
      sectionalCurvature r T₀ V W ∧
    sectionalCurvature r T₀ V W ≤
      2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) := by
  set C := 2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)
  have hVV : frobNormSq (secondFundForm r T₀ V V) ≤ C := by
    simpa [C, hV1] using secondFundForm_normSq_le hm hr hT₀ hV hV
  have hWW : frobNormSq (secondFundForm r T₀ W W) ≤ C := by
    simpa [C, hW1] using secondFundForm_normSq_le hm hr hT₀ hW hW
  have hVW : frobNormSq (secondFundForm r T₀ V W) ≤ C := by
    simpa [C, hV1, hW1] using secondFundForm_normSq_le hm hr hT₀ hV hW
  have hC_nn : 0 ≤ C := by positivity
  have hcs : |frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W)| ≤ C := by
    calc |frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W)|
        ≤ frobNorm (secondFundForm r T₀ V V) * frobNorm (secondFundForm r T₀ W W) :=
          abs_frobInner_le _ _
      _ ≤ Real.sqrt C * Real.sqrt C :=
          mul_le_mul (Real.sqrt_le_sqrt hVV) (Real.sqrt_le_sqrt hWW) (frobNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = C := Real.mul_self_sqrt hC_nn
  have hlo : -C ≤ frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) := (abs_le.mp hcs).1
  have hhi : frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) ≤ C := (abs_le.mp hcs).2
  have hVW_nn : 0 ≤ frobNormSq (secondFundForm r T₀ V W) := frobNormSq_nonneg _
  have h2C : 4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) = 2 * C := by
    simp only [C]; ring
  rw [h2C, sectionalCurvature]
  exact ⟨by linarith, by linarith⟩

/-- **Universal Dimension- and Rank-Free Bound on the Riemann Curvature 4-Tensor on `M_r`:**
`|⟨R_{T₀}(X, Y) Z, W⟩| ≤ (4m / ((m + 1) σ_min(T₀)²)) ‖X‖_F ‖Y‖_F ‖Z‖_F ‖W‖_F`. -/
theorem riemannCurvature_bound {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {X Y Z W : Tensor d} (hX : X ∈ tangentSpace r T₀) (hY : Y ∈ tangentSpace r T₀)
    (hZ : Z ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    |riemannCurvature r T₀ X Y Z W| ≤
      (4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) *
        frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
  set C := 2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ {A B : Tensor d}, A ∈ tangentSpace r T₀ → B ∈ tangentSpace r T₀ →
      frobNorm (secondFundForm r T₀ A B) ≤ Real.sqrt C * frobNorm A * frobNorm B := by
    intro A B hA hB
    have hsq := secondFundForm_normSq_le hm hr hT₀ hA hB
    calc frobNorm (secondFundForm r T₀ A B)
        ≤ Real.sqrt (C * frobNormSq A * frobNormSq B) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (C * frobNormSq A) * frobNorm B := by
          rw [Real.sqrt_mul (mul_nonneg hC_nn (frobNormSq_nonneg A))]; rfl
      _ = Real.sqrt C * frobNorm A * frobNorm B := by
          rw [Real.sqrt_mul hC_nn]; rfl
  have h1 : |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)| ≤
      C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
    calc |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)|
        ≤ frobNorm (secondFundForm r T₀ X W) * frobNorm (secondFundForm r T₀ Y Z) := abs_frobInner_le _ _
      _ ≤ (Real.sqrt C * frobNorm X * frobNorm W) * (Real.sqrt C * frobNorm Y * frobNorm Z) :=
          mul_le_mul (hbound hX hW) (hbound hY hZ) (frobNorm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _))
      _ = (Real.sqrt C * Real.sqrt C) * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by ring
      _ = C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by rw [Real.mul_self_sqrt hC_nn]
  have h2 : |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)| ≤
      C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
    calc |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)|
        ≤ frobNorm (secondFundForm r T₀ X Z) * frobNorm (secondFundForm r T₀ Y W) := abs_frobInner_le _ _
      _ ≤ (Real.sqrt C * frobNorm X * frobNorm Z) * (Real.sqrt C * frobNorm Y * frobNorm W) :=
          mul_le_mul (hbound hX hZ) (hbound hY hW) (frobNorm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _))
      _ = (Real.sqrt C * Real.sqrt C) * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by ring
      _ = C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by rw [Real.mul_self_sqrt hC_nn]
  have htri : |riemannCurvature r T₀ X Y Z W| ≤
      |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)| +
      |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)| := abs_sub _ _
  have h2C : 4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) = 2 * C := by
    simp only [C]; ring
  rw [h2C]
  linarith

/-- **Tangential-Acceleration-Corrected Polynomial Surface `corrPolySurface td g₁ g₂ s t`:**
Stays in `M_r` on an explicit neighborhood of `(0, 0)`, satisfies `T(0, 0) = T₀`, and has exact
mixed-difference parity expansion with leading `(1, 0)` term `V`, `(0, 1)` term `W`, and
exact `(1, 1)` mixed term `secondFundFormGauge td g₁ g₂` (zero tangential acceleration!). -/
lemma exists_tangential_correction {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    ∃ ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ,
      (∀ j, (td.factor j)ᵀ * ddU j = 0) ∧
      (∀ j, ddU j * modeUnfold j td.core =
        (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
        projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore)) := by
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  have hmode : ∀ j : Fin m, ∃ D : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      (td.factor j)ᵀ * D = 0 ∧
      D * modeUnfold j td.core =
        (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
        projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) := by
    intro j
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    let N := M - projRowsKer td j M
    -- Each row a of N is orthogonal to ker C_{(j)}, hence lies in range C_{(j)}ᵀ!
    have hrow_range : ∀ a : Fin (d j), ∃ v : Fin (r j) → ℝ,
        (modeUnfold j td.core)ᵀ.mulVec v = fun β => N a β := by
      intro a
      let row : ModeComplIdx r j → ℝ := fun β => N a β
      let R := LinearMap.range (modeUnfold j td.core)ᵀ.mulVecLin
      obtain ⟨p, ⟨hpR, hp_orth⟩, _⟩ := exists_unique_orthProj R row
      have hker : (modeUnfold j td.core).mulVec (row - p) = 0 := by
        ext α
        have hmem : (fun γ => modeUnfold j td.core α γ) ∈ R := ⟨Pi.single α 1, by
          ext γ
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single α]
          · simp
          · intro δ _ hδ; simp [Pi.single_eq_of_ne hδ]
          · intro h; exact absurd (Finset.mem_univ α) h⟩
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hp_orth _ hmem
      have hrow_orth_ker : dotProduct row (row - p) = 0 :=
        projRowsKer_sub_orth td j M a (row - p) hker
      have hsub_zero : row - p = 0 := by
        have hdot0 : dotProduct (row - p) (row - p) = 0 := by
          have hp_o : dotProduct (row - p) p = 0 := hp_orth p hpR
          rw [sub_dotProduct, hrow_orth_ker, dotProduct_comm p (row - p), hp_o, sub_self]
        exact (dotProduct_self_eq_zero_iff _).mp hdot0
      have hrow_eq_p : row = p := sub_eq_zero.mp hsub_zero
      rcases hpR with ⟨v, hv⟩
      exact ⟨v, by change (modeUnfold j td.core)ᵀ.mulVecLin v = row; rw [hv, hrow_eq_p]⟩
    choose v hv using hrow_range
    let D : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun a α => v a α
    have hDC : D * modeUnfold j td.core = N := by
      ext a β
      have h := congrFun (hv a) β
      simpa [D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h
    -- Show U_jᵀ * D = 0 via coercivity: (U_jᵀ * D) * C_{(j)} = U_jᵀ * N = 0!
    have hUD : (td.factor j)ᵀ * D = 0 := by
      have hUM : (td.factor j)ᵀ * M = 0 := by
        simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul, add_zero]
      have hUP : (td.factor j)ᵀ * projRowsKer td j M = 0 := by
        ext α β
        let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
        let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * projRowsKer td j M) α γ
        have hrowA_mem : rowA ∈ K := by
          have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
            ext γ; simp [rowA, Matrix.mul_apply, Matrix.transpose_apply]
          rw [hlin]
          exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
        have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
          intro q hq
          have hsub : (0 - rowA) = ∑ a : Fin (d j), td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
            ext γ
            have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
              have := congrFun (congrFun hUM α) γ; simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
            simp only [Pi.sub_apply, Pi.zero_apply, rowA, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
          rw [hsub, sum_dotProduct]
          exact Finset.sum_eq_zero fun a _ => by
            rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
        have hdot0 : dotProduct rowA rowA = 0 := by
          simpa [sub_eq_add_neg, neg_dotProduct] using hrowA_orth rowA hrowA_mem
        exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
      have hUDC : ((td.factor j)ᵀ * D) * modeUnfold j td.core = 0 := by
        rw [Matrix.mul_assoc, hDC, Matrix.mul_sub, hUM, hUP, sub_self]
      have hcoerc := sigmaMin_sq_mul_matFrobSq_le hm td j ((td.factor j)ᵀ * D) hsmin.le
      rw [hUDC] at hcoerc
      have h0 : matFrobSq ((td.factor j)ᵀ * D) = 0 := by
        have hzero : matFrobSq (0 : Matrix (Fin (r j)) (ModeComplIdx r j) ℝ) = 0 := by simp [matFrobSq]
        rw [hzero] at hcoerc
        nlinarith [sq_pos_of_pos hsmin, matFrobSq_nonneg ((td.factor j)ᵀ * D)]
      ext α β
      have hα0 : ∑ γ, (((td.factor j)ᵀ * D) α γ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
          h0 α (Finset.mem_univ α)
      have hβ0 : (((td.factor j)ᵀ * D) α β) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hα0 β (Finset.mem_univ β)
      exact sq_eq_zero_iff.mp hβ0
    exact ⟨D, hUD, hDC⟩
  choose ddU hddU_orth hddU_eq using hmode
  exact ⟨ddU, hddU_orth, hddU_eq⟩

end TuckerGeometry

/-! ## Section 3A: Self-Contained Exponential Function & Exact Daniell–Lebesgue Integral on `ℝⁿ` -/

section RealExp

/-- Real exponential function defined via its convergent Maclaurin series `∑' k, x^k / k!`. -/
noncomputable def realExp (x : ℝ) : ℝ := ∑' k : ℕ, x ^ k / (k.factorial : ℝ)

lemma factorial_pos_real (k : ℕ) : (0 : ℝ) < (k.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos k

lemma summable_abs_exp_term (x : ℝ) : Summable (fun k : ℕ => |x| ^ k / (k.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * |x| ≤ (N : ℝ) + 1 := exists_nat_gt (2 * |x|) |>.imp fun N h => by linarith
  have hbound : ∀ j : ℕ, |x| ^ (N + j) / ((N + j).factorial : ℝ) ≤
      (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep : |x| ^ (N + (j + 1)) / ((N + (j + 1)).factorial : ℝ) =
            (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (|x| / ((N + j + 1 : ℕ) : ℝ)) := by
          rw [← Nat.add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hf : ((N + j).factorial : ℝ) ≠ 0 := (factorial_pos_real _).ne'
          have hn : ((N + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hf, hn]
        rw [hstep, pow_succ]
        have hratio : |x| / ((N + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hden : (0 : ℝ) < ((N + j + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          push_cast
          linarith
        have hnn1 : 0 ≤ |x| ^ (N + j) / ((N + j).factorial : ℝ) :=
          div_nonneg (pow_nonneg (abs_nonneg x) _) (factorial_pos_real _).le
        have hnn2 : 0 ≤ (|x| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by positivity
        calc (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (|x| / ((N + j + 1 : ℕ) : ℝ))
            ≤ (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hratio hnn1
          _ ≤ ((|x| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2) :=
              mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2)) := by ring
  have hgeom : Summable (fun j : ℕ => (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hshift : Summable (fun j : ℕ => |x| ^ (j + N) / ((j + N).factorial : ℝ)) := by
    have h0 : Summable (fun j : ℕ => |x| ^ (N + j) / ((N + j).factorial : ℝ)) :=
      Summable.of_nonneg_of_le (fun j => div_nonneg (pow_nonneg (abs_nonneg x) _) (factorial_pos_real _).le)
        hbound hgeom
    simpa only [Nat.add_comm] using h0
  exact (summable_nat_add_iff N).mp hshift

lemma summable_exp_term (x : ℝ) : Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
  refine Summable.of_norm ?_
  convert summable_abs_exp_term x using 1
  ext k
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (factorial_pos_real k)]

lemma realExp_zero : realExp 0 = 1 := by
  rw [realExp, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

lemma sum_range_add_pow_div (a b : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (a + b) ^ k / (k.factorial : ℝ) =
    ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
      (a ^ p.1 / (p.1.factorial : ℝ)) * (b ^ p.2 / (p.2.factorial : ℝ)) := by
  have hterm : ∀ k : ℕ, (a + b) ^ k / (k.factorial : ℝ) =
      ∑ i ∈ Finset.range (k + 1), (a ^ i / (i.factorial : ℝ)) * (b ^ (k - i) / ((k - i).factorial : ℝ)) := by
    intro k
    rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : ((k.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hf1 : (i.factorial : ℝ) ≠ 0 := (factorial_pos_real i).ne'
    have hf2 : ((k - i).factorial : ℝ) ≠ 0 := (factorial_pos_real (k - i)).ne'
    have hf3 : (k.factorial : ℝ) ≠ 0 := (factorial_pos_real k).ne'
    rw [← div_eq_mul_inv]
    field_simp [hf1, hf2, hf3]
    calc a ^ i * b ^ (k - i) * ↑(k.choose i) * ↑i.factorial * ↑(k - i).factorial
        = a ^ i * b ^ (k - i) * (↑(k.choose i) * ↑i.factorial * ↑(k - i).factorial) := by ring
      _ = a ^ i * b ^ (k - i) * ↑k.factorial := by rw [hch]
  simp_rw [hterm]
  trans ∑ x ∈ (Finset.range (N + 1)).sigma (fun k => Finset.range (k + 1)),
      (a ^ x.2 / (x.2.factorial : ℝ)) * (b ^ (x.1 - x.2) / ((x.1 - x.2).factorial : ℝ))
  · exact (Finset.sum_sigma (Finset.range (N + 1)) (fun k => Finset.range (k + 1))
      (fun x => (a ^ x.2 / (x.2.factorial : ℝ)) * (b ^ (x.1 - x.2) / ((x.1 - x.2).factorial : ℝ)))).symm
  symm
  refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : (k : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hp.2, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by
      have := congrArg Sigma.snd h
      simpa using this
    exact Prod.ext h2 (by omega)
  · rintro ⟨k, i⟩ hki
    simp only [Finset.mem_sigma, Finset.mem_range] at hki
    refine ⟨(i, k - i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro p _
    simp

lemma realExp_add (x y : ℝ) : realExp (x + y) = realExp x * realExp y := by
  have hlim_x : Tendsto (fun N => ∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ))
      atTop (𝓝 (realExp x)) :=
    (summable_exp_term x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_y : Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ))
      atTop (𝓝 (realExp y)) :=
    (summable_exp_term y).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_xy : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (realExp (x + y))) :=
    (summable_exp_term (x + y)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hprod_lim : Tendsto (fun N =>
      (∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
      (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)))
      atTop (𝓝 (realExp x * realExp y)) := hlim_x.mul hlim_y
  have hdiff_lim : Tendsto (fun N =>
      (∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
      (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)) -
      ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ))
      atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ,
        |(∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
         (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)) -
         ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ)| ≤
        ((∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
         (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) -
         ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ)) := by
      intro N
      have hsq_prod : ∀ a b : ℝ,
          (∑ i ∈ Finset.range (N + 1), a ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), b ^ j / (j.factorial : ℝ)) =
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (a ^ p.1 / (p.1.factorial : ℝ)) * (b ^ p.2 / (p.2.factorial : ℝ)) := by
        intro a b
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq_prod x y, sum_range_add_pow_div x y N, hsq_prod |x| |y|, sum_range_add_pow_div |x| |y| N]
      let sq := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
      have hsplit : ∀ f : ℕ × ℕ → ℝ,
          ∑ p ∈ sq, f p - ∑ p ∈ sq.filter (fun p => p.1 + p.2 ≤ N), f p =
          ∑ p ∈ sq.filter (fun p => ¬ p.1 + p.2 ≤ N), f p := by
        intro f
        have h := Finset.sum_filter_add_sum_filter_not sq (fun p => p.1 + p.2 ≤ N) f
        linarith
      rw [hsplit, hsplit]
      calc |∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))|
          ≤ ∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              |(x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              (|x| ^ p.1 / (p.1.factorial : ℝ)) * (|y| ^ p.2 / (p.2.factorial : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
              abs_of_pos (factorial_pos_real p.1), abs_of_pos (factorial_pos_real p.2)]
    have hupper : ∀ N : ℕ,
        (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) := by
      intro N
      suffices h : (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) ≤
          ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) by linarith
      have hsq : (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) =
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (|x| ^ p.1 / (p.1.factorial : ℝ)) * (|y| ^ p.2 / (p.2.factorial : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq, sum_range_add_pow_div |x| |y| (2 * N)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hlim_abs : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (realExp (|x| + |y|))) :=
      (summable_exp_term (|x| + |y|)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim_abs2 : Tendsto (fun N => ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (realExp (|x| + |y|))) := by
      have hmono : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
        tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id
      exact (summable_exp_term (|x| + |y|)).hasSum.tendsto_sum_nat.comp hmono
    have hlim_zero : Tendsto (fun N =>
        ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa using hlim_abs2.sub hlim_abs
    refine squeeze_zero_norm (fun N => ?_) hlim_zero
    rw [Real.norm_eq_abs]
    exact le_trans (hbound N) (hupper N)
  have hdiff_lim2 := hprod_lim.sub hlim_xy
  have heq0 : realExp x * realExp y - realExp (x + y) = 0 := tendsto_nhds_unique hdiff_lim2 hdiff_lim
  linarith

lemma realExp_ge_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 ≤ realExp x := by
  have h1 : x ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
  rw [← h1, realExp]
  exact (summable_exp_term x).le_tsum 0 fun k _ => div_nonneg (pow_nonneg hx k) (factorial_pos_real k).le

lemma realExp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ realExp x := by
  rw [realExp]
  have hsum : ∑ k ∈ Finset.range 2, x ^ k / (k.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [← hsum]
  exact (summable_exp_term x).sum_le_tsum (Finset.range 2) fun k _ =>
    div_nonneg (pow_nonneg hx k) (factorial_pos_real k).le

lemma realExp_pos (x : ℝ) : 0 < realExp x := by
  by_cases hx : 0 ≤ x
  · linarith [realExp_ge_one_of_nonneg hx]
  · have hpos : 0 < realExp (-x) := by linarith [realExp_ge_one_of_nonneg (by linarith : 0 ≤ -x)]
    have hmul : realExp x * realExp (-x) = 1 := by rw [← realExp_add, add_neg_cancel, realExp_zero]
    nlinarith

lemma realExp_neg (x : ℝ) : realExp (-x) = (realExp x)⁻¹ := by
  have hmul : realExp x * realExp (-x) = 1 := by rw [← realExp_add, add_neg_cancel, realExp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma realExp_sub (x y : ℝ) : realExp (x - y) = realExp x / realExp y := by
  rw [sub_eq_add_neg, realExp_add, realExp_neg, div_eq_mul_inv]

lemma realExp_mono {x y : ℝ} (h : x ≤ y) : realExp x ≤ realExp y := by
  have h1 : 1 ≤ realExp (y - x) := realExp_ge_one_of_nonneg (sub_nonneg.mpr h)
  have h2 : realExp y = realExp x * realExp (y - x) := by rw [← realExp_add]; ring_nf
  rw [h2]
  nlinarith [realExp_pos x]

/-- Exact order-2 Taylor remainder bound: `|realExp x - (1 + x + x²/2)| ≤ |x|³` for `|x| ≤ 1`. -/
lemma realExp_taylor2_bound {x : ℝ} (hx : |x| ≤ 1) :
    |realExp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hfac : ∀ j : ℕ, 6 * (2 : ℝ) ^ j ≤ ((j + 3).factorial : ℝ) := by
    intro j
    induction j with
    | zero => norm_num [Nat.factorial]
    | succ j ih =>
        rw [pow_succ, show j + 1 + 3 = (j + 3) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have hge2 : (2 : ℝ) ≤ ((j + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 3 + 1)
        have hnn : 0 ≤ 6 * (2 : ℝ) ^ j := by positivity
        calc 6 * ((2 : ℝ) ^ j * 2) = 2 * (6 * (2 : ℝ) ^ j) := by ring
          _ ≤ ((j + 3 + 1 : ℕ) : ℝ) * (6 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_right hge2 hnn
          _ ≤ ((j + 3 + 1 : ℕ) : ℝ) * ((j + 3).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
  have hterm_le6 : ∀ j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤
      (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hpow : |x| ^ (j + 3) ≤ |x| ^ 3 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) 3) (pow_le_one₀ (abs_nonneg x) hx)
    have hden_pos : (0 : ℝ) < 6 * (2 : ℝ) ^ j := mul_pos (by norm_num) (pow_pos (by norm_num) j)
    have hdiv : |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤ |x| ^ 3 / (6 * (2 : ℝ) ^ j) :=
      div_le_div₀ (pow_nonneg (abs_nonneg x) 3) hpow hden_pos (hfac j)
    have heq : |x| ^ 3 / (6 * (2 : ℝ) ^ j) = (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
    exact heq ▸ hdiv
  have hsplit := (summable_exp_term x).sum_add_tsum_nat_add 3
  have hsum3 : ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hsplit
  have htail : realExp x - (1 + x + x ^ 2 / 2) =
      ∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ) := by
    rw [realExp, ← hsplit]; ring
  rw [htail]
  have hsum_abs : Summable (fun j : ℕ => |x| ^ (j + 3) / ((j + 3).factorial : ℝ)) :=
    (summable_nat_add_iff 3).mpr (summable_abs_exp_term x)
  have hgeom6 : Summable (fun j : ℕ => (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_eq : (fun j : ℕ => ‖x ^ (j + 3) / ((j + 3).factorial : ℝ)‖) =
      (fun j : ℕ => |x| ^ (j + 3) / ((j + 3).factorial : ℝ)) := by
    ext j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (factorial_pos_real _)]
  have hsum_norm : Summable (fun j : ℕ => ‖x ^ (j + 3) / ((j + 3).factorial : ℝ)‖) :=
    hnorm_eq.symm ▸ hsum_abs
  have hnorm_le : |∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ)| ≤
      ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) := by
    rw [← Real.norm_eq_abs, ← hnorm_eq]
    exact norm_tsum_le_tsum_norm hsum_norm
  have htsum_le : ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤
      ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j :=
    hsum_abs.tsum_le_tsum hterm_le6 hgeom6
  have hval6 : ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j = |x| ^ 3 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h2]; ring
  have hnn : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  calc |∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ)|
      ≤ ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) := hnorm_le
    _ ≤ ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := htsum_le
    _ = |x| ^ 3 / 3 := hval6
    _ ≤ |x| ^ 3 := by linarith only [hnn]

lemma realExp_taylor1_bound {x : ℝ} (hx : |x| ≤ 1) :
    |realExp x - (1 + x)| ≤ 2 * |x| ^ 2 := by
  have h2 := realExp_taylor2_bound hx
  have h1 : |realExp x - (1 + x)| = |(realExp x - (1 + x + x ^ 2 / 2)) + x ^ 2 / 2| := by
    congr 1; ring
  rw [h1]
  have htri := abs_add_le (realExp x - (1 + x + x ^ 2 / 2)) (x ^ 2 / 2)
  have hsq : |x ^ 2 / 2| = |x| ^ 2 / 2 := by rw [abs_div, abs_pow]; norm_num
  have hnn : 0 ≤ |x| ^ 2 := sq_nonneg |x|
  have hcube : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
  linarith

lemma realExp_continuous : Continuous realExp := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let M := realExp x
  have hM : 0 < M := realExp_pos x
  refine ⟨min 1 (ε / (4 * M)), lt_min one_pos (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : |y - x| ≤ 1 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : |y - x| < ε / (4 * M) := lt_of_lt_of_le hy (min_le_right _ _)
  have hdiff : realExp y - realExp x = M * (realExp (y - x) - 1) := by
    simp only [M]; rw [mul_sub, mul_one, ← realExp_add]; congr 1; ring
  rw [hdiff, abs_mul, abs_of_pos hM]
  have ht := realExp_taylor1_bound h1
  have hsub : |realExp (y - x) - 1| ≤ 3 * |y - x| := by
    have htri := abs_add_le (realExp (y - x) - (1 + (y - x))) (y - x)
    have heq : (realExp (y - x) - (1 + (y - x))) + (y - x) = realExp (y - x) - 1 := by ring
    rw [heq] at htri
    have hsq : |y - x| ^ 2 ≤ |y - x| := by nlinarith [abs_nonneg (y - x)]
    linarith
  have hbound : M * |realExp (y - x) - 1| ≤ 3 * M * |y - x| := by nlinarith
  have hlt : 3 * M * |y - x| < ε := by
    have h4 : 4 * M * |y - x| < ε := by
      have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 4 * M)
      rwa [mul_div_cancel₀ _ (by positivity : (4 * M) ≠ 0)] at this
    nlinarith [abs_nonneg (y - x)]
  linarith

/-- Even hyperbolic cosine Taylor sandwich for the 1D Gaussian variance identity:
for all `x : ℝ` and `0 < t ≤ 1`,
`x² ≤ (realExp (t * x) + realExp (-(t * x)) - 2) / t² ≤ x² + t² * (realExp x + realExp (-x))`. -/
lemma realExp_cosh_sandwich (x : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    x ^ 2 ≤ (realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2 ∧
    (realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2 ≤
      x ^ 2 + t ^ 2 * (realExp x + realExp (-x)) := by
  -- Express realExp u + realExp (-u) = ∑' k, ((u^k + (-u)^k) / k!)
  have hsum_even : ∀ u : ℝ, realExp u + realExp (-u) =
      ∑' k : ℕ, (u ^ k + (-u) ^ k) / (k.factorial : ℝ) := by
    intro u
    rw [realExp, realExp, ← (summable_exp_term u).tsum_add (summable_exp_term (-u))]
    congr 1; ext k; ring
  have hterm_nn : ∀ (u : ℝ) (k : ℕ), 0 ≤ (u ^ k + (-u) ^ k) / (k.factorial : ℝ) := by
    intro u k
    refine div_nonneg ?_ (factorial_pos_real k).le
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [neg_pow, show (-1 : ℝ) ^ (j + j) = 1 by rw [← two_mul, pow_mul]; norm_num]
      have hsq : 0 ≤ u ^ (j + j) := by rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg u) j
      linarith
    · rw [neg_pow, show (-1 : ℝ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      ring_nf; exact le_rfl
  have hsumm_even : ∀ u : ℝ, Summable (fun k : ℕ => (u ^ k + (-u) ^ k) / (k.factorial : ℝ)) := by
    intro u
    convert (summable_exp_term u).add (summable_exp_term (-u)) using 1
    ext k; ring
  have hsplit := (hsumm_even (t * x)).sum_add_tsum_nat_add 4
  have hsum4 : ∑ k ∈ Finset.range 4, ((t * x) ^ k + (-(t * x)) ^ k) / (k.factorial : ℝ) =
      2 + t ^ 2 * x ^ 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum4, ← hsum_even (t * x)] at hsplit
  have htail_eq : realExp (t * x) + realExp (-(t * x)) - 2 - t ^ 2 * x ^ 2 =
      ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) := by
    linarith
  have htail_nn : 0 ≤ ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) :=
    tsum_nonneg fun j => hterm_nn (t * x) (j + 4)
  have htail_ub : ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) ≤
      t ^ 4 * (realExp x + realExp (-x)) := by
    rw [hsum_even x, ← tsum_mul_left]
    have hsumm_shift : Summable (fun j : ℕ => ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ)) :=
      (summable_nat_add_iff 4).mpr (hsumm_even (t * x))
    have hsumm_rhs : Summable (fun j : ℕ => t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ))) :=
      ((summable_nat_add_iff 4).mpr (hsumm_even x)).mul_left _
    have h1 : ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) ≤
        ∑' j : ℕ, t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) := by
      refine hsumm_shift.tsum_le_tsum (fun j => ?_) hsumm_rhs
      have hfac_eq : ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) =
          t ^ (j + 4) * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) := by
        rw [show -(t * x) = t * (-x) by ring, mul_pow, mul_pow]; ring
      rw [hfac_eq]
      have htpow : t ^ (j + 4) ≤ t ^ 4 := by
        rw [pow_add]
        have h1 : t ^ j ≤ 1 := pow_le_one₀ ht0.le ht1
        nlinarith [pow_nonneg ht0.le 4]
      exact mul_le_mul_of_nonneg_right htpow (hterm_nn x (j + 4))
    have h2 : ∑' j : ℕ, t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) ≤
        ∑' k : ℕ, t ^ 4 * ((x ^ k + (-x) ^ k) / (k.factorial : ℝ)) := by
      have hs := ((hsumm_even x).mul_left (t ^ 4)).sum_add_tsum_nat_add 4
      have hnn : 0 ≤ ∑ k ∈ Finset.range 4, t ^ 4 * ((x ^ k + (-x) ^ k) / (k.factorial : ℝ)) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg ht0.le 4) (hterm_nn x k)
      linarith
    exact le_trans h1 h2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  constructor
  · rw [le_div_iff₀ ht2]; linarith
  · rw [div_le_iff₀ ht2]; nlinarith

end RealExp

section DaniellLebesgue

/-- Half-open 1D interval indicator `1_{[a, b)}`. -/
noncomputable def box1 (a b x : ℝ) : ℝ := if a ≤ x ∧ x < b then 1 else 0

/-- Half-open `n`-dimensional box `∏_t [lo t, hi t)`. -/
structure Box (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  le : ∀ t : Fin n, lo t ≤ hi t

/-- Indicator function of a half-open `n`-dimensional box. -/
noncomputable def boxInd {n : ℕ} (B : Box n) (y : Fin n → ℝ) : ℝ :=
  ∏ t : Fin n, box1 (B.lo t) (B.hi t) (y t)

/-- Elementary Euclidean volume of a half-open `n`-dimensional box. -/
def boxVol {n : ℕ} (B : Box n) : ℝ :=
  ∏ t : Fin n, (B.hi t - B.lo t)

lemma box1_nonneg (a b x : ℝ) : 0 ≤ box1 a b x := by
  unfold box1; split_ifs <;> norm_num

lemma boxInd_nonneg {n : ℕ} (B : Box n) (y : Fin n → ℝ) : 0 ≤ boxInd B y :=
  Finset.prod_nonneg fun _t _ => box1_nonneg _ _ _

lemma boxInd_le_one {n : ℕ} (B : Box n) (y : Fin n → ℝ) : boxInd B y ≤ 1 := by
  refine Finset.prod_le_one (fun _t _ => box1_nonneg _ _ _) fun _t _ => ?_
  unfold box1; split_ifs <;> norm_num

lemma boxVol_nonneg {n : ℕ} (B : Box n) : 0 ≤ boxVol B :=
  Finset.prod_nonneg fun t _ => sub_nonneg.mpr (B.le t)

/-- Evaluation of a step function representation `L : List (ℝ × Box n)`. -/
noncomputable def evalStep {n : ℕ} (L : List (ℝ × Box n)) (y : Fin n → ℝ) : ℝ :=
  (L.map fun p => p.1 * boxInd p.2 y).sum

/-- Elementary integral of a step function representation `L : List (ℝ × Box n)`. -/
def stepInt {n : ℕ} (L : List (ℝ × Box n)) : ℝ :=
  (L.map fun p => p.1 * boxVol p.2).sum

lemma evalStep_nil {n : ℕ} (y : Fin n → ℝ) : evalStep ([] : List (ℝ × Box n)) y = 0 := rfl
lemma stepInt_nil {n : ℕ} : stepInt ([] : List (ℝ × Box n)) = 0 := rfl

lemma evalStep_append {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (L₁ ++ L₂) y = evalStep L₁ y + evalStep L₂ y := by
  simp [evalStep, List.map_append, List.sum_append]

lemma stepInt_append {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) :
    stepInt (L₁ ++ L₂) = stepInt L₁ + stepInt L₂ := by
  simp [stepInt, List.map_append, List.sum_append]

def scaleStep {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) : List (ℝ × Box n) :=
  L.map fun p => (c * p.1, p.2)

lemma evalStep_scale {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (scaleStep c L) y = c * evalStep L y := by
  induction L with
  | nil => simp [evalStep, scaleStep]
  | cons p L ih => simp [evalStep, scaleStep, mul_assoc, mul_add] at ih ⊢; linarith

lemma stepInt_scale {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) :
    stepInt (scaleStep c L) = c * stepInt L := by
  induction L with
  | nil => simp [stepInt, scaleStep]
  | cons p L ih => simp [stepInt, scaleStep, mul_assoc, mul_add] at ih ⊢; linarith

/-- 1D step-function positivity by strong induction on the cardinality of the endpoint set. -/
lemma stepInt1_nonneg_aux :
    ∀ (k : ℕ) (s : Finset ℝ), s.card ≤ k →
      ∀ (L : List (ℝ × Box 1)),
        (∀ p ∈ L, p.2.lo 0 ∈ s ∧ p.2.hi 0 ∈ s) →
        (∀ x : ℝ, 0 ≤ evalStep L (fun _ => x)) →
        0 ≤ stepInt L
  | 0, s, hs, L, hL_mem, _ => by
      have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      cases L with
      | nil => simp [stepInt]
      | cons p L =>
          exfalso
          have hmem := (hL_mem p List.mem_cons_self).1
          rw [hs_empty] at hmem; exact Finset.notMem_empty _ hmem
  | k + 1, s, hs, L, hL_mem, hL_nn => by
      by_cases hcard : s.card ≤ 1
      · -- All boxes have lo = hi, hence volume 0
        have hzero : stepInt L = 0 := by
          have hsub : ∀ p ∈ L, p.1 * boxVol p.2 = 0 := by
            intro p hp
            have h1 := (hL_mem p hp).1
            have h2 := (hL_mem p hp).2
            have heq : p.2.lo 0 = p.2.hi 0 := Finset.card_le_one.mp hcard _ h1 _ h2
            simp [boxVol, heq]
          clear hL_nn hL_mem hs hcard
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [stepInt, List.map_cons, List.sum_cons]
              rw [hsub p List.mem_cons_self, zero_add]
              exact ih fun q hq => hsub q (List.mem_cons_of_mem _ hq)
        linarith
      · have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        let p₀ := s.min' hs_ne
        have hp₀_mem : p₀ ∈ s := Finset.min'_mem s hs_ne
        let s' := s.erase p₀
        have hs'_eq : s'.card = s.card - 1 := Finset.card_erase_of_mem hp₀_mem
        have hs'_card : s'.card ≤ k := by omega
        have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
        let p₁ := s'.min' hs'_ne
        have hp₁_mem : p₁ ∈ s' := Finset.min'_mem s' hs'_ne
        have hp₀_lt_p₁ : p₀ < p₁ := by
          have hle : p₀ ≤ p₁ := Finset.min'_le s p₁ (Finset.mem_of_mem_erase hp₁_mem)
          have hne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_mem).1
          exact lt_of_le_of_ne hle hne.symm
        let shiftBox1 (p : ℝ × Box 1) : List (ℝ × Box 1) :=
          if h : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then
            if h1 : p₁ ≤ p.2.hi 0 then [(p.1, ⟨fun _ => p₁, p.2.hi, fun t => by fin_cases t; exact h1⟩)]
            else []
          else if p.2.lo 0 = p₀ then [] else [p]
        let L' : List (ℝ × Box 1) := L.flatMap shiftBox1
        let c₀ : ℝ := (L.map fun p => if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0).sum
        have hc₀_eq : c₀ = evalStep L (fun _ => (p₀ + p₁) / 2) := by
          have hpt : ∀ p ∈ L, (if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0) =
              p.1 * boxInd p.2 (fun _ => (p₀ + p₁) / 2) := by
            intro p hp
            have hlo_mem := (hL_mem p hp).1
            have hhi_mem := (hL_mem p hp).2
            have hlo_ge : p₀ ≤ p.2.lo 0 := Finset.min'_le s _ hlo_mem
            simp only [boxInd, Fin.prod_univ_one, box1]
            by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
            · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
              rw [if_pos hcond, if_pos ⟨by linarith, by linarith⟩, mul_one]
            · rw [if_neg hcond]
              have hnot : ¬(p.2.lo 0 ≤ (p₀ + p₁) / 2 ∧ (p₀ + p₁) / 2 < p.2.hi 0) := by
                rintro ⟨h1, h2⟩
                apply hcond
                have hlo_eq : p.2.lo 0 = p₀ := by
                  by_contra hne
                  have hge : p₁ ≤ p.2.lo 0 :=
                    Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨hne, hlo_mem⟩)
                  linarith
                exact ⟨hlo_eq, by linarith⟩
              rw [if_neg hnot, mul_zero]
          clear hL_nn hs hcard
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [c₀, evalStep, List.map_cons, List.sum_cons]
              rw [hpt p List.mem_cons_self, ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                (fun q hq => hpt q (List.mem_cons_of_mem _ hq))]
              rfl
        have hc₀_nn : 0 ≤ c₀ := hc₀_eq ▸ hL_nn ((p₀ + p₁) / 2)
        have hstep_split : stepInt L = c₀ * (p₁ - p₀) + stepInt L' := by
          have hone : ∀ p ∈ L, p.1 * boxVol p.2 =
              (if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0) * (p₁ - p₀) +
              stepInt (shiftBox1 p) := by
            intro p hp
            have hhi_mem := (hL_mem p hp).2
            by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
            · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
              dsimp only [shiftBox1]
              rw [dif_pos hcond, dif_pos hhi_ge, if_pos hcond]
              simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, boxVol, Fin.prod_univ_one, hcond.1]
              ring
            · by_cases hlo : p.2.lo 0 = p₀
              · have hhi_eq : p.2.hi 0 = p₀ := le_antisymm (not_lt.mp fun h => hcond ⟨hlo, h⟩) (hlo ▸ p.2.le 0)
                dsimp only [shiftBox1]
                rw [dif_neg hcond, if_pos hlo, if_neg hcond]
                simp [stepInt, boxVol, hlo, hhi_eq]
              · dsimp only [shiftBox1]
                rw [dif_neg hcond, if_neg hlo, if_neg hcond]
                simp [stepInt]
          clear hL_nn hc₀_eq hc₀_nn hs hcard
          induction L with
          | nil => simp [stepInt, c₀, L']
          | cons p L ih =>
              simp only [stepInt, c₀, L', List.map_cons, List.sum_cons, List.flatMap_cons,
                List.map_append, List.sum_append, add_mul]
              have h1 := hone p List.mem_cons_self
              have h2 := ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                (fun q hq => hone q (List.mem_cons_of_mem _ hq))
              simp only [stepInt] at h1 h2
              linarith
        have hL'_mem : ∀ q ∈ L', q.2.lo 0 ∈ s' ∧ q.2.hi 0 ∈ s' := by
          intro q hq
          rcases List.mem_flatMap.mp hq with ⟨p, hpL, hqp⟩
          have hlo_m := (hL_mem p hpL).1
          have hhi_m := (hL_mem p hpL).2
          simp only [shiftBox1] at hqp
          split_ifs at hqp with hcond h1 hlo
          · simp only [List.mem_singleton] at hqp
            subst hqp
            exact ⟨hp₁_mem, Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_m⟩⟩
          · simp at hqp
          · simp at hqp
          · simp only [List.mem_singleton] at hqp
            subst hqp
            have hlo_gt : p₀ < q.2.lo 0 := lt_of_le_of_ne (Finset.min'_le s _ hlo_m) (Ne.symm hlo)
            have hhi_gt : p₀ < q.2.hi 0 := lt_of_lt_of_le hlo_gt (q.2.le 0)
            exact ⟨Finset.mem_erase.mpr ⟨hlo, hlo_m⟩, Finset.mem_erase.mpr ⟨ne_of_gt hhi_gt, hhi_m⟩⟩
        have hL'_nn : ∀ x : ℝ, 0 ≤ evalStep L' (fun _ => x) := by
          intro x
          by_cases hx : x < p₁
          · have h0 : evalStep L' (fun _ => x) = 0 := by
              have hall0 : ∀ q ∈ L', q.1 * boxInd q.2 (fun _ => x) = 0 := by
                intro q hq
                have hlo_ge : p₁ ≤ q.2.lo 0 := Finset.min'_le s' _ (hL'_mem q hq).1
                simp only [boxInd, Fin.prod_univ_one, box1]
                rw [if_neg (by intro h; linarith), mul_zero]
              have hsum0 : ∀ (M : List (ℝ × Box 1)),
                  (∀ q ∈ M, q.1 * boxInd q.2 (fun _ => x) = 0) → evalStep M (fun _ => x) = 0 := by
                intro M hM
                induction M with
                | nil => rfl
                | cons q M ih =>
                    simp only [evalStep, List.map_cons, List.sum_cons]
                    rw [hM q List.mem_cons_self, zero_add]
                    exact ih fun r hr => hM r (List.mem_cons_of_mem _ hr)
              exact hsum0 L' hall0
            linarith
          · push_neg at hx
            have heq : evalStep L' (fun _ => x) = evalStep L (fun _ => x) := by
              have hone : ∀ p ∈ L, evalStep (shiftBox1 p) (fun _ => x) = p.1 * boxInd p.2 (fun _ => x) := by
                intro p hp
                have hhi_mem := (hL_mem p hp).2
                by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
                · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                    Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
                  dsimp only [shiftBox1]
                  rw [dif_pos hcond, dif_pos hhi_ge]
                  simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, boxInd, Fin.prod_univ_one, box1, hcond.1]
                  have h1 : (p₁ ≤ x ∧ x < p.2.hi 0) ↔ (p₀ ≤ x ∧ x < p.2.hi 0) :=
                    ⟨fun h => ⟨le_trans hp₀_lt_p₁.le h.1, h.2⟩, fun h => ⟨hx, h.2⟩⟩
                  by_cases hb : p₁ ≤ x ∧ x < p.2.hi 0
                  · rw [if_pos hb, if_pos (h1.mp hb)]
                  · rw [if_neg hb, if_neg (mt h1.mpr hb)]
                · by_cases hlo : p.2.lo 0 = p₀
                  · have hhi_eq : p.2.hi 0 = p₀ :=
                      le_antisymm (not_lt.mp fun h => hcond ⟨hlo, h⟩) (hlo ▸ p.2.le 0)
                    dsimp only [shiftBox1]
                    rw [dif_neg hcond, if_pos hlo]
                    simp only [evalStep, List.map_nil, List.sum_nil, boxInd, Fin.prod_univ_one,
                      box1, hlo, hhi_eq]
                    rw [if_neg (by rintro ⟨h1, h2⟩; linarith), mul_zero]
                  · dsimp only [shiftBox1]
                    rw [dif_neg hcond, if_neg hlo]
                    simp [evalStep]
              clear hL_nn hc₀_eq hc₀_nn hstep_split hL'_mem hs hcard
              induction L with
              | nil => rfl
              | cons p L ih =>
                  simp only [L', List.flatMap_cons]
                  rw [evalStep_append, hone p List.mem_cons_self]
                  simp only [evalStep, List.map_cons, List.sum_cons]
                  congr 1
                  exact ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                    (fun q hq => hone q (List.mem_cons_of_mem _ hq))
            rw [heq]; exact hL_nn x
        have hL'_int_nn : 0 ≤ stepInt L' :=
          stepInt1_nonneg_aux k s' hs'_card L' hL'_mem hL'_nn
        rw [hstep_split]
        nlinarith

/-- Master positivity theorem for `n`-dimensional step functions:
`(∀ y, 0 ≤ evalStep L y) → 0 ≤ stepInt L` (by induction on `n`). -/
lemma stepInt_nonneg_of_eval_nonneg :
    ∀ {n : ℕ} (L : List (ℝ × Box n)), (∀ y : Fin n → ℝ, 0 ≤ evalStep L y) → 0 ≤ stepInt L
  | 0, L, hnn => by
      have hEq : stepInt L = evalStep L Fin.elim0 := by
        induction L with
        | nil => rfl
        | cons p L _ih =>
            simp only [stepInt, evalStep, List.map_cons, List.sum_cons, boxVol, boxInd,
              Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [hEq]; exact hnn Fin.elim0
  | 1, L, hnn => by
      classical
      let s : Finset ℝ := (L.flatMap fun p => [p.2.lo 0, p.2.hi 0]).toFinset
      refine stepInt1_nonneg_aux s.card s le_rfl L (fun p hp => ?_) (fun x => hnn (fun _ => x))
      constructor <;> exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
  | n + 2, L, hnn => by
      let tailBox (B : Box (n + 2)) : Box (n + 1) :=
        ⟨fun t => B.lo t.succ, fun t => B.hi t.succ, fun t => B.le t.succ⟩
      let headBox (B : Box (n + 2)) : Box 1 :=
        ⟨fun _ => B.lo 0, fun _ => B.hi 0, fun _ => B.le 0⟩
      let L_head : List (ℝ × Box 1) := L.map fun p => (p.1 * boxVol (tailBox p.2), headBox p.2)
      have hhead_nn : ∀ x : ℝ, 0 ≤ evalStep L_head (fun _ => x) := by
        intro x
        let L_tail : List (ℝ × Box (n + 1)) :=
          L.map fun p => (p.1 * box1 (p.2.lo 0) (p.2.hi 0) x, tailBox p.2)
        have htail_nn : ∀ y : Fin (n + 1) → ℝ, 0 ≤ evalStep L_tail y := by
          intro y
          have hEq : evalStep L_tail y = evalStep L (Fin.cons x y) := by
            clear hnn
            induction L with
            | nil => rfl
            | cons p L ih =>
                simp only [L_tail, evalStep, List.map_cons, List.sum_cons] at ih ⊢
                rw [ih]
                congr 1
                simp only [boxInd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, tailBox]
                ring
          rw [hEq]; exact hnn (Fin.cons x y)
        have htail_int : stepInt L_tail = evalStep L_head (fun _ => x) := by
          clear hnn htail_nn
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [L_tail, L_head, stepInt, evalStep, List.map_cons, List.sum_cons,
                boxInd, Fin.prod_univ_one, headBox] at ih ⊢
              rw [ih]; ring
        rw [← htail_int]
        exact stepInt_nonneg_of_eval_nonneg L_tail htail_nn
      have hstep_eq : stepInt L = stepInt L_head := by
        have hvol_split : ∀ B : Box (n + 2), boxVol B = boxVol (tailBox B) * boxVol (headBox B) := by
          intro B
          simp only [boxVol, headBox, tailBox, Fin.prod_univ_one]
          rw [Fin.prod_univ_succ, mul_comm]
        clear hnn hhead_nn
        induction L with
        | nil => rfl
        | cons p L ih =>
            simp only [L_head, stepInt, List.map_cons, List.sum_cons] at ih ⊢
            rw [ih, hvol_split p.2, mul_assoc]
      rw [hstep_eq]
      exact stepInt_nonneg_of_eval_nonneg L_head (fun z => by
        have hz : z = fun _ => z 0 := funext fun i => by fin_cases i; rfl
        rw [hz]; exact hhead_nn (z 0))

lemma stepInt_le_of_eval_le {n : ℕ} {L₁ L₂ : List (ℝ × Box n)}
    (h : ∀ y, evalStep L₁ y ≤ evalStep L₂ y) : stepInt L₁ ≤ stepInt L₂ := by
  have hnn : ∀ y, 0 ≤ evalStep (L₂ ++ scaleStep (-1) L₁) y := fun y => by
    rw [evalStep_append, evalStep_scale]; linarith [h y]
  have hi := stepInt_nonneg_of_eval_nonneg _ hnn
  rw [stepInt_append, stepInt_scale] at hi
  linarith

lemma stepInt_eq_of_eval_eq {n : ℕ} {L₁ L₂ : List (ℝ × Box n)}
    (h : ∀ y, evalStep L₁ y = evalStep L₂ y) : stepInt L₁ = stepInt L₂ :=
  le_antisymm (stepInt_le_of_eval_le fun y => (h y).le) (stepInt_le_of_eval_le fun y => (h y).ge)

/-- Exact Daniell–Lebesgue outer/upper integral on `ℝⁿ := Fin n → ℝ`. -/
noncomputable def upperInt {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  sInf { v : ℝ≥0∞ | ∃ (c : ℕ → ℝ) (B : ℕ → Box n),
    (∀ k, 0 ≤ c k) ∧
    (∀ y, f y ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) ∧
    v = ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) }

lemma upperInt_mono {n : ℕ} {f g : (Fin n → ℝ) → ℝ≥0∞} (h : ∀ y, f y ≤ g y) :
    upperInt f ≤ upperInt g := by
  refine sInf_le_sInf ?_
  rintro v ⟨c, B, hc, hcov, rfl⟩
  exact ⟨c, B, hc, fun y => le_trans (h y) (hcov y), rfl⟩

lemma upperInt_zero {n : ℕ} : upperInt (fun _ : Fin n → ℝ => (0 : ℝ≥0∞)) = 0 := by
  refine le_antisymm ?_ (zero_le _)
  refine sInf_le ⟨fun _ => 0, fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩,
    fun _ => le_rfl, fun _ => zero_le _, by simp⟩

lemma upperInt_boxInd_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Box n) :
    upperInt (fun y => ENNReal.ofReal (c * boxInd B y)) ≤ ENNReal.ofReal (c * boxVol B) := by
  refine sInf_le ⟨fun k => if k = 0 then c else 0, fun _ => B,
    fun k => by dsimp only; split_ifs <;> [exact hc; exact le_rfl], fun y => ?_, ?_⟩
  · rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  · rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]

/-- Explicit Cantor bijection `ℕ × ℕ ≃ ℕ` for product covers. -/
def natProdEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := Nat.pair p.1 p.2
  invFun n := Nat.unpair n
  left_inv p := Nat.unpair_pair p.1 p.2
  right_inv n := Nat.pair_unpair n

lemma tsum_interleave_ennreal (a b : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, (if k % 2 = 0 then a (k / 2) else b (k / 2)) = (∑' k : ℕ, a k) + (∑' k : ℕ, b k) := by
  let f : ℕ → ℝ≥0∞ := fun k => if k % 2 = 0 then a (k / 2) else b (k / 2)
  have h2N : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f k =
      (∑ k ∈ Finset.range N, a k) + (∑ k ∈ Finset.range N, b k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ, Finset.sum_range_succ]
        have hf1 : f (2 * N) = a N := by dsimp only [f]; simp
        have hf2 : f (2 * N + 1) = b N := by
          dsimp only [f]
          rw [if_neg (by omega), show (2 * N + 1) / 2 = N by omega]
        rw [hf1, hf2]
        abel
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M => ?_
    have hle : ∑ k ∈ Finset.range M, f k ≤ ∑ k ∈ Finset.range (2 * M), f k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [h2N M] at hle
    exact le_trans hle (add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _))
  · rw [ENNReal.tsum_eq_iSup_nat (f := a), ENNReal.tsum_eq_iSup_nat (f := b)]
    rw [ENNReal.iSup_add]
    refine iSup_le fun N => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun M => ?_
    let K := max N M
    have h1 : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range K, a k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left N M))
    have h2 : ∑ k ∈ Finset.range M, b k ≤ ∑ k ∈ Finset.range K, b k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right N M))
    calc (∑ k ∈ Finset.range N, a k) + (∑ k ∈ Finset.range M, b k)
        ≤ (∑ k ∈ Finset.range K, a k) + (∑ k ∈ Finset.range K, b k) := add_le_add h1 h2
      _ = ∑ k ∈ Finset.range (2 * K), f k := (h2N K).symm
      _ ≤ ∑' k : ℕ, f k := ENNReal.sum_le_tsum _

lemma upperInt_add_le {n : ℕ} (f g : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f y + g y) ≤ upperInt f + upperInt g := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hf_lt : upperInt f < ⊤ := lt_of_le_of_lt le_self_add htop
  have hg_lt : upperInt g < ⊤ := lt_of_le_of_lt le_add_self htop
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  obtain ⟨vf, ⟨cf, Bf, hcf, hcovf, rfl⟩, hvf⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hf_lt.ne hε2.ne')
  obtain ⟨vg, ⟨cg, Bg, hcg, hcovg, rfl⟩, hvg⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hg_lt.ne hε2.ne')
  let c : ℕ → ℝ := fun k => if k % 2 = 0 then cf (k / 2) else cg (k / 2)
  let B : ℕ → Box n := fun k => if k % 2 = 0 then Bf (k / 2) else Bg (k / 2)
  have hc : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> [exact hcf _; exact hcg _]
  have hcov : ∀ y, f y + g y ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    have heq : (∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) =
        (∑' k : ℕ, ENNReal.ofReal (cf k * boxInd (Bf k) y)) +
        (∑' k : ℕ, ENNReal.ofReal (cg k * boxInd (Bg k) y)) := by
      rw [← tsum_interleave_ennreal]
      congr 1; ext k; dsimp [c, B]; split_ifs <;> rfl
    rw [heq]
    exact add_le_add (hcovf y) (hcovg y)
  have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      (∑' k : ℕ, ENNReal.ofReal (cf k * boxVol (Bf k))) +
      (∑' k : ℕ, ENNReal.ofReal (cg k * boxVol (Bg k))) := by
    rw [← tsum_interleave_ennreal]
    congr 1; ext k; dsimp [c, B]; split_ifs <;> rfl
  have hle : upperInt (fun y => f y + g y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    sInf_le ⟨c, B, hc, hcov, rfl⟩
  rw [hvol] at hle
  have hε_split : (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 = (ε : ℝ≥0∞) := ENNReal.add_halves _
  calc upperInt (fun y => f y + g y)
      ≤ (∑' k : ℕ, ENNReal.ofReal (cf k * boxVol (Bf k))) +
        (∑' k : ℕ, ENNReal.ofReal (cg k * boxVol (Bg k))) := hle
    _ ≤ (upperInt f + (ε : ℝ≥0∞) / 2) + (upperInt g + (ε : ℝ≥0∞) / 2) :=
        add_le_add hvf.le hvg.le
    _ = upperInt f + upperInt g + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = upperInt f + upperInt g + (ε : ℝ≥0∞) := by rw [hε_split]

lemma upperInt_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, upperInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [upperInt_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact le_trans (upperInt_add_le _ _) (add_le_add le_rfl ih)

lemma upperInt_smul_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ENNReal.ofReal a * f y) ≤ ENNReal.ofReal a * upperInt f := by
  by_cases ha0 : a = 0
  · subst ha0; simp [upperInt_zero]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases htop : upperInt f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal a :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right htop hδ.ne')
  have hle : upperInt (fun y => ENNReal.ofReal a * f y) ≤
      ∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxVol (B k)) := by
    refine sInf_le ⟨fun k => a * c k, B, fun k => mul_nonneg ha (hc k), fun y => ?_, rfl⟩
    calc ENNReal.ofReal a * f y
        ≤ ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) :=
          mul_le_mul_right (hcov y) _
      _ = ∑' k : ℕ, ENNReal.ofReal a * ENNReal.ofReal (c k * boxInd (B k) y) :=
          (ENNReal.tsum_mul_left).symm
      _ = ∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxInd (B k) y) := by
          congr 1; ext k; rw [← ENNReal.ofReal_mul ha, mul_assoc]
  have hvol : (∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxVol (B k))) =
      ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
    rw [← ENNReal.tsum_mul_left]
    congr 1; ext k; rw [← ENNReal.ofReal_mul ha, mul_assoc]
  rw [hvol] at hle
  calc upperInt (fun y => ENNReal.ofReal a * f y)
      ≤ ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := hle
    _ ≤ ENNReal.ofReal a * (upperInt f + (ε : ℝ≥0∞) / ENNReal.ofReal a) :=
        mul_le_mul_right hv.le _
    _ = ENNReal.ofReal a * upperInt f + ENNReal.ofReal a * ((ε : ℝ≥0∞) / ENNReal.ofReal a) :=
        mul_add _ _ _
    _ = ENNReal.ofReal a * upperInt f + (ε : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel ha_ne ENNReal.ofReal_ne_top]

lemma upperInt_smul_eq {n : ℕ} {a : ℝ} (ha : 0 < a) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ENNReal.ofReal a * f y) = ENNReal.ofReal a * upperInt f := by
  refine le_antisymm (upperInt_smul_le ha.le f) ?_
  have h := upperInt_smul_le (inv_nonneg.mpr ha.le) (fun y => ENNReal.ofReal a * f y)
  have heq : (fun y => ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * f y)) = f := by
    ext y
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul]
  rw [heq] at h
  have hmul := mul_le_mul_right h (ENNReal.ofReal a)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul] at hmul

/-- Translate a box by `a : Fin n → ℝ`. -/
def shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) : Box n :=
  ⟨fun t => B.lo t + a t, fun t => B.hi t + a t, fun t => by linarith [B.le t]⟩

lemma boxInd_shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) (y : Fin n → ℝ) :
    boxInd (shiftBox a B) y = boxInd B (fun t => y t - a t) := by
  simp only [boxInd, shiftBox, box1]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hiff : (B.lo t + a t ≤ y t ∧ y t < B.hi t + a t) ↔ (B.lo t ≤ y t - a t ∧ y t - a t < B.hi t) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases h : B.lo t + a t ≤ y t ∧ y t < B.hi t + a t
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma boxVol_shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) : boxVol (shiftBox a B) = boxVol B := by
  simp only [boxVol, shiftBox]
  exact Finset.prod_congr rfl fun t _ => by ring

lemma upperInt_translate {n : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (fun t => y t - a t)) = upperInt f := by
  have hle : ∀ (b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞),
      upperInt (fun y => g (fun t => y t - b t)) ≤ upperInt g := by
    intro b g
    refine sInf_le_sInf ?_
    rintro v ⟨c, B, hc, hcov, rfl⟩
    refine ⟨c, fun k => shiftBox b (B k), hc, fun y => ?_, ?_⟩
    · simpa [boxInd_shiftBox] using hcov (fun t => y t - b t)
    · simp [boxVol_shiftBox]
  refine le_antisymm (hle a f) ?_
  have h := hle (-a) (fun y => f (fun t => y t - a t))
  convert h using 1
  congr 1; ext y; congr 1; ext t; simp

/-- Scale a box by `s > 0`. -/
def dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) : Box n :=
  ⟨fun t => s * B.lo t, fun t => s * B.hi t, fun t => mul_le_mul_of_nonneg_left (B.le t) hs.le⟩

lemma boxInd_dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) (y : Fin n → ℝ) :
    boxInd (dilateBox hs B) y = boxInd B (fun t => s⁻¹ * y t) := by
  simp only [boxInd, dilateBox, box1]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hiff : (s * B.lo t ≤ y t ∧ y t < s * B.hi t) ↔
      (B.lo t ≤ s⁻¹ * y t ∧ s⁻¹ * y t < B.hi t) := by
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hs)
        rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
    · rintro ⟨h1, h2⟩
      constructor
      · have := mul_le_mul_of_nonneg_left h1 hs.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left h2 hs
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  by_cases h : s * B.lo t ≤ y t ∧ y t < s * B.hi t
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma boxVol_dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) :
    boxVol (dilateBox hs B) = s ^ n * boxVol B := by
  simp only [boxVol, dilateBox]
  calc ∏ t : Fin n, (s * B.hi t - s * B.lo t)
      = ∏ t : Fin n, (s * (B.hi t - B.lo t)) := Finset.prod_congr rfl fun t _ => by ring
    _ = (∏ _t : Fin n, s) * ∏ t : Fin n, (B.hi t - B.lo t) := Finset.prod_mul_distrib
    _ = s ^ n * ∏ t : Fin n, (B.hi t - B.lo t) := by simp

lemma upperInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (fun t => s * y t)) = ENNReal.ofReal ((s⁻¹) ^ n) * upperInt f := by
  have hle : ∀ {r : ℝ} (hr : 0 < r) (g : (Fin n → ℝ) → ℝ≥0∞),
      upperInt (fun y => g (fun t => r * y t)) ≤ ENNReal.ofReal ((r⁻¹) ^ n) * upperInt g := by
    intro r hr g
    by_cases htop : upperInt g = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hr) n)).ne']
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hrn_pos : 0 < (r⁻¹) ^ n := pow_pos (inv_pos.mpr hr) n
    have hrn_ne : ENNReal.ofReal ((r⁻¹) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr hrn_pos).ne'
    have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal ((r⁻¹) ^ n) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right htop hδ.ne')
    have h1 : upperInt (fun y => g (fun t => r * y t)) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (dilateBox (inv_pos.mpr hr) (B k))) := by
      refine sInf_le ⟨c, fun k => dilateBox (inv_pos.mpr hr) (B k), hc, fun y => ?_, rfl⟩
      simpa [boxInd_dilateBox, inv_inv] using hcov (fun t => r * y t)
    have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (dilateBox (inv_pos.mpr hr) (B k)))) =
        ENNReal.ofReal ((r⁻¹) ^ n) * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext k
      rw [boxVol_dilateBox, ← ENNReal.ofReal_mul hrn_pos.le]
      congr 1; ring
    rw [hvol] at h1
    calc upperInt (fun y => g (fun t => r * y t))
        ≤ ENNReal.ofReal ((r⁻¹) ^ n) * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := h1
      _ ≤ ENNReal.ofReal ((r⁻¹) ^ n) * (upperInt g + (ε : ℝ≥0∞) / ENNReal.ofReal ((r⁻¹) ^ n)) :=
          mul_le_mul_right hv.le _
      _ = ENNReal.ofReal ((r⁻¹) ^ n) * upperInt g + (ε : ℝ≥0∞) := by
          rw [mul_add, ENNReal.mul_div_cancel hrn_ne ENNReal.ofReal_ne_top]
  refine le_antisymm (hle hs f) ?_
  have h2 := hle (inv_pos.mpr hs) (fun y => f (fun t => s * y t))
  have heq : (fun y : Fin n → ℝ => f (fun t => s * (s⁻¹ * y t))) = f := by
    ext y; congr 1; ext t; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [heq, inv_inv] at h2
  have hmul := mul_le_mul_right h2 (ENNReal.ofReal ((s⁻¹) ^ n))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs.le) n), ← mul_pow,
    inv_mul_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Continuous enlargement of box volume: for any box `B` and `δ > 0`, there exists `η > 0`
such that enlarging `hi` by `η` in every coordinate increases `boxVol` by at most `δ`. -/
lemma exists_enlarge_boxVol_le {n : ℕ} (B : Box n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, (∏ t : Fin n, (B.hi t - B.lo t + η)) ≤ boxVol B + δ := by
  have hcont : Continuous (fun η : ℝ => ∏ t : Fin n, (B.hi t - B.lo t + η)) :=
    continuous_finset_prod _ fun t _ => continuous_const.add continuous_id
  have h0 : (∏ t : Fin n, (B.hi t - B.lo t + (0 : ℝ))) = boxVol B := by simp [boxVol]
  have hlim : Tendsto (fun η : ℝ => ∏ t : Fin n, (B.hi t - B.lo t + η)) (𝓝 0) (𝓝 (boxVol B)) := by
    rw [← h0]; exact hcont.continuousAt
  rw [Metric.tendsto_nhds_nhds] at hlim
  obtain ⟨r, hr, hball⟩ := hlim δ hδ
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hdist := hball (show dist (r / 2) 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).2]

lemma upperInt_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (-y)) = upperInt f := by
  have hle : ∀ g : (Fin n → ℝ) → ℝ≥0∞, upperInt (fun y => g (-y)) ≤ upperInt g := by
    intro g
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right htop.ne hε2.ne')
    -- For each k, enlarge negated box [-hi, -lo] to [-hi, -lo + η_k) with excess ≤ (ε/4) * (1/2)^k / (c k + 1)
    have hη_ex : ∀ k : ℕ, ∃ η > 0,
        (∏ t : Fin n, ((B k).hi t - (B k).lo t + η)) ≤
          boxVol (B k) + ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
      intro k
      have hpos : 0 < ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε
        have hck : 0 < c k + 1 := by linarith [hc k]
        positivity
      exact exists_enlarge_boxVol_le (B k) hpos
    choose η hη_pos hη_vol using hη_ex
    let B' : ℕ → Box n := fun k =>
      ⟨fun t => -(B k).hi t, fun t => -(B k).lo t + η k,
        fun t => by linarith [(B k).le t, hη_pos k]⟩
    have hcov' : ∀ y, g (-y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B' k) y) := by
      intro y
      refine le_trans (hcov (-y)) (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hc k)
      refine Finset.prod_le_prod (fun t _ => box1_nonneg _ _ _) fun t _ => ?_
      simp only [box1, B', Pi.neg_apply]
      by_cases h : (B k).lo t ≤ -y t ∧ -y t < (B k).hi t
      · rw [if_pos h, if_pos ⟨by linarith, by linarith [hη_pos k]⟩]
      · rw [if_neg h]; split_ifs <;> norm_num
    have h1 : upperInt (fun y => g (-y)) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) :=
      sInf_le ⟨c, B', hc, hcov', rfl⟩
    have hvol_k : ∀ k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) ≤
        ENNReal.ofReal (c k * boxVol (B k)) + ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ENNReal.ofReal_add (mul_nonneg (hc k) (boxVol_nonneg _))
        (by have hεr : (0 : ℝ) < (ε : ℝ) := hε; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbv : boxVol (B' k) = ∏ t : Fin n, ((B k).hi t - (B k).lo t + η k) := by
        simp only [boxVol, B']; exact Finset.prod_congr rfl fun t _ => by ring
      rw [hbv]
      have hmul := mul_le_mul_of_nonneg_left (hη_vol k) (hc k)
      have hfrac : c k * (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1)) ≤
          ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε
        have hck : 0 < c k + 1 := by linarith [hc k]
        have hnum : 0 ≤ ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := by positivity
        rw [mul_div_assoc', div_le_iff₀ hck]
        nlinarith [hc k]
      linarith
    have hgeom_sum : (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) =
        (ε : ℝ≥0∞) / 2 := by
      have hsumm : Summable (fun k : ℕ => ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hnn : ∀ k : ℕ, 0 ≤ ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := fun k => by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε; positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have hval : ((ε : ℝ) / 4) * (1 - (1 / 2 : ℝ))⁻¹ = (ε : ℝ) / 2 := by ring
      rw [hval, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp [ENNReal.ofReal_coe_nnreal]
    calc upperInt (fun y => g (-y))
        ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) := h1
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal (c k * boxVol (B k)) +
            ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) := ENNReal.tsum_le_tsum hvol_k
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) := ENNReal.tsum_add
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + (ε : ℝ≥0∞) / 2 := by rw [hgeom_sum]
      _ ≤ (upperInt g + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 := add_le_add hv.le le_rfl
      _ = upperInt g + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := add_assoc _ _ _
      _ = upperInt g + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  refine le_antisymm (hle f) ?_
  have h := hle (fun y => f (-y))
  simpa using h

/-- Combine a 1D box and an `n`-dimensional box into an `(n + 1)`-dimensional box. -/
def consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) : Box (n + 1) :=
  ⟨Fin.cons (B₀.lo 0) B₁.lo, Fin.cons (B₀.hi 0) B₁.hi, Fin.cases (B₀.le 0) B₁.le⟩

lemma boxInd_consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) (y : Fin (n + 1) → ℝ) :
    boxInd (consBox B₀ B₁) y = boxInd B₀ (fun _ => y 0) * boxInd B₁ (fun t => y t.succ) := by
  simp [boxInd, consBox, Fin.prod_univ_succ]

lemma boxVol_consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) :
    boxVol (consBox B₀ B₁) = boxVol B₀ * boxVol B₁ := by
  simp [boxVol, consBox, Fin.prod_univ_succ]

/-- Product upper integral bound (1D × `n`D, finite factors). -/
lemma upperInt_cons_prod_le {n : ℕ} (f₀ : (Fin 1 → ℝ) → ℝ≥0∞) (g : (Fin n → ℝ) → ℝ≥0∞)
    (hf : upperInt f₀ ≠ ⊤) (hg : upperInt g ≠ ⊤) :
    upperInt (fun y : Fin (n + 1) → ℝ => f₀ (fun _ => y 0) * g (fun t => y t.succ)) ≤
      upperInt f₀ * upperInt g := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set a := (upperInt f₀).toReal
  set b := (upperInt g).toReal
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
  have ha_eq : ENNReal.ofReal a = upperInt f₀ := ENNReal.ofReal_toReal hf
  have hb_eq : ENNReal.ofReal b = upperInt g := ENNReal.ofReal_toReal hg
  let δ : ℝ := min 1 ((ε : ℝ) / (a + b + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * (a + b + 1) ≤ (ε : ℝ) := by
    have h1 : δ ≤ (ε : ℝ) / (a + b + 1) := min_le_right _ _
    have hden : 0 < a + b + 1 := by linarith
    exact (le_div_iff₀ hden).mp h1
  obtain ⟨v₀, ⟨c₀, B₀, hc₀, hcov₀, rfl⟩, hv₀⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hf (ENNReal.ofReal_pos.mpr hδ_pos).ne')
  obtain ⟨v₁, ⟨c₁, B₁, hc₁, hcov₁, rfl⟩, hv₁⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hg (ENNReal.ofReal_pos.mpr hδ_pos).ne')
  let c : ℕ → ℝ := fun k => c₀ (natProdEquiv.symm k).1 * c₁ (natProdEquiv.symm k).2
  let B : ℕ → Box (n + 1) := fun k => consBox (B₀ (natProdEquiv.symm k).1) (B₁ (natProdEquiv.symm k).2)
  have hc : ∀ k, 0 ≤ c k := fun k => mul_nonneg (hc₀ _) (hc₁ _)
  have htsum_prod : ∀ (u v : ℕ → ℝ≥0∞),
      (∑' k : ℕ, u (natProdEquiv.symm k).1 * v (natProdEquiv.symm k).2) =
        (∑' i : ℕ, u i) * (∑' j : ℕ, v j) := by
    intro u v
    calc (∑' k : ℕ, u (natProdEquiv.symm k).1 * v (natProdEquiv.symm k).2)
        = ∑' p : ℕ × ℕ, u p.1 * v p.2 := by
            rw [← natProdEquiv.tsum_eq]
            congr 1; ext p; simp
      _ = ∑' i : ℕ, ∑' j : ℕ, u i * v j := ENNReal.tsum_prod'
      _ = ∑' i : ℕ, u i * (∑' j : ℕ, v j) := by
            congr 1; ext i; exact ENNReal.tsum_mul_left
      _ = (∑' i : ℕ, u i) * (∑' j : ℕ, v j) := ENNReal.tsum_mul_right
  have hcov : ∀ y : Fin (n + 1) → ℝ,
      f₀ (fun _ => y 0) * g (fun t => y t.succ) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    have hsplit : (∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) =
        (∑' i : ℕ, ENNReal.ofReal (c₀ i * boxInd (B₀ i) (fun _ => y 0))) *
        (∑' j : ℕ, ENNReal.ofReal (c₁ j * boxInd (B₁ j) (fun t => y t.succ))) := by
      rw [← htsum_prod]
      congr 1; ext k
      dsimp only [c, B]
      rw [boxInd_consBox, ← ENNReal.ofReal_mul (mul_nonneg (hc₀ _) (boxInd_nonneg _ _))]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul' (hcov₀ (fun _ => y 0)) (hcov₁ (fun t => y t.succ))
  have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      (∑' i : ℕ, ENNReal.ofReal (c₀ i * boxVol (B₀ i))) *
      (∑' j : ℕ, ENNReal.ofReal (c₁ j * boxVol (B₁ j))) := by
    rw [← htsum_prod]
    congr 1; ext k
    dsimp only [c, B]
    rw [boxVol_consBox, ← ENNReal.ofReal_mul (mul_nonneg (hc₀ _) (boxVol_nonneg _))]
    congr 1; ring
  have h1 : upperInt (fun y : Fin (n + 1) → ℝ => f₀ (fun _ => y 0) * g (fun t => y t.succ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    sInf_le ⟨c, B, hc, hcov, rfl⟩
  rw [hvol] at h1
  have hmul_le : (upperInt f₀ + ENNReal.ofReal δ) * (upperInt g + ENNReal.ofReal δ) ≤
      upperInt f₀ * upperInt g + (ε : ℝ≥0∞) := by
    rw [← ha_eq, ← hb_eq, ← ENNReal.ofReal_add ha_nn hδ_pos.le, ← ENNReal.ofReal_add hb_nn hδ_pos.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul ha_nn,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (mul_nonneg ha_nn hb_nn) (NNReal.coe_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  exact le_trans h1 (le_trans (mul_le_mul' hv₀.le hv₁.le) hmul_le)

/-- Product upper integral bound for arbitrary `n` factors with finite upper integrals. -/
lemma upperInt_prod_le :
    ∀ {n : ℕ} (f : Fin n → (Fin 1 → ℝ) → ℝ≥0∞),
      (∀ t, upperInt (f t) ≠ ⊤) →
      upperInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (fun _ => y t)) ≤
        ∏ t : Fin n, upperInt (f t)
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine sInf_le ⟨fun k => if k = 0 then 1 else 0, fun _ => ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩,
        fun k => by dsimp only; split_ifs <;> norm_num, fun y => ?_, ?_⟩
      · rw [tsum_eq_single 0]
        · simp [boxInd]
        · intro k hk; simp [hk]
      · rw [tsum_eq_single 0]
        · simp [boxVol]
        · intro k hk; simp [hk]
  | n + 1, f, hf => by
      have htail_lt : upperInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (fun _ => y t)) ≠ ⊤ := by
        have hle := upperInt_prod_le (fun t : Fin n => f t.succ) (fun t => hf t.succ)
        have hprod_ne : (∏ t : Fin n, upperInt (f t.succ)) ≠ ⊤ :=
          ENNReal.prod_ne_top fun t _ => hf t.succ
        exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hprod_ne))
      have h1 := upperInt_cons_prod_le (f 0)
        (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (fun _ => y t)) (hf 0) htail_lt
      have h2 := upperInt_prod_le (fun t : Fin n => f t.succ) (fun t => hf t.succ)
      simp_rw [Fin.prod_univ_succ]
      exact le_trans h1 (mul_le_mul_right h2 _)

/-- Helper: shrinking a strictly non-degenerate box loses arbitrarily little volume. -/
lemma exists_shrink_boxVol_ge {n : ℕ} (B : Box n) (hstrict : ∀ t, B.lo t < B.hi t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, (∀ t, B.lo t + η < B.hi t - η) ∧
      boxVol B - δ ≤ ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η)) := by
  have hcont : Continuous (fun η : ℝ => ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η))) :=
    continuous_finset_prod _ fun t _ =>
      (continuous_const.sub continuous_id).sub (continuous_const.add continuous_id)
  have h0 : (∏ t : Fin n, ((B.hi t - (0 : ℝ)) - (B.lo t + (0 : ℝ)))) = boxVol B := by
    simp [boxVol]
  have hlim : Tendsto (fun η : ℝ => ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η))) (𝓝 0) (𝓝 (boxVol B)) := by
    rw [← h0]; exact hcont.continuousAt
  rw [Metric.tendsto_nhds_nhds] at hlim
  obtain ⟨r, hr, hball⟩ := hlim δ hδ
  have hgap : ∃ m > 0, ∀ t : Fin n, m ≤ (B.hi t - B.lo t) / 2 := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, one_pos, fun t => Fin.elim0 t⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let s := Finset.univ.image (fun t : Fin n => (B.hi t - B.lo t) / 2)
      have hs : s.Nonempty := hne.image _
      refine ⟨s.min' hs, ?_, fun t => Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
      rw [← ht]; linarith [hstrict t]
  obtain ⟨m, hm, hgap⟩ := hgap
  let η : ℝ := min (r / 2) (m / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr) (half_pos hm)
  refine ⟨η, hη_pos, fun t => ?_, ?_⟩
  · have h1 : η ≤ m / 2 := min_le_right _ _
    have h2 : m ≤ (B.hi t - B.lo t) / 2 := hgap t
    linarith
  · have hdist := hball (show dist η 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]

/-- Upper-semicontinuous compactly-supported lower approximation of any step function `L`. -/
lemma exists_usc_lower_approx {n : ℕ} (L : List (ℝ × Box n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L_sub : List (ℝ × Box n)) (g_usc : (Fin n → ℝ) → ℝ) (R : ℝ),
      0 < R ∧
      (∀ y, evalStep L_sub y ≤ g_usc y) ∧
      (∀ y, g_usc y ≤ evalStep L y) ∧
      stepInt L - ε ≤ stepInt L_sub ∧
      (∀ y₀, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y₀ ∈ U ∧ ∀ y ∈ U, g_usc y ≤ g_usc y₀) ∧
      (∀ y, (∃ t, R < |y t|) → evalStep L_sub y = 0) := by
  induction L generalizing ε with
  | nil =>
      exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun _ => le_rfl,
        by simp [stepInt]; linarith,
        fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
        fun _ _ => rfl⟩
  | cons p L ih =>
      obtain ⟨L'_sub, g'_usc, R', hR'_pos, hle1', hle2', hint', husc', hsupp'⟩ :=
        ih (half_pos hε)
      rcases p with ⟨a, P⟩
      -- Construct approximation for the single term (a, P) with tolerance ε/2
      have hsingle : ∃ (L₁ : List (ℝ × Box n)) (g₁ : (Fin n → ℝ) → ℝ) (R₁ : ℝ),
          0 < R₁ ∧
          (∀ y, evalStep L₁ y ≤ g₁ y) ∧
          (∀ y, g₁ y ≤ a * boxInd P y) ∧
          a * boxVol P - ε / 2 ≤ stepInt L₁ ∧
          (∀ y₀, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y₀ ∈ U ∧ ∀ y ∈ U, g₁ y ≤ g₁ y₀) ∧
          (∀ y, (∃ t, R₁ < |y t|) → evalStep L₁ y = 0) := by
        by_cases ha0 : a = 0
        · subst ha0
          exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun _ => by simp,
            by simp [stepInt]; linarith,
            fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
            fun _ _ => rfl⟩
        · by_cases hapos : 0 < a
          · by_cases hstrict : ∀ t, P.lo t < P.hi t
            · obtain ⟨η, hη_pos, hη_lt, hη_vol⟩ :=
                exists_shrink_boxVol_ge P hstrict (div_pos (half_pos hε) hapos)
              let P_in : Box n := ⟨fun t => P.lo t + η, fun t => P.hi t - η, fun t => (hη_lt t).le⟩
              let F : Set (Fin n → ℝ) := { y | ∀ t, P.lo t + η ≤ y t ∧ y t ≤ P.hi t - η }
              have hF_closed : IsClosed F := by
                have hEq : F = ⋂ t : Fin n, (fun y : Fin n → ℝ => y t) ⁻¹' Set.Icc (P.lo t + η) (P.hi t - η) := by
                  ext y; simp [F]
                rw [hEq]
                exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_apply t)
              let g₁ : (Fin n → ℝ) → ℝ := fun y => if y ∈ F then a else 0
              let R₁ : ℝ := 1 + ∑ t : Fin n, (|P.lo t| + |P.hi t| + η)
              have hR₁_pos : 0 < R₁ := by
                have hsum_nn : 0 ≤ ∑ t : Fin n, (|P.lo t| + |P.hi t| + η) :=
                  Finset.sum_nonneg fun t _ => by linarith [abs_nonneg (P.lo t), abs_nonneg (P.hi t)]
                linarith
              refine ⟨[(a, P_in)], g₁, R₁, hR₁_pos, ?_, ?_, ?_, ?_, ?_⟩
              · intro y
                simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g₁]
                by_cases hy : y ∈ F
                · rw [if_pos hy]
                  exact mul_le_of_le_one_right hapos.le (boxInd_le_one P_in y)
                · rw [if_neg hy]
                  have h0 : boxInd P_in y = 0 := by
                    simp only [F, Set.mem_setOf_eq, not_forall] at hy
                    obtain ⟨t, ht⟩ := hy
                    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                    simp only [box1, P_in]
                    rw [if_neg (by rintro ⟨h1, h2⟩; exact ht ⟨h1, h2.le⟩)]
                  rw [h0, mul_zero]
              · intro y
                simp only [g₁]
                by_cases hy : y ∈ F
                · rw [if_pos hy]
                  have h1 : boxInd P y = 1 := by
                    refine Finset.prod_eq_one fun t _ => ?_
                    simp only [box1]
                    have ht := hy t
                    rw [if_pos ⟨by linarith, by linarith⟩]
                  rw [h1, mul_one]
                · rw [if_neg hy]
                  exact mul_nonneg hapos.le (boxInd_nonneg P y)
              · simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  boxVol, P_in]
                have hmul := mul_le_mul_of_nonneg_left hη_vol hapos.le
                have hcancel : a * (boxVol P - ε / 2 / a) = a * boxVol P - ε / 2 := by
                  field_simp [hapos.ne']
                simp only [boxVol] at hmul hcancel
                linarith
              · intro y₀
                by_cases hy₀ : y₀ ∈ F
                · refine ⟨Set.univ, isOpen_univ, trivial, fun y _ => ?_⟩
                  simp only [g₁, if_pos hy₀]
                  split_ifs <;> linarith
                · refine ⟨Fᶜ, hF_closed.isOpen_compl, hy₀, fun y hy => ?_⟩
                  simp only [g₁, if_neg hy₀, if_neg hy, le_rfl]
              · intro y ⟨t, ht⟩
                simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have h0 : boxInd P_in y = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                  simp only [box1, P_in]
                  have hleR : |P.lo t| + |P.hi t| + η ≤ R₁ := by
                    have hmem : |P.lo t| + |P.hi t| + η ≤ ∑ s : Fin n, (|P.lo s| + |P.hi s| + η) :=
                      Finset.single_le_sum (f := fun s : Fin n => |P.lo s| + |P.hi s| + η)
                        (fun s _ => by linarith [abs_nonneg (P.lo s), abs_nonneg (P.hi s)])
                        (Finset.mem_univ t)
                    dsimp only [R₁]; linarith
                  rw [if_neg]
                  rintro ⟨h1, h2⟩
                  have habs : |y t| ≤ |P.lo t| + |P.hi t| + η := by
                    rw [abs_le]
                    constructor
                    · linarith [neg_abs_le (P.lo t), abs_nonneg (P.hi t)]
                    · linarith [le_abs_self (P.hi t), abs_nonneg (P.lo t)]
                  linarith
                rw [h0, mul_zero]
            · -- Degenerate box: ∃ t, P.lo t = P.hi t
              push_neg at hstrict
              obtain ⟨t₀, ht₀⟩ := hstrict
              have heq : P.lo t₀ = P.hi t₀ := le_antisymm (P.le t₀) ht₀
              have hvol0 : boxVol P = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ t₀) (by linarith)
              have hind0 : ∀ y, boxInd P y = 0 := fun y =>
                Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp only [box1]; rw [if_neg (by rintro ⟨h1, h2⟩; linarith)])
              exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun y => by rw [hind0 y, mul_zero],
                by rw [hvol0, mul_zero]; simp [stepInt]; linarith,
                fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
                fun _ _ => rfl⟩
          · -- Negative coefficient a < 0
            have haneg : a < 0 := lt_of_le_of_ne (not_lt.mp hapos) ha0
            have hna : 0 < -a := by linarith
            obtain ⟨η2, hη2_pos, hη2_vol⟩ := exists_enlarge_boxVol_le P (div_pos (half_pos hε) hna)
            let η := η2 / 2
            have hη_pos : 0 < η := half_pos hη2_pos
            let P_out : Box n := ⟨fun t => P.lo t - η, fun t => P.hi t + η, fun t => by linarith [P.le t]⟩
            let O : Set (Fin n → ℝ) := { y | ∀ t, P.lo t - η < y t ∧ y t < P.hi t + η }
            have hO_open : IsOpen O := by
              have hEq : O = ⋂ t : Fin n, (fun y : Fin n → ℝ => y t) ⁻¹' Set.Ioo (P.lo t - η) (P.hi t + η) := by
                ext y; simp [O]
              rw [hEq]
              exact isOpen_iInter_of_finite fun t => isOpen_Ioo.preimage (continuous_apply t)
            let g₁ : (Fin n → ℝ) → ℝ := fun y => if y ∈ O then a else 0
            let R₁ : ℝ := 1 + ∑ t : Fin n, (|P.lo t| + |P.hi t| + η)
            have hR₁_pos : 0 < R₁ := by
              have hsum_nn : 0 ≤ ∑ t : Fin n, (|P.lo t| + |P.hi t| + η) :=
                Finset.sum_nonneg fun t _ => by linarith [abs_nonneg (P.lo t), abs_nonneg (P.hi t)]
              linarith
            refine ⟨[(a, P_out)], g₁, R₁, hR₁_pos, ?_, ?_, ?_, ?_, ?_⟩
            · intro y
              simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g₁]
              by_cases hy : y ∈ O
              · rw [if_pos hy]
                have h1 : boxInd P_out y = 1 := by
                  refine Finset.prod_eq_one fun t _ => ?_
                  simp only [box1, P_out]
                  rw [if_pos ⟨(hy t).1.le, (hy t).2⟩]
                rw [h1, mul_one]
              · rw [if_neg hy]
                exact mul_nonpos_of_nonpos_of_nonneg haneg.le (boxInd_nonneg P_out y)
            · intro y
              simp only [g₁]
              by_cases hy : y ∈ O
              · rw [if_pos hy]
                have hle1 := boxInd_le_one P y
                nlinarith
              · rw [if_neg hy]
                have h0 : boxInd P y = 0 := by
                  simp only [O, Set.mem_setOf_eq, not_forall] at hy
                  obtain ⟨t, ht⟩ := hy
                  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                  simp only [box1]
                  rw [if_neg (by rintro ⟨h1, h2⟩; exact ht ⟨by linarith, by linarith⟩)]
                rw [h0, mul_zero]
            · simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hbv : boxVol P_out = ∏ t : Fin n, (P.hi t - P.lo t + η2) := by
                simp only [boxVol, P_out]
                exact Finset.prod_congr rfl fun t _ => by dsimp only [η]; ring
              rw [hbv]
              have hmul := mul_le_mul_of_nonneg_left hη2_vol hna.le
              have hcancel : -a * (boxVol P + ε / 2 / -a) = -a * boxVol P + ε / 2 := by
                field_simp [hna.ne']; ring
              linarith
            · intro y₀
              by_cases hy₀ : y₀ ∈ O
              · refine ⟨O, hO_open, hy₀, fun y hy => ?_⟩
                simp only [g₁, if_pos hy₀, if_pos hy, le_rfl]
              · refine ⟨Set.univ, isOpen_univ, trivial, fun y _ => ?_⟩
                simp only [g₁, if_neg hy₀]
                split_ifs <;> linarith
            · intro y ⟨t, ht⟩
              simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have h0 : boxInd P_out y = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                simp only [box1, P_out]
                have hleR : |P.lo t| + |P.hi t| + η ≤ R₁ := by
                  have hmem : |P.lo t| + |P.hi t| + η ≤ ∑ s : Fin n, (|P.lo s| + |P.hi s| + η) :=
                    Finset.single_le_sum (f := fun s : Fin n => |P.lo s| + |P.hi s| + η)
                      (fun s _ => by linarith [abs_nonneg (P.lo s), abs_nonneg (P.hi s)])
                      (Finset.mem_univ t)
                  dsimp only [R₁]; linarith
                rw [if_neg]
                rintro ⟨h1, h2⟩
                have habs : |y t| ≤ |P.lo t| + |P.hi t| + η := by
                  rw [abs_le]
                  constructor
                  · linarith [neg_abs_le (P.lo t), abs_nonneg (P.hi t)]
                  · linarith [le_abs_self (P.hi t), abs_nonneg (P.lo t)]
                linarith
              rw [h0, mul_zero]
      obtain ⟨L₁, g₁, R₁, hR₁_pos, hle1, hle2, hint1, husc1, hsupp1⟩ := hsingle
      refine ⟨L₁ ++ L'_sub, fun y => g₁ y + g'_usc y, max R₁ R', lt_max_of_lt_left hR₁_pos,
        fun y => by rw [evalStep_append]; linarith [hle1 y, hle1' y],
        fun y => by
          have h2' := hle2' y
          simp only [evalStep, List.map_cons, List.sum_cons] at h2' ⊢
          linarith [hle2 y],
        by
          have hint1' := hint1
          have hint'' := hint'
          rw [stepInt_append]
          simp only [stepInt, List.map_cons, List.sum_cons] at hint1' hint'' ⊢
          linarith,
        fun y₀ => ?_,
        fun y ⟨t, ht⟩ => ?_⟩
      · obtain ⟨U₁, hU₁_open, hU₁_mem, hU₁_le⟩ := husc1 y₀
        obtain ⟨U', hU'_open, hU'_mem, hU'_le⟩ := husc' y₀
        exact ⟨U₁ ∩ U', hU₁_open.inter hU'_open, ⟨hU₁_mem, hU'_mem⟩,
          fun y hy => add_le_add (hU₁_le y hy.1) (hU'_le y hy.2)⟩
      · rw [evalStep_append, hsupp1 y ⟨t, lt_of_le_of_lt (le_max_left _ _) ht⟩,
          hsupp' y ⟨t, lt_of_le_of_lt (le_max_right _ _) ht⟩, add_zero]

/-- Heine–Borel exactness of the Daniell–Lebesgue upper integral on step functions. -/
lemma stepInt_le_of_le_tsum {n : ℕ} (L : List (ℝ × Box n)) (c : ℕ → ℝ) (B : ℕ → Box n)
    (hc : ∀ k, 0 ≤ c k)
    (hcov : ∀ y, ENNReal.ofReal (evalStep L y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) :
    ENNReal.ofReal (stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
  by_cases htop : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) = ⊤
  · rw [htop]; exact le_top
  by_cases hpos : stepInt L ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hpos]; exact zero_le _
  push_neg at hpos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < (ε : ℝ) := hε
  obtain ⟨L_sub, g_usc, R, hR_pos, hle_sub, hle_L, hint_sub, husc, hsupp⟩ :=
    exists_usc_lower_approx L (show 0 < (ε : ℝ) / 3 by linarith)
  -- Enlarge each cover box B k to open box O_k and half-open box B'_k
  have hη_ex : ∀ k : ℕ, ∃ η > 0,
      (∏ t : Fin n, ((B k).hi t - (B k).lo t + 2 * η)) ≤
        boxVol (B k) + ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
    intro k
    have hpos_k : 0 < ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
      have hck : 0 < c k + 1 := by linarith [hc k]
      positivity
    obtain ⟨η2, hη2_pos, hη2_vol⟩ := exists_enlarge_boxVol_le (B k) hpos_k
    refine ⟨η2 / 2, half_pos hη2_pos, ?_⟩
    convert hη2_vol using 1
    exact Finset.prod_congr rfl fun t _ => by ring
  choose η hη_pos hη_vol using hη_ex
  let O : ℕ → Set (Fin n → ℝ) := fun k =>
    { y | ∀ t, (B k).lo t - η k < y t ∧ y t < (B k).hi t + η k }
  have hO_open : ∀ k, IsOpen (O k) := fun k => by
    have hEq : O k = ⋂ t : Fin n, (fun y : Fin n → ℝ => y t) ⁻¹' Set.Ioo ((B k).lo t - η k) ((B k).hi t + η k) := by
      ext y; simp [O]
    rw [hEq]
    exact isOpen_iInter_of_finite fun t => isOpen_Ioo.preimage (continuous_apply t)
  let B' : ℕ → Box n := fun k =>
    ⟨fun t => (B k).lo t - η k, fun t => (B k).hi t + η k, fun t => by linarith [(B k).le t, hη_pos k]⟩
  let indO : ℕ → (Fin n → ℝ) → ℝ := fun k y => if y ∈ O k then 1 else 0
  have hind_le_O : ∀ k y, boxInd (B k) y ≤ indO k y := by
    intro k y
    dsimp only [indO]
    by_cases hy : y ∈ O k
    · rw [if_pos hy]; exact boxInd_le_one _ _
    · rw [if_neg hy]
      simp only [O, Set.mem_setOf_eq, not_forall] at hy
      obtain ⟨t, ht⟩ := hy
      have h0 : boxInd (B k) y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (by
        simp only [box1]; rw [if_neg (by rintro ⟨h1, h2⟩; exact ht ⟨by linarith [hη_pos k], by linarith [hη_pos k]⟩)])
      linarith
  have hO_le_B' : ∀ k y, indO k y ≤ boxInd (B' k) y := by
    intro k y
    dsimp only [indO]
    by_cases hy : y ∈ O k
    · rw [if_pos hy]
      have h1 : boxInd (B' k) y = 1 := Finset.prod_eq_one fun t _ => by
        simp only [box1, B']; rw [if_pos ⟨(hy t).1.le, (hy t).2⟩]
      linarith
    · rw [if_neg hy]; exact boxInd_nonneg _ _
  -- Compact cube K = [-R, R]^n and covering box K_box = [-R, R + 1)^n
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let K_box : Box n := ⟨fun _ => -R, fun _ => R + 1, fun _ => by linarith⟩
  have hKbox_vol_pos : 0 < boxVol K_box := by
    simp only [boxVol, K_box]
    exact Finset.prod_pos fun _ _ => by linarith
  let ε₀ : ℝ := ((ε : ℝ) / 3) / boxVol K_box
  have hε₀_pos : 0 < ε₀ := div_pos (by linarith) hKbox_vol_pos
  -- For every y₀ ∈ K, find N_{y₀} and an open neighborhood W_{y₀} where g_usc y < ∑_{k < N} c k indO k y + ε₀
  have hloc : ∀ y₀ : Fin n → ℝ, ∃ (N : ℕ) (W : Set (Fin n → ℝ)),
      IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W, g_usc y ≤ (∑ k ∈ Finset.range N, c k * indO k y) + ε₀ := by
    intro y₀
    -- First find N such that g_usc y₀ < (∑ k < N, c k * indO k y₀) + ε₀
    have hN_ex : ∃ N : ℕ, g_usc y₀ < (∑ k ∈ Finset.range N, c k * indO k y₀) + ε₀ := by
      by_cases hgy : g_usc y₀ ≤ 0
      · exact ⟨0, by simp; linarith⟩
      push_neg at hgy
      have hcov_O : ENNReal.ofReal (g_usc y₀) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * indO k y₀) := by
        calc ENNReal.ofReal (g_usc y₀)
            ≤ ENNReal.ofReal (evalStep L y₀) := ENNReal.ofReal_le_ofReal (hle_L y₀)
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y₀) := hcov y₀
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (c k * indO k y₀) :=
              ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hind_le_O k y₀) (hc k))
      have hlt_tsum : ENNReal.ofReal (g_usc y₀ - ε₀) < ∑' k : ℕ, ENNReal.ofReal (c k * indO k y₀) := by
        refine lt_of_lt_of_le ?_ hcov_O
        exact (ENNReal.ofReal_lt_ofReal_iff hgy).mpr (by linarith)
      rw [ENNReal.tsum_eq_iSup_nat] at hlt_tsum
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_tsum
      refine ⟨N, ?_⟩
      have hnn : ∀ k ∈ Finset.range N, 0 ≤ c k * indO k y₀ := fun k _ => by
        dsimp only [indO]; split_ifs <;> [exact mul_nonneg (hc k) zero_le_one; simp]
      rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hN
      have hsum_pos : 0 < ∑ k ∈ Finset.range N, c k * indO k y₀ := by
        by_contra hle0; push_neg at hle0
        rw [ENNReal.ofReal_of_nonpos hle0] at hN
        exact absurd hN (not_lt.mpr (zero_le _))
      have hlt_r := (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hN
      linarith
    obtain ⟨N, hN⟩ := hN_ex
    obtain ⟨U, hU_open, hU_mem, hU_le⟩ := husc y₀
    let V : Set (Fin n → ℝ) := ⋂ k ∈ (Finset.range N).filter (fun k => y₀ ∈ O k), O k
    have hV_open : IsOpen V := isOpen_biInter_finset fun k _ => hO_open k
    have hV_mem : y₀ ∈ V := by
      simp only [V, Set.mem_iInter, Finset.mem_filter]
      intro k hk; exact hk.2
    refine ⟨N, U ∩ V, hU_open.inter hV_open, ⟨hU_mem, hV_mem⟩, fun y hy => ?_⟩
    have hsum_le : ∑ k ∈ Finset.range N, c k * indO k y₀ ≤ ∑ k ∈ Finset.range N, c k * indO k y := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hc k)
      dsimp only [indO]
      by_cases hy₀k : y₀ ∈ O k
      · have hyk : y ∈ O k := by
          have hv := hy.2
          simp only [V, Set.mem_iInter, Finset.mem_filter] at hv
          exact hv k ⟨hk, hy₀k⟩
        rw [if_pos hy₀k, if_pos hyk]
      · rw [if_neg hy₀k]; split_ifs <;> norm_num
    linarith [hU_le y hy.1]
  choose Ny Wy hWy_open hWy_mem hWy_le using hloc
  have hcover : K ⊆ ⋃ y₀ ∈ K, Wy y₀ := fun y₀ hy₀ => Set.mem_biUnion hy₀ (hWy_mem y₀)
  obtain ⟨s, _hsK, hs_fin, hs_cov⟩ := hK_compact.elim_finite_subcover_image (fun y₀ _ => hWy_open y₀) hcover
  let sFin : Finset (Fin n → ℝ) := hs_fin.toFinset
  let M : ℕ := sFin.sup Ny
  -- Compare evalStep L_sub against the finite step function ∑_{k < M} c_k 1_{B'_k} + ε₀ 1_{K_box}
  let L_cov : List (ℝ × Box n) :=
    (ε₀, K_box) :: (List.range M).map (fun k => (c k, B' k))
  have heval_cov : ∀ y, evalStep L_cov y =
      ε₀ * boxInd K_box y + ∑ k ∈ Finset.range M, c k * boxInd (B' k) y := by
    intro y
    simp only [L_cov, evalStep, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hstep_cov : stepInt L_cov =
      ε₀ * boxVol K_box + ∑ k ∈ Finset.range M, c k * boxVol (B' k) := by
    simp only [L_cov, stepInt, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hpt_le : ∀ y, evalStep L_sub y ≤ evalStep L_cov y := by
    intro y
    rw [heval_cov]
    by_cases hyK : y ∈ K
    · obtain ⟨y₀, hy₀s, hyW⟩ := Set.mem_iUnion₂.mp (hs_cov hyK)
      have hNy_le : Ny y₀ ≤ M := Finset.le_sup (f := Ny) (hs_fin.mem_toFinset.mpr hy₀s)
      have hK1 : boxInd K_box y = 1 := Finset.prod_eq_one fun t _ => by
        simp only [box1, K_box]
        have ht := hyK t (Set.mem_univ t)
        rw [if_pos ⟨ht.1, by linarith [ht.2]⟩]
      have hsum1 : ∑ k ∈ Finset.range (Ny y₀), c k * indO k y ≤
          ∑ k ∈ Finset.range M, c k * indO k y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNy_le) fun k _ _ => by
          dsimp only [indO]; split_ifs <;> [exact mul_nonneg (hc k) zero_le_one; simp]
      have hsum2 : ∑ k ∈ Finset.range M, c k * indO k y ≤
          ∑ k ∈ Finset.range M, c k * boxInd (B' k) y :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hO_le_B' k y) (hc k)
      have hsub_le := hle_sub y
      have hW_le := hWy_le y₀ y hyW
      rw [hK1, mul_one]
      linarith
    · -- Outside K, evalStep L_sub y = 0
      have hout : ∃ t, R < |y t| := by
        simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hyK
        obtain ⟨t, ht⟩ := hyK
        refine ⟨t, ?_⟩
        by_contra hle; push_neg at hle
        exact ht (abs_le.mp hle)
      rw [hsupp y hout]
      have h1 : 0 ≤ ε₀ * boxInd K_box y := mul_nonneg hε₀_pos.le (boxInd_nonneg _ _)
      have h2 : 0 ≤ ∑ k ∈ Finset.range M, c k * boxInd (B' k) y :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (boxInd_nonneg _ _)
      linarith
  have hint_le : stepInt L_sub ≤ stepInt L_cov := stepInt_le_of_eval_le hpt_le
  rw [hstep_cov] at hint_le
  have hε₀_cancel : ε₀ * boxVol K_box = (ε : ℝ) / 3 := div_mul_cancel₀ _ hKbox_vol_pos.ne'
  rw [hε₀_cancel] at hint_le
  -- Bound ∑_{k < M} c k * boxVol (B' k) in ℝ≥0∞
  have hfin_enn : ENNReal.ofReal (∑ k ∈ Finset.range M, c k * boxVol (B' k)) ≤
      (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc k) (boxVol_nonneg _))]
    have hvol_k : ∀ k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) ≤
        ENNReal.ofReal (c k * boxVol (B k)) + ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ENNReal.ofReal_add (mul_nonneg (hc k) (boxVol_nonneg _)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbv : boxVol (B' k) = ∏ t : Fin n, ((B k).hi t - (B k).lo t + 2 * η k) := by
        simp only [boxVol, B']; exact Finset.prod_congr rfl fun t _ => by ring
      rw [hbv]
      have hmul := mul_le_mul_of_nonneg_left (hη_vol k) (hc k)
      have hfrac : c k * (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1)) ≤
          ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k := by
        have hck : 0 < c k + 1 := by linarith [hc k]
        have hnum : 0 ≤ ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k := by positivity
        rw [mul_div_assoc', div_le_iff₀ hck]
        nlinarith [hc k]
      linarith
    have hgeom : (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) =
        ENNReal.ofReal ((ε : ℝ) / 3) := by
      have hsumm : Summable (fun k : ℕ => ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1; ring
    calc ∑ k ∈ Finset.range M, ENNReal.ofReal (c k * boxVol (B' k))
        ≤ ∑ k ∈ Finset.range M, (ENNReal.ofReal (c k * boxVol (B k)) +
            ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hvol_k k
      _ = (∑ k ∈ Finset.range M, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑ k ∈ Finset.range M, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          Finset.sum_add_distrib
      _ ≤ (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3) := by
          rw [hgeom]
  have hfinal_r : stepInt L ≤ (∑ k ∈ Finset.range M, c k * boxVol (B' k)) + 2 * ((ε : ℝ) / 3) := by
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, c k * boxVol (B' k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (boxVol_nonneg _)
  calc ENNReal.ofReal (stepInt L)
      ≤ ENNReal.ofReal ((∑ k ∈ Finset.range M, c k * boxVol (B' k)) + 2 * ((ε : ℝ) / 3)) :=
        ENNReal.ofReal_le_ofReal hfinal_r
    _ = ENNReal.ofReal (∑ k ∈ Finset.range M, c k * boxVol (B' k)) +
        ENNReal.ofReal (2 * ((ε : ℝ) / 3)) :=
        ENNReal.ofReal_add hsum_nn (by positivity)
    _ ≤ ((∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3)) +
        ENNReal.ofReal (2 * ((ε : ℝ) / 3)) := add_le_add hfin_enn le_rfl
    _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
        (ENNReal.ofReal ((ε : ℝ) / 3) + ENNReal.ofReal (2 * ((ε : ℝ) / 3))) := add_assoc _ _ _
    _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h3 : (ε : ℝ) / 3 + 2 * ((ε : ℝ) / 3) = (ε : ℝ) := by ring
        rw [h3, ENNReal.ofReal_coe_nnreal]

/-- Exact norm bound on step integrals: `|stepInt L| ≤ upperInt (|evalStep L|)`. -/
lemma abs_stepInt_le_upperInt {n : ℕ} (L : List (ℝ × Box n)) :
    ENNReal.ofReal |stepInt L| ≤ upperInt (fun y => ENNReal.ofReal |evalStep L y|) := by
  refine le_sInf ?_
  rintro v ⟨c, B, hc, hcov, rfl⟩
  have hpos_le : ENNReal.ofReal (stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    stepInt_le_of_le_tsum L c B hc fun y =>
      le_trans (ENNReal.ofReal_le_ofReal (le_abs_self _)) (hcov y)
  have hneg_le : ENNReal.ofReal (-stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
    have hLneg : stepInt (scaleStep (-1) L) = -stepInt L := by rw [stepInt_scale]; ring
    rw [← hLneg]
    refine stepInt_le_of_le_tsum (scaleStep (-1) L) c B hc fun y => ?_
    rw [evalStep_scale]
    exact le_trans (ENNReal.ofReal_le_ofReal (by rw [show (-1 : ℝ) * evalStep L y = -evalStep L y by ring]; exact neg_le_abs _)) (hcov y)
  rcases le_total 0 (stepInt L) with h | h
  · rwa [abs_of_nonneg h]
  · rwa [abs_of_nonpos h]

lemma upperInt_step_lt_top {n : ℕ} (L : List (ℝ × Box n)) :
    upperInt (fun y => ENNReal.ofReal |evalStep L y|) < ⊤ := by
  induction L with
  | nil => simp [evalStep, upperInt_zero]
  | cons p L ih =>
      have htri : ∀ y, ENNReal.ofReal |evalStep (p :: L) y| ≤
          ENNReal.ofReal (|p.1| * boxInd p.2 y) + ENNReal.ofReal |evalStep L y| := by
        intro y
        rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg p.1) (boxInd_nonneg p.2 y)) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [evalStep, List.map_cons, List.sum_cons]
        calc |p.1 * boxInd p.2 y + evalStep L y|
            ≤ |p.1 * boxInd p.2 y| + |evalStep L y| := abs_add_le _ _
          _ = |p.1| * boxInd p.2 y + |evalStep L y| := by
              rw [abs_mul, abs_of_nonneg (boxInd_nonneg p.2 y)]
      have hle : upperInt (fun y => ENNReal.ofReal |evalStep (p :: L) y|) ≤
          upperInt (fun y => ENNReal.ofReal (|p.1| * boxInd p.2 y)) +
          upperInt (fun y => ENNReal.ofReal |evalStep L y|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      refine lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨?_, ih⟩)
      exact lt_of_le_of_lt (upperInt_boxInd_le (abs_nonneg p.1) p.2) ENNReal.ofReal_lt_top

/-- Exact Daniell–Lebesgue integrability on `ℝⁿ := Fin n → ℝ`. -/
def IsLebInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ L : List (ℝ × Box n),
    upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε

lemma stepInt_diff_lt_of_upperInt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {L₁ L₂ : List (ℝ × Box n)} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h1 : upperInt (fun y => ENNReal.ofReal |f y - evalStep L₁ y|) < ENNReal.ofReal ε₁)
    (h2 : upperInt (fun y => ENNReal.ofReal |f y - evalStep L₂ y|) < ENNReal.ofReal ε₂) :
    |stepInt L₁ - stepInt L₂| < ε₁ + ε₂ := by
  let Ldiff := L₁ ++ scaleStep (-1) L₂
  have hstep : stepInt Ldiff = stepInt L₁ - stepInt L₂ := by
    simp only [Ldiff, stepInt_append, stepInt_scale]; ring
  have heval : ∀ y, |evalStep Ldiff y| ≤ |f y - evalStep L₁ y| + |f y - evalStep L₂ y| := by
    intro y
    simp only [Ldiff, evalStep_append, evalStep_scale]
    have hEq : evalStep L₁ y + (-1) * evalStep L₂ y = (f y - evalStep L₂ y) - (f y - evalStep L₁ y) := by ring
    rw [hEq]
    calc |(f y - evalStep L₂ y) - (f y - evalStep L₁ y)|
        ≤ |f y - evalStep L₂ y| + |f y - evalStep L₁ y| := abs_sub _ _
      _ = |f y - evalStep L₁ y| + |f y - evalStep L₂ y| := add_comm _ _
  have hlt : ENNReal.ofReal |stepInt L₁ - stepInt L₂| < ENNReal.ofReal (ε₁ + ε₂) := by
    rw [← hstep]
    calc ENNReal.ofReal |stepInt Ldiff|
        ≤ upperInt (fun y => ENNReal.ofReal |evalStep Ldiff y|) := abs_stepInt_le_upperInt Ldiff
      _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep L₁ y| + ENNReal.ofReal |f y - evalStep L₂ y|) :=
          upperInt_mono fun y => by
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (heval y)
      _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep L₁ y|) +
          upperInt (fun y => ENNReal.ofReal |f y - evalStep L₂ y|) := upperInt_add_le _ _
      _ < ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (ε₁ + ε₂) := (ENNReal.ofReal_add hε₁.le hε₂.le).symm
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt

lemma exists_unique_lebInt {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    ∃! I : ℝ, ∀ ε > 0, ∀ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε →
      |I - stepInt L| ≤ ε := by
  have hseq : ∀ k : ℕ, ∃ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => hf _ (by positivity)
  choose Lk hLk using hseq
  have hcauchy : CauchySeq (fun k => stepInt (Lk k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      have hm1 : (2 / ε) < (m : ℝ) + 1 := by
        have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hm1
      linarith
    have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
      have hk1 : (2 / ε) < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hk1
      linarith
    have hdiff := stepInt_diff_lt_of_upperInt (by positivity) (by positivity) (hLk m) (hLk k)
    linarith
  obtain ⟨I, hI_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨I, ?_, ?_⟩
  · intro ε hε L hL
    have hle_all : ∀ δ > 0, |I - stepInt L| ≤ ε + δ := by
      intro δ hδ
      rw [Metric.tendsto_atTop] at hI_lim
      obtain ⟨N₁, hN₁⟩ := hI_lim (δ / 2) (half_pos hδ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
      let k := max N₁ N₂
      have hdist := hN₁ k (le_max_left _ _)
      rw [Real.dist_eq] at hdist
      have hk_small : 1 / ((k : ℝ) + 1) < δ / 2 := by
        have hk2 : (2 / δ) < (k : ℝ) + 1 := by
          have hkN : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₁ N₂
          linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have := (div_lt_iff₀ hδ).mp hk2
        linarith
      have hdiff := stepInt_diff_lt_of_upperInt (by positivity) hε (hLk k) hL
      have htri : |I - stepInt L| ≤ |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by
        calc |I - stepInt L|
            = |(I - stepInt (Lk k)) + (stepInt (Lk k) - stepInt L)| := by congr 1; ring
          _ ≤ |I - stepInt (Lk k)| + |stepInt (Lk k) - stepInt L| := abs_add_le _ _
          _ = |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by rw [abs_sub_comm]
      linarith
    by_contra hgt
    push_neg at hgt
    have := hle_all ((|I - stepInt L| - ε) / 2) (by linarith)
    linarith
  · intro J hJ
    by_contra hne
    have hpos : 0 < |J - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨L, hL⟩ := hf (|J - I| / 3) (by linarith)
    have h1 := hJ (|J - I| / 3) (by linarith) L hL
    have h2 : |I - stepInt L| ≤ |J - I| / 3 := by
      -- reuse proof above via limit
      have hle_all : ∀ δ > 0, |I - stepInt L| ≤ |J - I| / 3 + δ := by
        intro δ hδ
        rw [Metric.tendsto_atTop] at hI_lim
        obtain ⟨N₁, hN₁⟩ := hI_lim (δ / 2) (half_pos hδ)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
        let k := max N₁ N₂
        have hdist := hN₁ k (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        have hk_small : 1 / ((k : ℝ) + 1) < δ / 2 := by
          have hk2 : (2 / δ) < (k : ℝ) + 1 := by
            have hkN : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₁ N₂
            linarith
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have := (div_lt_iff₀ hδ).mp hk2
          linarith
        have hdiff := stepInt_diff_lt_of_upperInt (by positivity) (by linarith) (hLk k) hL
        have htri : |I - stepInt L| ≤ |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by
          calc |I - stepInt L|
              = |(I - stepInt (Lk k)) + (stepInt (Lk k) - stepInt L)| := by congr 1; ring
            _ ≤ |I - stepInt (Lk k)| + |stepInt (Lk k) - stepInt L| := abs_add_le _ _
            _ = |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by rw [abs_sub_comm]
        linarith
      by_contra hgt; push_neg at hgt
      have := hle_all ((|I - stepInt L| - |J - I| / 3) / 2) (by linarith)
      linarith
    have htri : |J - I| ≤ |J - stepInt L| + |I - stepInt L| := by
      calc |J - I| = |(J - stepInt L) - (I - stepInt L)| := by congr 1; ring
        _ ≤ |J - stepInt L| + |I - stepInt L| := abs_sub _ _
    linarith

/-- Exact Daniell–Lebesgue integral on `ℝⁿ := Fin n → ℝ`. -/
noncomputable def lebInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  open Classical in
  if h : IsLebInt f then Classical.choose (exists_unique_lebInt h) else 0

lemma lebInt_spec {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f)
    {ε : ℝ} (hε : 0 < ε) {L : List (ℝ × Box n)}
    (hL : upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε) :
    |lebInt f - stepInt L| ≤ ε := by
  classical
  simp only [lebInt, dif_pos hf]
  exact (Classical.choose_spec (exists_unique_lebInt hf)).1 ε hε L hL

attribute [irreducible] lebInt

lemma lebInt_eq_of_approx {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) {I : ℝ}
    (happrox : ∀ ε > 0, ∃ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε ∧
      |I - stepInt L| ≤ ε) :
    lebInt f = I := by
  by_contra hne
  have hpos : 0 < |lebInt f - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨L, hL, hIL⟩ := happrox (|lebInt f - I| / 3) (by linarith)
  have h1 := lebInt_spec hf (by linarith) hL
  have htri : |lebInt f - I| ≤ |lebInt f - stepInt L| + |I - stepInt L| := by
    calc |lebInt f - I| = |(lebInt f - stepInt L) - (I - stepInt L)| := by congr 1; ring
      _ ≤ |lebInt f - stepInt L| + |I - stepInt L| := abs_sub _ _
  linarith

lemma isLebInt_step {n : ℕ} (L : List (ℝ × Box n)) : IsLebInt (evalStep L) := by
  intro ε hε
  refine ⟨L, ?_⟩
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero]
  rw [upperInt_zero]
  exact ENNReal.ofReal_pos.mpr hε

lemma lebInt_step {n : ℕ} (L : List (ℝ × Box n)) : lebInt (evalStep L) = stepInt L := by
  refine lebInt_eq_of_approx (isLebInt_step L) fun ε hε => ⟨L, ?_, by simp [hε.le]⟩
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero]
  rw [upperInt_zero]
  exact ENNReal.ofReal_pos.mpr hε

lemma isLebInt_zero {n : ℕ} : IsLebInt (fun _ : Fin n → ℝ => (0 : ℝ)) := isLebInt_step []
lemma lebInt_zero {n : ℕ} : lebInt (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 := lebInt_step []

lemma isLebInt_upperInt_lt_top {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    upperInt (fun y => ENNReal.ofReal |f y|) < ⊤ := by
  obtain ⟨L, hL⟩ := hf 1 one_pos
  have htri : ∀ y, ENNReal.ofReal |f y| ≤
      ENNReal.ofReal |f y - evalStep L y| + ENNReal.ofReal |evalStep L y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y| = |(f y - evalStep L y) + evalStep L y| := by congr 1; ring
      _ ≤ |f y - evalStep L y| + |evalStep L y| := abs_add_le _ _
  have hle := le_trans (upperInt_mono htri) (upperInt_add_le _ _)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_trans hL ENNReal.ofReal_lt_top, upperInt_step_lt_top L⟩)

lemma isLebInt_of_approx_isLebInt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (h : ∀ ε > 0, ∃ g : (Fin n → ℝ) → ℝ, IsLebInt g ∧
      upperInt (fun y => ENNReal.ofReal |f y - g y|) < ENNReal.ofReal ε) :
    IsLebInt f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨L, hgL⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨L, ?_⟩
  have htri : ∀ y, ENNReal.ofReal |f y - evalStep L y| ≤
      ENNReal.ofReal |f y - g y| + ENNReal.ofReal |g y - evalStep L y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y - evalStep L y| = |(f y - g y) + (g y - evalStep L y)| := by congr 1; ring
      _ ≤ |f y - g y| + |g y - evalStep L y| := abs_add_le _ _
  calc upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      ≤ upperInt (fun y => ENNReal.ofReal |f y - g y| + ENNReal.ofReal |g y - evalStep L y|) :=
        upperInt_mono htri
    _ ≤ upperInt (fun y => ENNReal.ofReal |f y - g y|) +
        upperInt (fun y => ENNReal.ofReal |g y - evalStep L y|) := upperInt_add_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hfg hgL
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf

lemma isLebInt_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (heq : ∀ y, f y = g y) :
    IsLebInt g := by
  have hfg : f = g := funext heq; exact hfg ▸ hf

lemma lebInt_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (heq : ∀ y, f y = g y) :
    lebInt f = lebInt g := by
  have hfg : f = g := funext heq; rw [hfg]

lemma isLebInt_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    IsLebInt (fun y => f y + g y) := by
  intro ε hε
  obtain ⟨Lf, hLf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Lg, hLg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Lf ++ Lg, ?_⟩
  have htri : ∀ y, ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y| ≤
      ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y| := by
    intro y
    rw [evalStep_append, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y + g y - (evalStep Lf y + evalStep Lg y)|
        = |(f y - evalStep Lf y) + (g y - evalStep Lg y)| := by congr 1; ring
      _ ≤ |f y - evalStep Lf y| + |g y - evalStep Lg y| := abs_add_le _ _
  calc upperInt (fun y => ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y|)
      ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y|) :=
        upperInt_mono htri
    _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y|) +
        upperInt (fun y => ENNReal.ofReal |g y - evalStep Lg y|) := upperInt_add_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hLf hLg
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf

lemma lebInt_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    lebInt (fun y => f y + g y) = lebInt f + lebInt g := by
  refine lebInt_eq_of_approx (isLebInt_add hf hg) fun ε hε => ?_
  obtain ⟨Lf, hLf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Lg, hLg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Lf ++ Lg, ?_, ?_⟩
  · have htri : ∀ y, ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y| ≤
        ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y| := by
      intro y
      rw [evalStep_append, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |f y + g y - (evalStep Lf y + evalStep Lg y)|
          = |(f y - evalStep Lf y) + (g y - evalStep Lg y)| := by congr 1; ring
        _ ≤ |f y - evalStep Lf y| + |g y - evalStep Lg y| := abs_add_le _ _
    calc upperInt (fun y => ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y|)
        ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y|) :=
          upperInt_mono htri
      _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y|) +
          upperInt (fun y => ENNReal.ofReal |g y - evalStep Lg y|) := upperInt_add_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hLf hLg
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf
  · rw [stepInt_append]
    have h1 := lebInt_spec hf (half_pos hε) hLf
    have h2 := lebInt_spec hg (half_pos hε) hLg
    calc |lebInt f + lebInt g - (stepInt Lf + stepInt Lg)|
        = |(lebInt f - stepInt Lf) + (lebInt g - stepInt Lg)| := by congr 1; ring
      _ ≤ |lebInt f - stepInt Lf| + |lebInt g - stepInt Lg| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring

lemma isLebInt_smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => c * f y) := by
  by_cases hc : c = 0
  · subst hc; simpa using isLebInt_zero
  intro ε hε
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨L, hL⟩ := hf (ε / |c|) (div_pos hε hc_pos)
  refine ⟨scaleStep c L, ?_⟩
  have heq : (fun y => ENNReal.ofReal |c * f y - evalStep (scaleStep c L) y|) =
      (fun y => ENNReal.ofReal |c| * ENNReal.ofReal |f y - evalStep L y|) := by
    ext y
    rw [evalStep_scale, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  rw [heq, upperInt_smul_eq hc_pos]
  calc ENNReal.ofReal |c| * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal (|c| * (ε / |c|)) := (ENNReal.ofReal_mul (abs_nonneg c)).symm
    _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc_pos.ne']

lemma lebInt_smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => c * f y) = c * lebInt f := by
  by_cases hc : c = 0
  · subst hc; simp [lebInt_zero]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine lebInt_eq_of_approx (isLebInt_smul c hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf (ε / |c|) (div_pos hε hc_pos)
  refine ⟨scaleStep c L, ?_, ?_⟩
  · have heq : (fun y => ENNReal.ofReal |c * f y - evalStep (scaleStep c L) y|) =
        (fun y => ENNReal.ofReal |c| * ENNReal.ofReal |f y - evalStep L y|) := by
      ext y; rw [evalStep_scale, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
    rw [heq, upperInt_smul_eq hc_pos]
    calc ENNReal.ofReal |c| * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
        < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal (|c| * (ε / |c|)) := (ENNReal.ofReal_mul (abs_nonneg c)).symm
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc_pos.ne']
  · rw [stepInt_scale, ← mul_sub, abs_mul]
    have h1 := lebInt_spec hf (div_pos hε hc_pos) hL
    calc |c| * |lebInt f - stepInt L| ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = ε := mul_div_cancel₀ _ hc_pos.ne'

lemma isLebInt_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    IsLebInt (fun y => f y - g y) := by
  convert isLebInt_add hf (isLebInt_smul (-1) hg) using 1; ext y; ring

lemma lebInt_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    lebInt (fun y => f y - g y) = lebInt f - lebInt g := by
  have heq : (fun y => f y - g y) = (fun y => f y + (-1) * g y) := by ext y; ring
  rw [heq, lebInt_add hf (isLebInt_smul (-1) hg), lebInt_smul (-1) hg]; ring

lemma isLebInt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsLebInt (f i)) :
    IsLebInt (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLebInt_zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact isLebInt_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma lebInt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsLebInt (f i)) :
    lebInt (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, lebInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lebInt_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := isLebInt_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [lebInt_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma lebInt_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hnn : ∀ y, 0 ≤ f y) :
    0 ≤ lebInt f := by
  by_contra hlt
  push_neg at hlt
  let ε := -lebInt f / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨L, hL⟩ := hf ε hε
  have hspec := lebInt_spec hf hε hL
  -- Bound -stepInt L ≤ upperInt |f - evalStep L| < ε
  have hneg_le : ENNReal.ofReal (-stepInt L) < ENNReal.ofReal ε := by
    have hLneg : stepInt (scaleStep (-1) L) = -stepInt L := by rw [stepInt_scale]; ring
    rw [← hLneg]
    have h1 : ENNReal.ofReal (stepInt (scaleStep (-1) L)) ≤
        upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) := by
      refine le_sInf ?_
      rintro v ⟨c, B, hc, hcov, rfl⟩
      refine stepInt_le_of_le_tsum (scaleStep (-1) L) c B hc fun y => ?_
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcov y)
      rw [evalStep_scale]
      have hfy := hnn y
      have hle : (-1) * evalStep L y ≤ f y - evalStep L y := by linarith
      exact le_trans hle (le_abs_self _)
    exact lt_of_le_of_lt h1 hL
  have hstep_ge : -stepInt L < ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp hneg_le
  have h1 := (abs_le.mp hspec).1
  dsimp only [ε] at hstep_ge h1
  linarith

lemma lebInt_mono {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g)
    (hle : ∀ y, f y ≤ g y) : lebInt f ≤ lebInt g := by
  have hnn : 0 ≤ lebInt (fun y => g y - f y) :=
    lebInt_nonneg (isLebInt_sub hg hf) fun y => sub_nonneg.mpr (hle y)
  rw [lebInt_sub hg hf] at hnn
  linarith

lemma isLebInt_translate {n : ℕ} (a : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => f (fun t => y t - a t)) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hf ε hε
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, shiftBox a p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => y t - a t) := by
    intro y
    clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_shiftBox] at ih ⊢
        rw [ih]
  refine ⟨L', ?_⟩
  simp_rw [heval]
  rwa [upperInt_translate a (fun y => ENNReal.ofReal |f y - evalStep L y|)]

lemma lebInt_translate {n : ℕ} (a : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => f (fun t => y t - a t)) = lebInt f := by
  refine lebInt_eq_of_approx (isLebInt_translate a hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf ε hε
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, shiftBox a p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => y t - a t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_shiftBox] at ih ⊢; rw [ih]
  have hstep : stepInt L' = stepInt L := by
    clear hL hf heval
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', stepInt, List.map_cons, List.sum_cons, boxVol_shiftBox] at ih ⊢; rw [ih]
  refine ⟨L', ?_, ?_⟩
  · simp_rw [heval]
    rwa [upperInt_translate a (fun y => ENNReal.ofReal |f y - evalStep L y|)]
  · rw [hstep]; exact lebInt_spec hf hε hL

lemma isLebInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => f (fun t => s * y t)) := by
  intro ε hε
  have hsn : 0 < s ^ n := pow_pos hs n
  obtain ⟨L, hL⟩ := hf (ε * s ^ n) (mul_pos hε hsn)
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, dilateBox (inv_pos.mpr hs) p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => s * y t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_dilateBox, inv_inv] at ih ⊢
        rw [ih]
  refine ⟨L', ?_⟩
  simp_rw [heval]
  rw [upperInt_dilate hs (fun y => ENNReal.ofReal |f y - evalStep L y|)]
  have hpos : 0 < (s⁻¹) ^ n := pow_pos (inv_pos.mpr hs) n
  calc ENNReal.ofReal ((s⁻¹) ^ n) * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      < ENNReal.ofReal ((s⁻¹) ^ n) * ENNReal.ofReal (ε * s ^ n) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal ((s⁻¹) ^ n * (ε * s ^ n)) := (ENNReal.ofReal_mul hpos.le).symm
    _ = ENNReal.ofReal ε := by
        congr 1; rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]

lemma lebInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => f (fun t => s * y t)) = (s⁻¹) ^ n * lebInt f := by
  have hsn : 0 < s ^ n := pow_pos hs n
  have hpos : 0 < (s⁻¹) ^ n := pow_pos (inv_pos.mpr hs) n
  refine lebInt_eq_of_approx (isLebInt_dilate hs hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf (ε * s ^ n) (mul_pos hε hsn)
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, dilateBox (inv_pos.mpr hs) p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => s * y t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_dilateBox, inv_inv] at ih ⊢
        rw [ih]
  have hstep : stepInt L' = (s⁻¹) ^ n * stepInt L := by
    clear hL hf heval
    induction L with
    | nil => simp [L', stepInt]
    | cons p L ih =>
        simp only [L', stepInt, List.map_cons, List.sum_cons, boxVol_dilateBox] at ih ⊢
        rw [ih]; ring
  refine ⟨L', ?_, ?_⟩
  · simp_rw [heval]
    rw [upperInt_dilate hs (fun y => ENNReal.ofReal |f y - evalStep L y|)]
    calc ENNReal.ofReal ((s⁻¹) ^ n) * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
        < ENNReal.ofReal ((s⁻¹) ^ n) * ENNReal.ofReal (ε * s ^ n) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal ((s⁻¹) ^ n * (ε * s ^ n)) := (ENNReal.ofReal_mul hpos.le).symm
      _ = ENNReal.ofReal ε := by
          congr 1; rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]
  · rw [hstep, ← mul_sub, abs_mul, abs_of_pos hpos]
    have h1 := lebInt_spec hf (mul_pos hε hsn) hL
    calc (s⁻¹) ^ n * |lebInt f - stepInt L| ≤ (s⁻¹) ^ n * (ε * s ^ n) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ε := by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]

/-- 1D Daniell–Lebesgue integrability wrapper. -/
def IsLebInt1 (f : ℝ → ℝ) : Prop := IsLebInt (fun y : Fin 1 → ℝ => f (y 0))

/-- 1D Daniell–Lebesgue integral wrapper. -/
noncomputable def lebInt1 (f : ℝ → ℝ) : ℝ := lebInt (fun y : Fin 1 → ℝ => f (y 0))

lemma isLebInt1_box1 {a b : ℝ} (hab : a ≤ b) : IsLebInt1 (box1 a b) := by
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  refine isLebInt_congr (isLebInt_step [(1, B)]) fun y => ?_
  simp [evalStep, boxInd, B]

lemma lebInt1_box1 {a b : ℝ} (hab : a ≤ b) : lebInt1 (box1 a b) = b - a := by
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  have heq : lebInt1 (box1 a b) = lebInt (evalStep [(1, B)]) :=
    lebInt_congr fun y => by simp [evalStep, boxInd, B]
  rw [heq, lebInt_step]
  simp [stepInt, boxVol, B]

lemma isLebInt1_add {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    IsLebInt1 (fun x => f x + g x) := isLebInt_add hf hg

lemma lebInt1_add {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    lebInt1 (fun x => f x + g x) = lebInt1 f + lebInt1 g := lebInt_add hf hg

lemma isLebInt1_sub {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    IsLebInt1 (fun x => f x - g x) := isLebInt_sub hf hg

lemma lebInt1_sub {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    lebInt1 (fun x => f x - g x) = lebInt1 f - lebInt1 g := lebInt_sub hf hg

lemma isLebInt1_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => c * f x) := isLebInt_smul c hf

lemma lebInt1_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => c * f x) = c * lebInt1 f := lebInt_smul c hf

lemma lebInt1_mono {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) (hle : ∀ x, f x ≤ g x) :
    lebInt1 f ≤ lebInt1 g := lebInt_mono hf hg fun y => hle (y 0)

lemma isLebInt1_translate (a : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => f (x - a)) := isLebInt_translate (fun _ => a) hf

lemma lebInt1_translate (a : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => f (x - a)) = lebInt1 f := lebInt_translate (fun _ => a) hf

lemma isLebInt1_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => f (s * x)) := isLebInt_dilate hs hf

lemma lebInt1_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => f (s * x)) = s⁻¹ * lebInt1 f := by
  simpa using lebInt_dilate hs hf

lemma isLebInt1_neg_box (B : Box 1) :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |boxInd B (-y) - boxInd ⟨fun _ => -B.hi 0, fun _ => -B.lo 0, fun _ => neg_le_neg (B.le 0)⟩ y|) = 0 := by
  refine le_antisymm ?_ (zero_le _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  let η : ℝ := (ε : ℝ) / 2
  have hη : 0 < η := half_pos hε
  let B₁ : Box 1 := ⟨fun _ => -B.lo 0, fun _ => -B.lo 0 + η, fun _ => by linarith⟩
  let B₂ : Box 1 := ⟨fun _ => -B.hi 0, fun _ => -B.hi 0 + η, fun _ => by linarith⟩
  let Bneg : Box 1 := ⟨fun _ => -B.hi 0, fun _ => -B.lo 0, fun _ => neg_le_neg (B.le 0)⟩
  have hpt : ∀ y : Fin 1 → ℝ,
      ENNReal.ofReal |boxInd B (-y) - boxInd Bneg y| ≤
        ENNReal.ofReal (1 * boxInd B₁ y) + ENNReal.ofReal (1 * boxInd B₂ y) := by
    intro y
    rw [← ENNReal.ofReal_add (by simp [boxInd_nonneg]) (by simp [boxInd_nonneg])]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [one_mul, boxInd, Fin.prod_univ_one, box1, B₁, B₂, Bneg, Pi.neg_apply]
    by_cases h1 : y 0 = -B.lo 0
    · simp only [h1]
      have hbox1 : (if -B.lo 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.lo 0 + η then (1 : ℝ) else 0) = 1 :=
        if_pos ⟨le_rfl, by linarith⟩
      have h2 : 0 ≤ (if -B.hi 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.hi 0 + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : |(if B.lo 0 ≤ - -B.lo 0 ∧ - -B.lo 0 < B.hi 0 then (1 : ℝ) else 0) -
          (if -B.hi 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.lo 0 then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      linarith
    · by_cases h2 : y 0 = -B.hi 0
      · simp only [h2]
        have hbox2 : (if -B.hi 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.hi 0 + η then (1 : ℝ) else 0) = 1 :=
          if_pos ⟨le_rfl, by linarith⟩
        have h3 : 0 ≤ (if -B.lo 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.lo 0 + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h4 : |(if B.lo 0 ≤ - -B.hi 0 ∧ - -B.hi 0 < B.hi 0 then (1 : ℝ) else 0) -
            (if -B.hi 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.lo 0 then 1 else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        linarith
      · have hiff : (B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0) ↔ (-B.hi 0 ≤ y 0 ∧ y 0 < -B.lo 0) := by
          constructor
          · rintro ⟨ha, hb⟩
            exact ⟨by linarith, lt_of_le_of_ne (by linarith) h1⟩
          · rintro ⟨ha, hb⟩
            exact ⟨by linarith, lt_of_le_of_ne (by linarith) (fun heq => h2 (by linarith))⟩
        have hdiff0 : (if B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0 then (1 : ℝ) else 0) -
            (if -B.hi 0 ≤ y 0 ∧ y 0 < -B.lo 0 then 1 else 0) = 0 := by
          by_cases hc : B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0
          · rw [if_pos hc, if_pos (hiff.mp hc), sub_self]
          · rw [if_neg hc, if_neg (mt hiff.mpr hc), sub_self]
        rw [hdiff0, abs_zero]
        have ha : 0 ≤ (if -B.lo 0 ≤ y 0 ∧ y 0 < -B.lo 0 + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hb : 0 ≤ (if -B.hi 0 ≤ y 0 ∧ y 0 < -B.hi 0 + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |boxInd B (-y) - boxInd Bneg y|)
      ≤ upperInt (fun y => ENNReal.ofReal (1 * boxInd B₁ y)) +
        upperInt (fun y => ENNReal.ofReal (1 * boxInd B₂ y)) :=
        le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    _ ≤ ENNReal.ofReal (1 * boxVol B₁) + ENNReal.ofReal (1 * boxVol B₂) :=
        add_le_add (upperInt_boxInd_le zero_le_one B₁) (upperInt_boxInd_le zero_le_one B₂)
    _ = (ε : ℝ≥0∞) := by
        have hv1 : 1 * boxVol B₁ = η := by simp [boxVol, B₁]
        have hv2 : 1 * boxVol B₂ = η := by simp [boxVol, B₂]
        rw [hv1, hv2, ← ENNReal.ofReal_add hη.le hη.le]
        have h2η : η + η = (ε : ℝ) := by dsimp only [η]; ring
        rw [h2η, ENNReal.ofReal_coe_nnreal]

/-- Negated 1D box list `[-hi, -lo)` preserving elementary step integral. -/
def negStep1 (L : List (ℝ × Box 1)) : List (ℝ × Box 1) :=
  L.map fun p => (p.1, ⟨fun _ => -p.2.hi 0, fun _ => -p.2.lo 0, fun _ => neg_le_neg (p.2.le 0)⟩)

lemma stepInt_negStep1 (L : List (ℝ × Box 1)) : stepInt (negStep1 L) = stepInt L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
      simp only [negStep1, stepInt, List.map_cons, List.sum_cons, boxVol, Fin.prod_univ_one] at ih ⊢
      rw [ih]; ring

lemma upperInt_negStep1_diff (L : List (ℝ × Box 1)) :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) = 0 := by
  refine le_antisymm ?_ (zero_le _)
  induction L with
  | nil => simp [negStep1, evalStep, upperInt_zero]
  | cons p L ih =>
      let Bneg : Box 1 := ⟨fun _ => -p.2.hi 0, fun _ => -p.2.lo 0, fun _ => neg_le_neg (p.2.le 0)⟩
      have htri : ∀ y : Fin 1 → ℝ,
          ENNReal.ofReal |evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y| ≤
          ENNReal.ofReal |p.1| * ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y| +
          ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
        intro y
        rw [← ENNReal.ofReal_mul (abs_nonneg p.1),
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hEq : evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y =
            p.1 * (boxInd p.2 (-y) - boxInd Bneg y) + (evalStep L (-y) - evalStep (negStep1 L) y) := by
          simp only [negStep1, evalStep, List.map_cons, List.sum_cons, Bneg]; ring
        rw [hEq]
        calc |p.1 * (boxInd p.2 (-y) - boxInd Bneg y) + (evalStep L (-y) - evalStep (negStep1 L) y)|
            ≤ |p.1 * (boxInd p.2 (-y) - boxInd Bneg y)| + |evalStep L (-y) - evalStep (negStep1 L) y| :=
              abs_add_le _ _
          _ = |p.1| * |boxInd p.2 (-y) - boxInd Bneg y| + |evalStep L (-y) - evalStep (negStep1 L) y| := by
              rw [abs_mul]
      calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y|)
          ≤ upperInt (fun y => ENNReal.ofReal |p.1| * ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y|) +
            upperInt (fun y => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
            le_trans (upperInt_mono htri) (upperInt_add_le _ _)
        _ ≤ ENNReal.ofReal |p.1| * upperInt (fun y => ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y|) + 0 :=
            add_le_add (upperInt_smul_le (abs_nonneg p.1) _) ih
        _ = 0 := by rw [isLebInt1_neg_box p.2, mul_zero, add_zero]

lemma isLebInt1_neg {f : ℝ → ℝ} (hf : IsLebInt1 f) : IsLebInt1 (fun x => f (-x)) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hf ε hε
  refine ⟨negStep1 L, ?_⟩
  have htri : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y| ≤
      ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)| + ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.neg_apply]
    calc |f (-y 0) - evalStep (negStep1 L) y|
        = |(f (-y 0) - evalStep L (-y)) + (evalStep L (-y) - evalStep (negStep1 L) y)| := by congr 1; ring
      _ ≤ |f (-y 0) - evalStep L (-y)| + |evalStep L (-y) - evalStep (negStep1 L) y| := abs_add_le _ _
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y|)
      ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)|) +
        upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
    _ = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|) := by
        rw [upperInt_negStep1_diff L, add_zero,
          upperInt_neg (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|)]
    _ < ENNReal.ofReal ε := hL

lemma lebInt1_neg {f : ℝ → ℝ} (hf : IsLebInt1 f) : lebInt1 (fun x => f (-x)) = lebInt1 f := by
  refine lebInt_eq_of_approx (isLebInt1_neg hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf ε hε
  refine ⟨negStep1 L, ?_, ?_⟩
  · have htri : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y| ≤
        ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)| + ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
      intro y
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Pi.neg_apply]
      calc |f (-y 0) - evalStep (negStep1 L) y|
          = |(f (-y 0) - evalStep L (-y)) + (evalStep L (-y) - evalStep (negStep1 L) y)| := by congr 1; ring
        _ ≤ |f (-y 0) - evalStep L (-y)| + |evalStep L (-y) - evalStep (negStep1 L) y| := abs_add_le _ _
    calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y|)
        ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)|) +
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
          le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      _ = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|) := by
          rw [upperInt_negStep1_diff L, add_zero,
            upperInt_neg (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|)]
      _ < ENNReal.ofReal ε := hL
  · rw [stepInt_negStep1 L]; exact lebInt_spec hf hε hL

/-- Product of step function representations `L₀ (1D)` and `L₁ (nD)`. -/
def consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) : List (ℝ × Box (n + 1)) :=
  L₀.flatMap fun p => L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)

lemma evalStep_consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) (y : Fin (n + 1) → ℝ) :
    evalStep (consStep L₀ L₁) y = evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) := by
  have hone : ∀ p : ℝ × Box 1,
      evalStep (L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)) y =
        (p.1 * boxInd p.2 (fun _ => y 0)) * evalStep L₁ (fun t => y t.succ) := by
    intro p
    induction L₁ with
    | nil => simp [evalStep]
    | cons q L₁ ih =>
        simp only [evalStep, List.map_cons, List.sum_cons, boxInd_consBox] at ih ⊢
        rw [ih]; ring
  induction L₀ with
  | nil => simp [consStep, evalStep]
  | cons p L₀ ih =>
      simp only [consStep, List.flatMap_cons] at ih ⊢
      rw [evalStep_append, hone p, ih]
      simp only [evalStep, List.map_cons, List.sum_cons]
      ring

lemma stepInt_consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) :
    stepInt (consStep L₀ L₁) = stepInt L₀ * stepInt L₁ := by
  have hone : ∀ p : ℝ × Box 1,
      stepInt (L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)) = (p.1 * boxVol p.2) * stepInt L₁ := by
    intro p
    induction L₁ with
    | nil => simp [stepInt]
    | cons q L₁ ih =>
        simp only [stepInt, List.map_cons, List.sum_cons, boxVol_consBox] at ih ⊢
        rw [ih]; ring
  induction L₀ with
  | nil => simp [consStep, stepInt]
  | cons p L₀ ih =>
      simp only [consStep, List.flatMap_cons] at ih ⊢
      rw [stepInt_append, hone p, ih]
      simp only [stepInt, List.map_cons, List.sum_cons]
      ring

/-- Product Fubini step (1D × nD). -/
lemma isLebInt_cons_prod {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : IsLebInt1 f) (hg : IsLebInt g) :
    IsLebInt (fun y : Fin (n + 1) → ℝ => f (y 0) * g (fun t => y t.succ)) := by
  have hf_lt : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) < ⊤ := isLebInt_upperInt_lt_top hf
  have hg_lt : upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) < ⊤ := isLebInt_upperInt_lt_top hg
  set Mf := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|)).toReal
  set Mg := (upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMg_eq : ENNReal.ofReal Mg = upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) :=
    ENNReal.ofReal_toReal hg_lt.ne
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (Mf + Mg + 2)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * (Mf + Mg + 2) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (Mf + Mg + 2)) := min_le_right _ _
    have hden : 0 < 2 * (Mf + Mg + 2) := by linarith
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  obtain ⟨L₀, hL₀⟩ := hf δ hδ_pos
  obtain ⟨L₁, hL₁⟩ := hg δ hδ_pos
  refine ⟨consStep L₀ L₁, ?_⟩
  have htri : ∀ y : Fin (n + 1) → ℝ,
      ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y| ≤
        ENNReal.ofReal |f (y 0) - evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)| +
        ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)| := by
    intro y
    rw [evalStep_consStep, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : f (y 0) * g (fun t => y t.succ) - evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) =
        (f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
        evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)) := by ring
    rw [hEq]
    calc |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
            evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))|
        ≤ |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ)| +
          |evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))| := abs_add_le _ _
      _ = |f (y 0) - evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ)| +
          |evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)| := by
          rw [abs_mul, abs_mul]
  have hs0_bound : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) ≤
      ENNReal.ofReal (Mf + δ) := by
    have ht : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |evalStep L₀ y| ≤
        ENNReal.ofReal |f (y 0)| + ENNReal.ofReal |f (y 0) - evalStep L₀ y| := by
      intro y
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |evalStep L₀ y| = |f (y 0) - (f (y 0) - evalStep L₀ y)| := by congr 1; ring
        _ ≤ |f (y 0)| + |f (y 0) - evalStep L₀ y| := abs_sub _ _
    calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
        ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) +
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) :=
          le_trans (upperInt_mono ht) (upperInt_add_le _ _)
      _ ≤ ENNReal.ofReal Mf + ENNReal.ofReal δ := add_le_add hMf_eq.ge hL₀.le
      _ = ENNReal.ofReal (Mf + δ) := (ENNReal.ofReal_add hMf_nn hδ_pos.le).symm
  have h1 := upperInt_cons_prod_le
    (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|)
    (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)
    (lt_trans hL₀ ENNReal.ofReal_lt_top).ne hg_lt.ne
  have h2 := upperInt_cons_prod_le
    (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
    (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|)
    (upperInt_step_lt_top L₀).ne (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
  calc upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y|)
      ≤ upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)|) +
        upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
    _ ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) * upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) +
        upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) * upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|) :=
        add_le_add h1 h2
    _ ≤ ENNReal.ofReal δ * ENNReal.ofReal Mg + ENNReal.ofReal (Mf + δ) * ENNReal.ofReal δ :=
        add_le_add (mul_le_mul' hL₀.le hMg_eq.ge) (mul_le_mul' hs0_bound hL₁.le)
    _ = ENNReal.ofReal (δ * Mg + (Mf + δ) * δ) := by
        rw [← ENNReal.ofReal_mul hδ_pos.le, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
        nlinarith

lemma lebInt_cons_prod {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : IsLebInt1 f) (hg : IsLebInt g) :
    lebInt (fun y : Fin (n + 1) → ℝ => f (y 0) * g (fun t => y t.succ)) = lebInt1 f * lebInt g := by
  have hf_lt : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) < ⊤ := isLebInt_upperInt_lt_top hf
  have hg_lt : upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) < ⊤ := isLebInt_upperInt_lt_top hg
  set Mf := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|)).toReal
  set Mg := (upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMg_eq : ENNReal.ofReal Mg = upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) :=
    ENNReal.ofReal_toReal hg_lt.ne
  refine lebInt_eq_of_approx (isLebInt_cons_prod hf hg) fun ε hε => ?_
  let K : ℝ := Mf + Mg + |lebInt1 f| + |lebInt g| + 2
  have hK_pos : 0 < K := by dsimp only [K]; linarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]
  let δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * K ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * K) := min_le_right _ _
    have h2 := (le_div_iff₀ (by linarith : 0 < 2 * K)).mp h1
    linarith
  obtain ⟨L₀, hL₀⟩ := hf δ hδ_pos
  obtain ⟨L₁, hL₁⟩ := hg δ hδ_pos
  refine ⟨consStep L₀ L₁, ?_, ?_⟩
  · have htri : ∀ y : Fin (n + 1) → ℝ,
        ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y| ≤
          ENNReal.ofReal |f (y 0) - evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)| +
          ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)| := by
      intro y
      rw [evalStep_consStep, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hEq : f (y 0) * g (fun t => y t.succ) - evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) =
          (f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
          evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)) := by ring
      rw [hEq]
      calc |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
              evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))|
          ≤ |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ)| +
            |evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))| := abs_add_le _ _
        _ = |f (y 0) - evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ)| +
            |evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)| := by
            rw [abs_mul, abs_mul]
    have hs0_bound : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) ≤
        ENNReal.ofReal (Mf + δ) := by
      have ht : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |evalStep L₀ y| ≤
          ENNReal.ofReal |f (y 0)| + ENNReal.ofReal |f (y 0) - evalStep L₀ y| := by
        intro y
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |evalStep L₀ y| = |f (y 0) - (f (y 0) - evalStep L₀ y)| := by congr 1; ring
          _ ≤ |f (y 0)| + |f (y 0) - evalStep L₀ y| := abs_sub _ _
      calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
          ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) +
            upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) :=
            le_trans (upperInt_mono ht) (upperInt_add_le _ _)
        _ ≤ ENNReal.ofReal Mf + ENNReal.ofReal δ := add_le_add hMf_eq.ge hL₀.le
        _ = ENNReal.ofReal (Mf + δ) := (ENNReal.ofReal_add hMf_nn hδ_pos.le).symm
    have h1 := upperInt_cons_prod_le
      (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|)
      (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)
      (lt_trans hL₀ ENNReal.ofReal_lt_top).ne hg_lt.ne
    have h2 := upperInt_cons_prod_le
      (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
      (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|)
      (upperInt_step_lt_top L₀).ne (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
    calc upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y|)
        ≤ upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)|) +
          upperInt (fun y : Fin (n + 1) → ℝ => ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)|) :=
          le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      _ ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) * upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) +
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) * upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|) :=
          add_le_add h1 h2
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal Mg + ENNReal.ofReal (Mf + δ) * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul' hL₀.le hMg_eq.ge) (mul_le_mul' hs0_bound hL₁.le)
      _ = ENNReal.ofReal (δ * Mg + (Mf + δ) * δ) := by
          rw [← ENNReal.ofReal_mul hδ_pos.le, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          dsimp only [K] at hδ_mul
          nlinarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]
  · rw [stepInt_consStep]
    have h1 : |lebInt1 f - stepInt L₀| ≤ δ := lebInt_spec hf hδ_pos hL₀
    have h2 : |lebInt g - stepInt L₁| ≤ δ := lebInt_spec hg hδ_pos hL₁
    have hs0 : |stepInt L₀| ≤ |lebInt1 f| + δ := by
      have ht : |stepInt L₀| ≤ |lebInt1 f| + |lebInt1 f - stepInt L₀| := by
        calc |stepInt L₀| = |lebInt1 f - (lebInt1 f - stepInt L₀)| := by congr 1; ring
          _ ≤ |lebInt1 f| + |lebInt1 f - stepInt L₀| := abs_sub _ _
      linarith
    have hEq : lebInt1 f * lebInt g - stepInt L₀ * stepInt L₁ =
        (lebInt1 f - stepInt L₀) * lebInt g + stepInt L₀ * (lebInt g - stepInt L₁) := by ring
    rw [hEq]
    calc |(lebInt1 f - stepInt L₀) * lebInt g + stepInt L₀ * (lebInt g - stepInt L₁)|
        ≤ |(lebInt1 f - stepInt L₀) * lebInt g| + |stepInt L₀ * (lebInt g - stepInt L₁)| := abs_add_le _ _
      _ = |lebInt1 f - stepInt L₀| * |lebInt g| + |stepInt L₀| * |lebInt g - stepInt L₁| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ * |lebInt g| + (|lebInt1 f| + δ) * δ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul hs0 h2 (abs_nonneg _) (by linarith [abs_nonneg (lebInt1 f)]))
      _ ≤ ε := by
          dsimp only [K] at hδ_mul
          nlinarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]

/-- Full `n`-dimensional product Fubini theorem for `IsLebInt` and `lebInt`. -/
lemma isLebInt_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ t, IsLebInt1 (f t)) :
    IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (y t)) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
      refine isLebInt_congr (isLebInt_step [(1, B0)]) fun y => by simp [evalStep, boxInd]
  | succ n ih =>
      have htail : IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (y t)) :=
        ih (fun t => f t.succ) (fun t => hf t.succ)
      have hcons := isLebInt_cons_prod (hf 0) htail
      refine isLebInt_congr hcons fun y => ?_
      exact (Fin.prod_univ_succ (fun t : Fin (n + 1) => f t (y t))).symm

lemma lebInt_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ t, IsLebInt1 (f t)) :
    lebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (y t)) = ∏ t : Fin n, lebInt1 (f t) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
      have heq : lebInt (fun _ : Fin 0 → ℝ => (1 : ℝ)) = lebInt (evalStep [(1, B0)]) :=
        lebInt_congr fun y => by simp [evalStep, boxInd]
      rw [heq, lebInt_step]; simp [stepInt, boxVol]
  | succ n ih =>
      have htail : IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (y t)) :=
        isLebInt_prod (fun t => f t.succ) (fun t => hf t.succ)
      have heq : lebInt (fun y : Fin (n + 1) → ℝ => ∏ t : Fin (n + 1), f t (y t)) =
          lebInt (fun y : Fin (n + 1) → ℝ => f 0 (y 0) * ∏ t : Fin n, f t.succ (y t.succ)) :=
        lebInt_congr fun y => Fin.prod_univ_succ (fun t : Fin (n + 1) => f t (y t))
      rw [heq, lebInt_cons_prod (hf 0) htail, ih (fun t => f t.succ) (fun t => hf t.succ),
        Fin.prod_univ_succ]

/-- Every continuous function restricted to a bounded interval `[a, b)` is `IsLebInt1`. -/
lemma isLebInt1_continuous_mul_box1 {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    IsLebInt1 (fun x => f x * box1 a b x) := by
  by_cases hlt : a = b
  · subst hlt
    refine isLebInt_congr isLebInt_zero fun y => ?_
    simp only [box1]
    rw [if_neg (by rintro ⟨h1, h2⟩; linarith), mul_zero]
  have hab_lt : a < b := lt_of_le_of_ne hab hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  let tol : ℝ := ε / (2 * (b - a))
  have htol : 0 < tol := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hball⟩ := huc tol htol
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_pos
  have hh_lt_δ : h < δ := by
    have hM_gt : (b - a) / δ < (M : ℝ) := by
      have : (N : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith
    have := (div_lt_iff₀ hδ).mp hM_gt
    exact (div_lt_iff₀ hM_pos).mpr (by linarith)
  let L : List (ℝ × Box 1) := (List.range M).map fun (k : ℕ) =>
    (f (a + (k : ℝ) * h),
      ⟨fun _ => a + (k : ℝ) * h, fun _ => a + ((k : ℝ) + 1) * h, fun _ => by linarith⟩)
  have hL_eval : ∀ x : ℝ, evalStep L (fun _ => x) =
      ∑ k ∈ Finset.range M, f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x := by
    intro x
    simp only [L, evalStep, List.map_map, boxInd, Fin.prod_univ_one]
    rfl
  have hpt : ∀ x : ℝ, |f x * box1 a b x - evalStep L (fun _ => x)| ≤ tol * box1 a b x := by
    intro x
    rw [hL_eval x]
    by_cases hx : a ≤ x ∧ x < b
    · -- Find the unique subinterval k with a + k*h ≤ x < a + (k+1)*h
      have hdiv_nn : 0 ≤ (x - a) / h := div_nonneg (by linarith) hh_pos.le
      have hdiv_lt : (x - a) / h < (M : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        linarith
      let k₀ : ℕ := Nat.floor ((x - a) / h)
      have hk₀_lt : k₀ < M := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      have hk₀_le : (k₀ : ℝ) ≤ (x - a) / h := Nat.floor_le hdiv_nn
      have hk₀_gt : (x - a) / h < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hx_in : a + (k₀ : ℝ) * h ≤ x ∧ x < a + ((k₀ : ℝ) + 1) * h := by
        have h1 := (le_div_iff₀ hh_pos).mp hk₀_le
        have h2 := (div_lt_iff₀ hh_pos).mp hk₀_gt
        exact ⟨by linarith, by linarith⟩
      have hsum_single : ∑ k ∈ Finset.range M,
          f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x =
          f (a + (k₀ : ℝ) * h) := by
        rw [Finset.sum_eq_single k₀]
        · simp only [box1, if_pos hx_in, mul_one]
        · intro k _ hkne
          simp only [box1]
          rw [if_neg, mul_zero]
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            nlinarith
        · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
      rw [hsum_single]
      simp only [box1, if_pos hx, mul_one]
      have hx_Icc : x ∈ Set.Icc a b := ⟨hx.1, hx.2.le⟩
      have hk₀_Icc : a + (k₀ : ℝ) * h ∈ Set.Icc a b := by
        have hk_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
        have hk_leM : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_lt.le
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        exact ⟨by nlinarith, by nlinarith⟩
      have hdist_lt : dist x (a + (k₀ : ℝ) * h) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx_in.1])]
        linarith [hx_in.2]
      have hf_lt := hball x hx_Icc (a + (k₀ : ℝ) * h) hk₀_Icc hdist_lt
      rw [Real.dist_eq] at hf_lt
      exact hf_lt.le
    · -- Outside [a, b), both terms are 0
      have hbox0 : box1 a b x = 0 := by simp [box1, hx]
      have hsum0 : ∑ k ∈ Finset.range M,
          f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        simp only [box1]
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2⟩
        apply hx
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hbox0, hsum0, mul_zero, sub_zero, abs_zero, mul_zero]
  refine ⟨L, ?_⟩
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  have hle : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) * box1 a b (y 0) - evalStep L y|) ≤
      ENNReal.ofReal (tol * boxVol B) := by
    refine le_trans (upperInt_mono fun y => ENNReal.ofReal_le_ofReal ?_) (upperInt_boxInd_le htol.le B)
    have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    calc |f (y 0) * box1 a b (y 0) - evalStep L y|
        = |f (y 0) * box1 a b (y 0) - evalStep L (fun _ => y 0)| := by rw [← hy]
      _ ≤ tol * box1 a b (y 0) := hpt (y 0)
      _ = tol * boxInd B y := by simp [boxInd, B]
  refine lt_of_le_of_lt hle ?_
  refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
  have hbv : boxVol B = b - a := by simp [boxVol, B]
  rw [hbv]; dsimp only [tol]
  have hba : (b - a) ≠ 0 := by linarith
  have hcancel : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp [hba]
  linarith

/-- 1D positive-side exponential tail bound on `x ≥ R`. -/
lemma upperInt1_exp_pos_tail_le {a : ℝ} (ha : 0 < a) (R : ℕ) :
    upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) ≤
    ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hpow_nat : ∀ m : ℕ, realExp (-a * (m : ℝ)) = (realExp (-a)) ^ m := by
    intro m
    induction m with
    | zero => simp [realExp_zero]
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, realExp_add, ih, pow_succ]
  let c : ℕ → ℝ := fun k => realExp (-a * ((R : ℝ) + (k : ℝ)))
  let B : ℕ → Box 1 := fun k =>
    ⟨fun _ => (R : ℝ) + (k : ℝ), fun _ => (R : ℝ) + (k : ℝ) + 1, fun _ => by linarith⟩
  have hc : ∀ k, 0 ≤ c k := fun k => (realExp_pos _).le
  have hcov : ∀ y : Fin 1 → ℝ,
      (if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    split_ifs with hy
    · let j : ℕ := Nat.floor (y 0 - (R : ℝ))
      have hj1 : (j : ℝ) ≤ y 0 - (R : ℝ) := Nat.floor_le (by linarith)
      have hj2 : y 0 - (R : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      refine le_trans ?_ (ENNReal.le_tsum j)
      have hB : boxInd (B j) y = 1 := by
        simp only [B, boxInd, Fin.prod_univ_one, box1]
        rw [if_pos ⟨by linarith, by linarith⟩]
      rw [hB, mul_one]
      exact ENNReal.ofReal_le_ofReal (realExp_mono (by nlinarith))
    · exact zero_le _
  have hvol_eq : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
    have hterm : ∀ k : ℕ, c k * boxVol (B k) = (realExp (-a)) ^ R * (realExp (-a)) ^ k := by
      intro k
      have hbv : boxVol (B k) = 1 := by simp [boxVol, B]
      rw [hbv, mul_one]
      dsimp only [c]
      rw [mul_add, realExp_add, hpow_nat R, hpow_nat k]
    simp_rw [hterm]
    have hsumm : Summable (fun k : ℕ => (realExp (-a)) ^ R * (realExp (-a)) ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]
  rw [← hvol_eq]
  exact sInf_le ⟨c, B, hc, hcov, rfl⟩

/-- 1D two-sided exponential tail bound on `|x| ≥ R`. -/
lemma upperInt1_exp_tail_le {a : ℝ} (ha : 0 < a) (R : ℕ) :
    upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) ≤
    ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hpt : ∀ y : Fin 1 → ℝ,
      (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) ≤
      (if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) +
      (if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) := by
    intro y
    by_cases hpos : 0 ≤ y 0
    · rw [abs_of_nonneg hpos]; exact le_self_add
    · push_neg at hpos
      rw [abs_of_neg hpos]; simp only [Pi.neg_apply]; exact le_add_self
  have h1 := upperInt1_exp_pos_tail_le ha R
  have h2 : upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) ≤
      ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
    rw [upperInt_neg (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0)]
    exact h1
  have hnn : 0 ≤ (realExp (-a)) ^ R / (1 - realExp (-a)) := div_nonneg (pow_nonneg hr_pos.le R) (by linarith)
  calc upperInt (fun y : Fin 1 → ℝ => if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0)
      ≤ upperInt (fun y : Fin 1 → ℝ => if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) +
        upperInt (fun y : Fin 1 → ℝ => if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) :=
        le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    _ ≤ ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) +
        ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) := by
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Every continuous 1D function with exponential decay `|f x| ≤ C * exp (-a * |x|)` is `IsLebInt1`. -/
lemma isLebInt1_of_continuous_exp_dom {f : ℝ → ℝ} (hf : Continuous f)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hdom : ∀ x, |f x| ≤ C * realExp (-a * |x|)) :
    IsLebInt1 f := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  refine isLebInt_of_approx_isLebInt fun ε hε => ?_
  have hlim : Tendsto (fun R : ℕ => C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a)))) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    have h1 := ((h0.const_mul 2).div_const (1 - realExp (-a))).const_mul C
    simpa using h1
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨R, hR⟩ := hlim ε hε
  have hR_lt : C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) < ε := by
    have h := hR R le_rfl
    have h1mr : 0 < 1 - realExp (-a) := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let g : (Fin 1 → ℝ) → ℝ := fun y => f (y 0) * box1 (-(R : ℝ)) (R : ℝ) (y 0)
  have hg : IsLebInt g := isLebInt1_continuous_mul_box1 hf (by linarith [Nat.cast_nonneg (α := ℝ) R])
  refine ⟨g, hg, ?_⟩
  have hpt : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (y 0) - g y| ≤
      ENNReal.ofReal C * (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) := by
    intro y
    dsimp only [g]
    by_cases hy : -(R : ℝ) ≤ y 0 ∧ y 0 < (R : ℝ)
    · simp only [box1, if_pos hy, mul_one, sub_self, abs_zero, ENNReal.ofReal_zero]; exact zero_le _
    · have hge : (R : ℝ) ≤ |y 0| := by
        by_contra hlt; push_neg at hlt
        exact hy ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
      simp only [box1, if_neg hy, mul_zero, sub_zero, if_pos hge]
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hdom (y 0))
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - g y|)
      ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal C *
          (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0)) := upperInt_mono hpt
    _ ≤ ENNReal.ofReal C * upperInt (fun y : Fin 1 → ℝ =>
          if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) := upperInt_smul_le hC _
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) :=
        mul_le_mul_right (upperInt1_exp_tail_le ha R) _
    _ = ENNReal.ofReal (C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a)))) :=
        (ENNReal.ofReal_mul hC).symm
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hR_lt

/-- Quadratic Gaussian exponent domination: for `α > 0`, `exp (-α x² + β |x|) ≤ C * exp (-|x|)`. -/
lemma realExp_quad_dom {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C > 0, ∀ x : ℝ, realExp (-α * x ^ 2 + β * |x|) ≤ C * realExp (-|x|) := by
  let M : ℝ := (β + 1) ^ 2 / (4 * α)
  refine ⟨realExp M, realExp_pos M, fun x => ?_⟩
  rw [← realExp_add]
  refine realExp_mono ?_
  have hsq : 0 ≤ α * (|x| - (β + 1) / (2 * α)) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  have hsqx : |x| ^ 2 = x ^ 2 := sq_abs x
  have halg : -α * x ^ 2 + β * |x| - (M + -|x|) = -α * (|x| - (β + 1) / (2 * α)) ^ 2 := by
    dsimp only [M]; rw [← hsqx]; field_simp [hα.ne']; ring
  linarith

/-- Polynomial-times-exponential bound: `|x|^k ≤ k! * realExp |x|`. -/
lemma abs_pow_le_factorial_mul_realExp (x : ℝ) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * realExp |x| := by
  have hterm : |x| ^ k / (k.factorial : ℝ) ≤ realExp |x| := by
    rw [realExp]
    exact (summable_exp_term |x|).le_tsum k fun j _ =>
      div_nonneg (pow_nonneg (abs_nonneg x) j) (factorial_pos_real j).le
  have hf := factorial_pos_real k
  have := (div_le_iff₀ hf).mp hterm
  linarith

/-- Standard 1D Gaussian normalization constant `Z = ∫ exp (-x²/2) dx` (`= √(2π)`). -/
noncomputable def gaussZ : ℝ := lebInt1 (fun x => realExp (-x ^ 2 / 2))

lemma isLebInt1_stdGaussKernel : IsLebInt1 (fun x => realExp (-x ^ 2 / 2)) := by
  obtain ⟨C, hC, hdom⟩ := realExp_quad_dom (by norm_num : (0 : ℝ) < 1 / 2) 0
  refine isLebInt1_of_continuous_exp_dom ?_ hC.le one_pos fun x => ?_
  · exact realExp_continuous.comp (((continuous_id.pow 2).neg).div_const 2)
  · rw [abs_of_pos (realExp_pos _)]
    have h1 := hdom x
    have he1 : -(1 / 2 : ℝ) * x ^ 2 + 0 * |x| = -x ^ 2 / 2 := by ring
    have he2 : (-1 : ℝ) * |x| = -|x| := by ring
    rw [he1] at h1
    rwa [he2]

lemma gaussZ_pos : 0 < gaussZ := by
  have hlb : IsLebInt1 (fun x => realExp (-1 / 2) * box1 0 1 x) :=
    isLebInt1_smul _ (isLebInt1_box1 zero_le_one)
  have hle : lebInt1 (fun x => realExp (-1 / 2) * box1 0 1 x) ≤ gaussZ := by
    refine lebInt1_mono hlb isLebInt1_stdGaussKernel fun x => ?_
    simp only [box1]
    split_ifs with hx
    · rw [mul_one]
      refine realExp_mono ?_
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    · rw [mul_zero]; exact (realExp_pos _).le
  rw [lebInt1_smul _ (isLebInt1_box1 zero_le_one), lebInt1_box1 zero_le_one] at hle
  have hpos : 0 < realExp (-1 / 2) * (1 - 0) := by linarith [realExp_pos (-1 / 2)]
  linarith

/-- Exact 1D Gaussian probability density `N(μ, σ²)`. -/
noncomputable def gaussDens (μ σ y : ℝ) : ℝ :=
  (gaussZ * σ)⁻¹ * realExp (-(y - μ) ^ 2 / (2 * σ ^ 2))

lemma gaussDens_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 < gaussDens μ σ y := by
  unfold gaussDens
  exact mul_pos (inv_pos.mpr (mul_pos gaussZ_pos hσ)) (realExp_pos _)

lemma gaussDens_continuous (μ σ : ℝ) : Continuous (gaussDens μ σ) := by
  unfold gaussDens
  exact continuous_const.mul (realExp_continuous.comp
    ((((continuous_id.sub continuous_const).pow 2).neg).div_const (2 * σ ^ 2)))

lemma isLebInt1_gaussDens (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : IsLebInt1 (gaussDens μ σ) := by
  have h1 : IsLebInt1 (fun x => realExp (-((σ⁻¹ * x) ^ 2) / 2)) :=
    isLebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel
  have h2 := isLebInt1_translate μ h1
  have h3 := isLebInt1_smul (gaussZ * σ)⁻¹ h2
  refine isLebInt_congr h3 fun y => ?_
  dsimp only [gaussDens]
  have hexp : -(σ⁻¹ * (y 0 - μ)) ^ 2 / 2 = -(y 0 - μ) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
  rw [hexp]

/-- Exact normalization of 1D Gaussian density: `∫ N(μ, σ²)(y) dy = 1`. -/
lemma lebInt1_gaussDens (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : lebInt1 (gaussDens μ σ) = 1 := by
  have h1 : IsLebInt1 (fun x => realExp (-((σ⁻¹ * x) ^ 2) / 2)) :=
    isLebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel
  have h2 := isLebInt1_translate μ h1
  have heq : lebInt1 (gaussDens μ σ) =
      (gaussZ * σ)⁻¹ * lebInt1 (fun x => realExp (-((σ⁻¹ * (x - μ)) ^ 2) / 2)) := by
    rw [← lebInt1_smul (gaussZ * σ)⁻¹ h2]
    refine lebInt_congr fun y => ?_
    dsimp only [gaussDens]
    have hexp : -(y 0 - μ) ^ 2 / (2 * σ ^ 2) = -(σ⁻¹ * (y 0 - μ)) ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [hexp]
  rw [heq, lebInt1_translate μ h1, lebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel, inv_inv]
  change (gaussZ * σ)⁻¹ * (σ * gaussZ) = 1
  have hne : gaussZ * σ ≠ 0 := (mul_pos gaussZ_pos hσ).ne'
  rw [mul_comm σ gaussZ, inv_mul_cancel₀ hne]

lemma isLebInt1_exp_mul_gaussDens (t μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsLebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) := by
  have hsq : ∀ y : ℝ, realExp (t * y) * gaussDens μ σ y =
      realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y := by
    intro y
    unfold gaussDens
    rw [← mul_assoc, mul_comm (realExp (t * y)), mul_assoc, ← realExp_add,
      mul_left_comm, ← realExp_add]
    congr 2
    field_simp [hσ.ne']; ring
  exact isLebInt_congr (isLebInt1_smul _ (isLebInt1_gaussDens (μ + σ ^ 2 * t) hσ)) (fun y => (hsq (y 0)).symm)

/-- Exact 1D Gaussian MGF: `∫ exp(t y) N(μ, σ²)(y) dy = exp(μ t + σ² t² / 2)`. -/
lemma lebInt1_gauss_mgf (t μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) = realExp (μ * t + σ ^ 2 * t ^ 2 / 2) := by
  have hsq : ∀ y : ℝ, realExp (t * y) * gaussDens μ σ y =
      realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y := by
    intro y
    unfold gaussDens
    rw [← mul_assoc, mul_comm (realExp (t * y)), mul_assoc, ← realExp_add,
      mul_left_comm, ← realExp_add]
    congr 2
    field_simp [hσ.ne']; ring
  have heq : lebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) =
      lebInt1 (fun y => realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y) :=
    lebInt_congr fun y => hsq (y 0)
  rw [heq, lebInt1_smul _ (isLebInt1_gaussDens (μ + σ ^ 2 * t) hσ),
    lebInt1_gaussDens (μ + σ ^ 2 * t) hσ, mul_one]

lemma isLebInt1_pow_mul_gaussDens (k : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsLebInt1 (fun y => (y - μ) ^ k * gaussDens μ σ y) := by
  have h0 : IsLebInt1 (fun x => x ^ k * gaussDens 0 σ x) := by
    have hα : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨C, hC, hdom⟩ := realExp_quad_dom hα 1
    let C' : ℝ := (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * C
    have hC' : 0 ≤ C' := by dsimp only [C']; have := gaussZ_pos; positivity
    refine isLebInt1_of_continuous_exp_dom ?_ hC' one_pos fun x => ?_
    · exact (continuous_id.pow k).mul (gaussDens_continuous 0 σ)
    · rw [abs_mul, abs_pow, abs_of_pos (gaussDens_pos 0 hσ x)]
      unfold gaussDens
      have h1 := abs_pow_le_factorial_mul_realExp x k
      have h2 := hdom x
      have hexp : realExp |x| * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2)) =
          realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + 1 * |x|) := by
        rw [← realExp_add]; congr 1; ring
      have hzpos : 0 < (gaussZ * σ)⁻¹ := inv_pos.mpr (mul_pos gaussZ_pos hσ)
      calc |x| ^ k * ((gaussZ * σ)⁻¹ * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2)))
          ≤ ((k.factorial : ℝ) * realExp |x|) * ((gaussZ * σ)⁻¹ * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hzpos.le (realExp_pos _).le)
        _ = (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * (realExp |x| * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2))) := by ring
        _ = (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + 1 * |x|) := by rw [hexp]
        _ ≤ (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * (C * realExp (-|x|)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hzpos.le (factorial_pos_real k).le)
        _ = C' * realExp (-1 * |x|) := by dsimp only [C']; ring_nf
  refine isLebInt_congr (isLebInt1_translate μ h0) fun y => ?_
  unfold gaussDens; ring_nf

/-- Exact 1D Gaussian mean: `∫ (y - μ) N(μ, σ²)(y) dy = 0`. -/
lemma lebInt1_gauss_mean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => (y - μ) * gaussDens μ σ y) = 0 := by
  have h0 : IsLebInt1 (fun x => x * gaussDens 0 σ x) := by
    simpa using isLebInt1_pow_mul_gaussDens 1 0 hσ
  have htrans : lebInt1 (fun y => (y - μ) * gaussDens μ σ y) = lebInt1 (fun x => x * gaussDens 0 σ x) := by
    rw [← lebInt1_translate μ h0]
    refine lebInt_congr fun y => ?_
    unfold gaussDens; ring_nf
  rw [htrans]
  have hneg : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) = lebInt1 (fun x => x * gaussDens 0 σ x) :=
    lebInt1_neg h0
  have heven : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) = -lebInt1 (fun x => x * gaussDens 0 σ x) := by
    have h1 : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) =
        lebInt1 (fun x => (-1) * (x * gaussDens 0 σ x)) := by
      refine lebInt_congr fun y => ?_
      unfold gaussDens; ring_nf
    rw [h1, lebInt1_smul (-1) h0]; ring
  linarith

/-- Exact 1D Gaussian variance: `∫ (y - μ)² N(μ, σ²)(y) dy = σ²`. -/
lemma lebInt1_gauss_var (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => (y - μ) ^ 2 * gaussDens μ σ y) = σ ^ 2 := by
  -- First prove standard normal variance = 1 via realExp_cosh_sandwich + lebInt1_gauss_mgf!
  have hstd : lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) = 1 := by
    have hsq_int : IsLebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) := by
      simpa using isLebInt1_pow_mul_gaussDens 2 0 one_pos
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
        |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| ≤
          t ^ 2 * (1 + 2 * realExp (1 / 2)) := by
      intro t ht0 ht1
      have hmid_int : IsLebInt1 (fun x => ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) := by
        have h1 := isLebInt1_exp_mul_gaussDens t 0 one_pos
        have h2 : IsLebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-t) 0 one_pos using 1; ext y; congr 1; ring
        have h3 := isLebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos)
        have h4 := isLebInt1_smul (t ^ 2)⁻¹ (isLebInt1_add (isLebInt1_add h1 h2) h3)
        refine isLebInt_congr h4 fun y => ?_; ring
      have hmid_val : lebInt1 (fun x => ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) =
          2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 := by
        have h1 := isLebInt1_exp_mul_gaussDens t 0 one_pos
        have h2 : IsLebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-t) 0 one_pos using 1; ext y; congr 1; ring
        have h3 := isLebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos)
        have heq : lebInt1 (fun x => ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) =
            lebInt1 (fun x => (t ^ 2)⁻¹ * ((realExp (t * x) * gaussDens 0 1 x +
              realExp (-(t * x)) * gaussDens 0 1 x) + (-2) * gaussDens 0 1 x)) :=
          lebInt_congr fun y => by ring
        rw [heq, lebInt1_smul _ (isLebInt1_add (isLebInt1_add h1 h2) h3),
          lebInt1_add (isLebInt1_add h1 h2) h3, lebInt1_add h1 h2,
          lebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos),
          lebInt1_gaussDens 0 one_pos, lebInt1_gauss_mgf t 0 one_pos]
        have hm2 : lebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) = realExp (t ^ 2 / 2) := by
          have h := lebInt1_gauss_mgf (-t) 0 one_pos
          have heq2 : lebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp ((-t) * x) * gaussDens 0 1 x) :=
            lebInt_congr fun y => by dsimp only; rw [neg_mul]
          rw [heq2, h]; congr 1; ring
        rw [hm2]
        have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht0).ne'
        field_simp [ht2]; ring
      have hrhs_int : IsLebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) := by
        have h1 : IsLebInt1 (fun x => realExp x * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens 1 0 one_pos using 1; ext y; simp
        have h2 : IsLebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-1) 0 one_pos using 1; ext y; simp
        have h3 := isLebInt1_add hsq_int (isLebInt1_smul (t ^ 2) (isLebInt1_add h1 h2))
        refine isLebInt_congr h3 fun y => ?_; ring
      have hrhs_val : lebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) =
          lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) + t ^ 2 * (2 * realExp (1 / 2)) := by
        have h1 : IsLebInt1 (fun x => realExp x * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens 1 0 one_pos using 1; ext y; simp
        have h2 : IsLebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-1) 0 one_pos using 1; ext y; simp
        have heq : lebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) =
            lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x +
              t ^ 2 * (realExp x * gaussDens 0 1 x + realExp (-x) * gaussDens 0 1 x)) :=
          lebInt_congr fun y => by ring
        rw [heq, lebInt1_add hsq_int (isLebInt1_smul (t ^ 2) (isLebInt1_add h1 h2)),
          lebInt1_smul (t ^ 2) (isLebInt1_add h1 h2), lebInt1_add h1 h2]
        have hm1 : lebInt1 (fun x => realExp x * gaussDens 0 1 x) = realExp (1 / 2) := by
          have h := lebInt1_gauss_mgf 1 0 one_pos
          have heq1 : lebInt1 (fun x => realExp x * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp (1 * x) * gaussDens 0 1 x) := lebInt_congr fun y => by simp
          rw [heq1, h]; congr 1; ring
        have hm2 : lebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) = realExp (1 / 2) := by
          have h := lebInt1_gauss_mgf (-1) 0 one_pos
          have heq2 : lebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp ((-1) * x) * gaussDens 0 1 x) := lebInt_congr fun y => by simp
          rw [heq2, h]; congr 1; ring
        rw [hm1, hm2]; ring
      have hle1 : lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) ≤ 2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 := by
        rw [← hmid_val]
        exact lebInt1_mono hsq_int hmid_int fun x =>
          mul_le_mul_of_nonneg_right (realExp_cosh_sandwich x ht0 ht1).1 (gaussDens_pos 0 one_pos x).le
      have hle2 : 2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 ≤
          lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) + t ^ 2 * (2 * realExp (1 / 2)) := by
        rw [← hmid_val, ← hrhs_val]
        exact lebInt1_mono hmid_int hrhs_int fun x =>
          mul_le_mul_of_nonneg_right (realExp_cosh_sandwich x ht0 ht1).2 (gaussDens_pos 0 one_pos x).le
      -- Bound |2 * (realExp (t^2 / 2) - 1) / t^2 - 1| ≤ t^2 via realExp_taylor1_bound
      have ht_small : |t ^ 2 / 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      have htaylor := realExp_taylor1_bound ht_small
      rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)] at htaylor
      have hmid_err : |2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 - 1| ≤ t ^ 2 := by
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
        have heq_err : 2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 - 1 =
            2 * (realExp (t ^ 2 / 2) - (1 + t ^ 2 / 2)) / t ^ 2 := by
          field_simp [ht2_pos.ne']; ring
        rw [heq_err, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht2_pos,
          div_le_iff₀ ht2_pos]
        have hcalc : 2 * (2 * (t ^ 2 / 2) ^ 2) = t ^ 2 * t ^ 2 := by ring
        linarith
      rw [abs_le] at hmid_err ⊢
      constructor <;> linarith
    -- Send t → 0+ to conclude |lebInt1 (x^2 * gaussDens 0 1) - 1| = 0
    by_contra hne
    have hpos : 0 < |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C : ℝ := 1 + 2 * realExp (1 / 2)
    have hC : 0 < C := by dsimp only [C]; linarith [realExp_pos (1 / 2)]
    let t : ℝ := min 1 (Real.sqrt (|lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C)))
    have ht0 : 0 < t := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hpos (by linarith)))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_le : t ≤ Real.sqrt (|lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C)) :=
      min_le_right _ _
    have ht2_le : t ^ 2 ≤ |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C) := by
      have hsq := mul_le_mul ht_le ht_le ht0.le (Real.sqrt_nonneg _)
      rw [← sq, Real.mul_self_sqrt (by positivity)] at hsq
      exact hsq
    have hmul : t ^ 2 * C ≤ |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / 2 := by
      have := mul_le_mul_of_nonneg_right ht2_le hC.le
      have hcancel : |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C) * C =
          |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / 2 := by field_simp [hC.ne']
      linarith
    have hb := hbound t ht0 ht1
    linarith
  -- Reduce general (μ, σ) to (0, 1) via translation + dilation!
  have h0_int : IsLebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) := by
    simpa using isLebInt1_pow_mul_gaussDens 2 0 one_pos
  have hdil_int := isLebInt1_dilate (inv_pos.mpr hσ) h0_int
  have htr_int := isLebInt1_translate μ hdil_int
  have heq : lebInt1 (fun y => (y - μ) ^ 2 * gaussDens μ σ y) =
      σ * lebInt1 (fun y => (σ⁻¹ * (y - μ)) ^ 2 * gaussDens 0 1 (σ⁻¹ * (y - μ))) := by
    rw [← lebInt1_smul σ htr_int]
    refine lebInt_congr fun y => ?_
    dsimp only [gaussDens]
    have hZne : gaussZ ≠ 0 := gaussZ_pos.ne'
    have he1 : -(y 0 - μ) ^ 2 / (2 * σ ^ 2) = -(σ⁻¹ * (y 0 - μ) - 0) ^ 2 / (2 * 1 ^ 2) := by
      field_simp [hσ.ne']; ring
    rw [he1]
    field_simp [hσ.ne', hZne]
  rw [heq, lebInt1_translate μ hdil_int, lebInt1_dilate (inv_pos.mpr hσ) h0_int, inv_inv, hstd]
  ring

end DaniellLebesgue

/-! ## Section 3B: Gaussian Tensor Completion Model, Exact `L²` Space, Likelihood-Ratio Gram Kernel, and CRLBs -/

section ObservationModel

/-- A sample of `n` i.i.d. uniformly-observed noisy tensor entries `(ω_t, Y_t)`. -/
abbrev Sample {m : ℕ} (d : Fin m → ℕ) (n : ℕ) := Fin n → (TensorIdx d × ℝ)

/-- Joint Gaussian density of `Y = (Y_1, ..., Y_n)` given sampling locations `ω` under tensor `T`. -/
noncomputable def obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) : ℝ :=
  ∏ t : Fin n, gaussDens (T (ω t)) σ (y t)

lemma obsDens_pos {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) :
    0 < obsDens T σ ω y :=
  Finset.prod_pos fun t _ => gaussDens_pos (T (ω t)) hσ (y t)

lemma isLebInt_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) :
    IsLebInt (obsDens T σ ω) :=
  isLebInt_prod (fun t => gaussDens (T (ω t)) σ) (fun t => isLebInt1_gaussDens (T (ω t)) hσ)

lemma lebInt_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) :
    lebInt (obsDens T σ ω) = 1 := by
  change lebInt (fun y : Fin n → ℝ => ∏ t : Fin n, gaussDens (T (ω t)) σ (y t)) = 1
  rw [lebInt_prod (fun t => gaussDens (T (ω t)) σ) (fun t => isLebInt1_gaussDens (T (ω t)) hσ)]
  exact Finset.prod_eq_one fun t _ => lebInt1_gaussDens (T (ω t)) hσ

/-- Exact expectation under uniform sampling of `n` entries with i.i.d. `N(0, σ²)` noise. -/
noncomputable def expect {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : ℝ :=
  ((dStar d : ℝ) ^ n)⁻¹ * ∑ ω : Fin n → TensorIdx d,
    lebInt (fun y : Fin n → ℝ => g (fun t => (ω t, y t)) * obsDens T σ ω y)

/-- Exact `L²(P_{T₀})` membership: for every index pattern `ω`, `g(ω, ·)` is approximable
in `L²(obsDens T₀ σ ω)` by finite step functions. -/
def IsL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ (ω : Fin n → TensorIdx d), ∀ ε > 0, ∃ L : List (ℝ × Box n),
    upperInt (fun y : Fin n → ℝ =>
      ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) <
    ENNReal.ofReal ε

/-- Exact variance of a scalar estimator `g` under `P_{T₀}`. -/
noncomputable def var {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : ℝ :=
  expect T₀ σ (fun z => (g z - expect T₀ σ g) ^ 2)

/-- Exact covariance of two scalar estimators `f, h` under `P_{T₀}`. -/
noncomputable def cov {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (f h : Sample d n → ℝ) : ℝ :=
  expect T₀ σ (fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h))

/-- Intersection of two half-open `n`-dimensional boxes. -/
def interBox {n : ℕ} (B₁ B₂ : Box n) : Box n :=
  ⟨fun t => max (B₁.lo t) (B₂.lo t),
   fun t => max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t)),
   fun _t => le_max_left _ _⟩

lemma boxInd_interBox {n : ℕ} (B₁ B₂ : Box n) (y : Fin n → ℝ) :
    boxInd (interBox B₁ B₂) y = boxInd B₁ y * boxInd B₂ y := by
  simp only [boxInd, interBox, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [box1]
  by_cases h1 : B₁.lo t ≤ y t ∧ y t < B₁.hi t
  · by_cases h2 : B₂.lo t ≤ y t ∧ y t < B₂.hi t
    · have hm : max (B₁.lo t) (B₂.lo t) ≤ y t ∧ y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t)) :=
        ⟨max_le h1.1 h2.1, lt_max_of_lt_right (lt_min h1.2 h2.2)⟩
      rw [if_pos hm, if_pos h1, if_pos h2, mul_one]
    · have hnot : ¬(max (B₁.lo t) (B₂.lo t) ≤ y t ∧
          y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t))) := by
        rintro ⟨ha, hb⟩
        have hy2 : B₂.lo t ≤ y t := le_trans (le_max_right _ _) ha
        have hlt_min : y t < min (B₁.hi t) (B₂.hi t) := by
          rcases lt_max_iff.mp hb with hbad | hok
          · linarith
          · exact hok
        exact h2 ⟨hy2, lt_of_lt_of_le hlt_min (min_le_right _ _)⟩
      rw [if_neg hnot, if_pos h1, if_neg h2, mul_zero]
  · have hnot : ¬(max (B₁.lo t) (B₂.lo t) ≤ y t ∧
        y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t))) := by
      rintro ⟨ha, hb⟩
      have hy1 : B₁.lo t ≤ y t := le_trans (le_max_left _ _) ha
      have hlt_min : y t < min (B₁.hi t) (B₂.hi t) := by
        rcases lt_max_iff.mp hb with hbad | hok
        · linarith
        · exact hok
      exact h1 ⟨hy1, lt_of_lt_of_le hlt_min (min_le_left _ _)⟩
    rw [if_neg hnot, if_neg h1, zero_mul]

/-- Pointwise product of two step-function representations. -/
def mulStep {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) : List (ℝ × Box n) :=
  L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1, interBox p.2 q.2)

lemma evalStep_mulStep {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (mulStep L₁ L₂) y = evalStep L₁ y * evalStep L₂ y := by
  have hone : ∀ p : ℝ × Box n,
      evalStep (L₂.map fun q => (p.1 * q.1, interBox p.2 q.2)) y =
        (p.1 * boxInd p.2 y) * evalStep L₂ y := by
    intro p
    induction L₂ with
    | nil => simp [evalStep]
    | cons q L₂ ih =>
        simp only [evalStep, List.map_cons, List.sum_cons, boxInd_interBox] at ih ⊢
        rw [ih]; ring
  induction L₁ with
  | nil => simp [mulStep, evalStep]
  | cons p L₁ ih =>
      simp only [mulStep, List.flatMap_cons] at ih ⊢
      rw [evalStep_append, hone p, ih]
      simp only [evalStep, List.map_cons, List.sum_cons]
      ring

lemma isLebInt_boxInd_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (_hσ : 0 < σ) (ω : Fin n → TensorIdx d) (B : Box n) :
    IsLebInt (fun y : Fin n → ℝ => boxInd B y * obsDens T₀ σ ω y) := by
  have hprod : IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, (gaussDens (T₀ (ω t)) σ (y t) * box1 (B.lo t) (B.hi t) (y t))) :=
    isLebInt_prod (fun t x => gaussDens (T₀ (ω t)) σ x * box1 (B.lo t) (B.hi t) x)
      fun t => isLebInt1_continuous_mul_box1 (gaussDens_continuous (T₀ (ω t)) σ) (B.le t)
  refine isLebInt_congr hprod fun y => ?_
  dsimp only [boxInd, obsDens]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => mul_comm _ _

lemma isLebInt_evalStep_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (L : List (ℝ × Box n)) :
    IsLebInt (fun y : Fin n → ℝ => evalStep L y * obsDens T₀ σ ω y) := by
  induction L with
  | nil =>
      refine isLebInt_congr isLebInt_zero fun y => by simp [evalStep]
  | cons p L ih =>
      have h1 := isLebInt_smul p.1 (isLebInt_boxInd_mul_obsDens T₀ hσ ω p.2)
      refine isLebInt_congr (isLebInt_add h1 ih) fun y => ?_
      simp only [evalStep, List.map_cons, List.sum_cons]; ring

lemma isL2_upperInt_sq_lt_top {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g)
    (ω : Fin n → TensorIdx d) :
    upperInt (fun y : Fin n → ℝ => ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) < ⊤ := by
  obtain ⟨L, hL⟩ := hg ω 1 one_pos
  have hstep_sq : IsLebInt (fun y : Fin n → ℝ => (evalStep L y) ^ 2 * obsDens T₀ σ ω y) := by
    refine isLebInt_congr (isLebInt_evalStep_mul_obsDens T₀ hσ ω (mulStep L L)) fun y => ?_
    rw [evalStep_mulStep, sq]
  have hstep_lt : upperInt (fun y : Fin n → ℝ => ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y)) < ⊤ := by
    have h := isLebInt_upperInt_lt_top hstep_sq
    refine lt_of_le_of_lt (upperInt_mono fun y => ENNReal.ofReal_le_ofReal ?_) h
    exact le_abs_self _
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y) := by
    intro y
    have hw : 0 < obsDens T₀ σ ω y := obsDens_pos T₀ hσ ω y
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (g (fun t => (ω t, y t))) ^ 2 ≤ 2 * (g (fun t => (ω t, y t)) - evalStep L y) ^ 2 + 2 * (evalStep L y) ^ 2 := by
      nlinarith [sq_nonneg (g (fun t => (ω t, y t)) - 2 * evalStep L y)]
    nlinarith
  have hle : upperInt (fun y => ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) +
      ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
    refine le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _) ?_)
    exact add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)
  refine lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_trans hL ENNReal.ofReal_lt_top)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstep_lt

/-- Fundamental theorem: the product of any two `L²(P_{T₀})` estimators is integrable against `obsDens T₀`. -/
lemma isL2_isLebInt_mul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) (ω : Fin n → TensorIdx d) :
    IsLebInt (fun y : Fin n → ℝ => f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y) := by
  have hf_lt := isL2_upperInt_sq_lt_top hσ hf ω
  have hh_lt := isL2_upperInt_sq_lt_top hσ hh ω
  set Mf := (upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y))).toReal
  set Mh := (upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y))).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMh_nn : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf = upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMh_eq : ENNReal.ofReal Mh = upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) :=
    ENNReal.ofReal_toReal hh_lt.ne
  refine isLebInt_of_approx_isLebInt fun ε hε => ?_
  let η : ℝ := ε / (6 * (Mf + Mh + 2))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  let δ : ℝ := min 1 (min (ε / 6) (ε * η / 6))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min (by linarith) (div_pos (mul_pos hε hη_pos) (by norm_num)))
  obtain ⟨Lf, hLf⟩ := hf ω δ hδ_pos
  obtain ⟨Lh, hLh⟩ := hh ω δ hδ_pos
  refine ⟨fun y => evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y,
    isLebInt_evalStep_mul_obsDens T₀ hσ ω (mulStep Lf Lh), ?_⟩
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y -
        evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y| ≤
      ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) * ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) +
      (ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) * ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
      (ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
       ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))) := by
    intro y
    have hw : 0 < obsDens T₀ σ ω y := obsDens_pos T₀ hσ ω y
    rw [evalStep_mulStep, ← sub_mul, abs_mul, abs_of_pos hw]
    set a := f (fun t => (ω t, y t)) - evalStep Lf y
    set b := h (fun t => (ω t, y t)) - evalStep Lh y
    set sf := evalStep Lf y
    set sh := evalStep Lh y
    have hsplit : f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) - sf * sh =
        a * b + a * sh + sf * b := by dsimp only [a, b, sf, sh]; ring
    have ham1 : |a * b| ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have ham2 : |a * sh| ≤ (2 * η)⁻¹ * a ^ 2 + (η / 2) * sh ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|a| / Real.sqrt η - |sh| * Real.sqrt η) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hrt2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη_pos.le
      have hexp : (|a| / Real.sqrt η - |sh| * Real.sqrt η) ^ 2 =
          a ^ 2 / η - 2 * |a| * |sh| + η * sh ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, hrt2, sq_abs, sq_abs]
        field_simp [hrt]
      have h2η : (2 * η)⁻¹ * a ^ 2 = a ^ 2 / η / 2 := by field_simp [hη_pos.ne']
      linarith
    have ham3 : |sf * b| ≤ (2 * η)⁻¹ * b ^ 2 + (η / 2) * sf ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|b| / Real.sqrt η - |sf| * Real.sqrt η) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hrt2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη_pos.le
      have hexp : (|b| / Real.sqrt η - |sf| * Real.sqrt η) ^ 2 =
          b ^ 2 / η - 2 * |b| * |sf| + η * sf ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, hrt2, sq_abs, sq_abs]
        field_simp [hrt]
      have h2η : (2 * η)⁻¹ * b ^ 2 = b ^ 2 / η / 2 := by field_simp [hη_pos.ne']
      linarith
    have hcomb : |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) - sf * sh| ≤
        (1 / 2 + (2 * η)⁻¹) * a ^ 2 + (1 / 2 + (2 * η)⁻¹) * b ^ 2 +
        (η / 2) * sh ^ 2 + (η / 2) * sf ^ 2 := by
      rw [hsplit]
      have htri1 := abs_add_le (a * b + a * sh) (sf * b)
      have htri2 := abs_add_le (a * b) (a * sh)
      linarith
    have hc1 : 0 ≤ 1 / 2 + (2 * η)⁻¹ := by positivity
    have hc2 : 0 ≤ η / 2 := by positivity
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hsf_ub : upperInt (fun y => ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal (2 * Mf + 2 * δ) := by
    have ht : ∀ y, ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) := by
      intro y
      have hw := obsDens_pos T₀ hσ ω y
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (evalStep Lf y) ^ 2 ≤ 2 * (f (fun t => (ω t, y t))) ^ 2 + 2 * (f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 := by
        nlinarith [sq_nonneg (evalStep Lf y - 2 * f (fun t => (ω t, y t)))]
      nlinarith
    calc upperInt (fun y => ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
        ≤ ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) +
          ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) :=
          le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Mf + ENNReal.ofReal 2 * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul_right hMf_eq.ge _) (mul_le_mul_right hLf.le _)
      _ = ENNReal.ofReal (2 * Mf + 2 * δ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsh_ub : upperInt (fun y => ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal (2 * Mh + 2 * δ) := by
    have ht : ∀ y, ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) := by
      intro y
      have hw := obsDens_pos T₀ hσ ω y
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (evalStep Lh y) ^ 2 ≤ 2 * (h (fun t => (ω t, y t))) ^ 2 + 2 * (h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 := by
        nlinarith [sq_nonneg (evalStep Lh y - 2 * h (fun t => (ω t, y t)))]
      nlinarith
    calc upperInt (fun y => ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
        ≤ ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) +
          ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) :=
          le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Mh + ENNReal.ofReal 2 * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul_right hMh_eq.ge _) (mul_le_mul_right hLh.le _)
      _ = ENNReal.ofReal (2 * Mh + 2 * δ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hc1 : 0 ≤ 1 / 2 + (2 * η)⁻¹ := by positivity
  have hc2 : 0 ≤ η / 2 := by positivity
  have hle_sum : upperInt (fun y => ENNReal.ofReal |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y -
        evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y|) ≤
      ENNReal.ofReal ((1 / 2 + (2 * η)⁻¹) * δ + (1 / 2 + (2 * η)⁻¹) * δ +
        (η / 2) * (2 * Mh + 2 * δ) + (η / 2) * (2 * Mf + 2 * δ)) := by
    have h1 := le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    have h2 := upperInt_add_le
      (fun y => ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) * ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
                ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
    have h3 := upperInt_add_le
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
    have ha := le_trans (upperInt_smul_le hc1 _) (mul_le_mul_right hLf.le _)
    have hb := le_trans (upperInt_smul_le hc1 _) (mul_le_mul_right hLh.le _)
    have hc := le_trans (upperInt_smul_le hc2 _) (mul_le_mul_right hsh_ub _)
    have hd := le_trans (upperInt_smul_le hc2 _) (mul_le_mul_right hsf_ub _)
    have hcomb := le_trans h1 (add_le_add ha (le_trans h2 (add_le_add hb (le_trans h3 (add_le_add hc hd)))))
    refine le_trans hcomb ?_
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl
  refine lt_of_le_of_lt hle_sum ((ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ ε * η / 6 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hinv_δ : (2 * η)⁻¹ * δ ≤ ε / 12 := by
    have hmul := mul_le_mul_of_nonneg_left hδ3 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * η))
    have hcancel : (2 * η)⁻¹ * (ε * η / 6) = ε / 12 := by field_simp [hη_pos.ne']; norm_num
    linarith
  have hη_bound : η * (Mf + Mh + 2) = ε / 6 := by
    dsimp only [η]; field_simp [(by linarith : Mf + Mh + 2 ≠ 0)]
  nlinarith only [hε, hη_pos, hδ_pos, hδ1, hδ2, hinv_δ, hη_bound, hMf_nn, hMh_nn]

/-- 1D weighted `L²` approximation helper for continuous functions with linear-exponential growth. -/
lemma isL2_1d_continuous_exp_growth {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (ψ : ℝ → ℝ)
    (hψ_cont : Continuous ψ)
    (hψ_grow : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |ψ x| ≤ C * realExp (A * |x|)) :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ (y 0)) ^ 2 * gaussDens μ σ (y 0))) < ⊤ ∧
    ∀ δ > 0, ∃ L : List (ℝ × Box 1),
      upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0))) <
        ENNReal.ofReal δ := by
  obtain ⟨C, A, hC, hA, hψ_dom⟩ := hψ_grow
  have hdom_sq : ∃ K > 0, ∀ x : ℝ, (ψ x) ^ 2 * gaussDens μ σ x ≤ K * realExp (-|x|) := by
    have hα : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    let β : ℝ := 2 * A + |μ| / σ ^ 2
    obtain ⟨D, hD, hquad⟩ := realExp_quad_dom hα β
    let K : ℝ := (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) * D
    have hK_pos : 0 < K := by
      dsimp only [K]; have := gaussZ_pos; have := realExp_pos (-(μ ^ 2) / (2 * σ ^ 2)); positivity
    refine ⟨K, hK_pos, fun x => ?_⟩
    have hψ2 : (ψ x) ^ 2 ≤ (C ^ 2 + 1) * realExp (2 * A * |x|) := by
      have h1 := hψ_dom x
      have hsq : (ψ x) ^ 2 ≤ (C * realExp (A * |x|)) ^ 2 := by
        rw [← sq_abs (ψ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hexp2 : (realExp (A * |x|)) ^ 2 = realExp (2 * A * |x|) := by
        rw [sq, ← realExp_add]; congr 1; ring
      rw [mul_pow, hexp2] at hsq
      nlinarith [realExp_pos (2 * A * |x|)]
    have hgd : gaussDens μ σ x ≤ (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
        realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|) := by
      unfold gaussDens
      rw [mul_assoc, ← realExp_add]
      refine mul_le_mul_of_nonneg_left (realExp_mono ?_) (inv_nonneg.mpr (mul_pos gaussZ_pos hσ).le)
      have hxm : x * μ ≤ |x| * |μ| := by
        have := le_abs_self (x * μ); rwa [abs_mul] at this
      have halg : -(x - μ) ^ 2 / (2 * σ ^ 2) = -(μ ^ 2) / (2 * σ ^ 2) + (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (x * μ) / σ ^ 2) := by
        field_simp [hσ.ne']; ring
      rw [halg]
      have hdiv : x * μ / σ ^ 2 ≤ |μ| / σ ^ 2 * |x| := by
        rw [show |μ| / σ ^ 2 * |x| = |x| * |μ| / σ ^ 2 by ring]
        exact div_le_div_of_nonneg_right hxm (sq_nonneg σ)
      linarith
    have hmul_le := mul_le_mul hψ2 hgd (gaussDens_pos μ hσ x).le (mul_nonneg (by positivity) (realExp_pos _).le)
    have hcomb : realExp (2 * A * |x|) * realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|) =
        realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + β * |x|) := by
      rw [← realExp_add]; congr 1; dsimp only [β]; ring
    calc (ψ x) ^ 2 * gaussDens μ σ x
        ≤ ((C ^ 2 + 1) * realExp (2 * A * |x|)) *
            ((gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
             realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|)) := hmul_le
      _ = (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
            realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + β * |x|) := by rw [← hcomb]; ring
      _ ≤ (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) * (D * realExp (-|x|)) :=
          mul_le_mul_of_nonneg_left (hquad x) (by have := gaussZ_pos; have := realExp_pos (-(μ ^ 2) / (2 * σ ^ 2)); positivity)
      _ = K * realExp (-|x|) := by dsimp only [K]; ring
  obtain ⟨K, hK_pos, hK_dom⟩ := hdom_sq
  have hψsq_int : IsLebInt1 (fun x => (ψ x) ^ 2 * gaussDens μ σ x) := by
    refine isLebInt1_of_continuous_exp_dom ((hψ_cont.pow 2).mul (gaussDens_continuous μ σ)) hK_pos.le one_pos fun x => ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussDens_pos μ hσ x).le), neg_one_mul]
    exact hK_dom x
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (upperInt_mono fun y => ENNReal.ofReal_le_ofReal (le_abs_self _))
      (isLebInt_upperInt_lt_top hψsq_int)
  · intro δ hδ
    have hr_pos : 0 < realExp (-1) := realExp_pos (-1)
    have hr_lt1 : realExp (-1) < 1 := by
      have hgt1 : 1 < realExp 1 := by linarith [realExp_ge_one_add_of_nonneg zero_le_one]
      rw [realExp_neg]; exact inv_lt_one_of_one_lt₀ hgt1
    have h1mr : 0 < 1 - realExp (-1) := by linarith
    have hlim : Tendsto (fun R : ℕ => K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1)))) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
      simpa using ((h0.const_mul 2).div_const (1 - realExp (-1))).const_mul K
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨R0, hR0⟩ := hlim (δ / 2) (half_pos hδ)
    let R : ℕ := R0 + 1
    have hR_tail : K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1))) < δ / 2 := by
      have h := hR0 R (Nat.le_succ R0)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hgd_lt := isLebInt_upperInt_lt_top (isLebInt1_gaussDens μ hσ)
    set Mg := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|)).toReal
    have hMg_eq : ENNReal.ofReal Mg = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|) :=
      ENNReal.ofReal_toReal hgd_lt.ne
    have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
    let tol : ℝ := Real.sqrt (δ / (2 * (Mg + 1)))
    have htol_pos : 0 < tol := Real.sqrt_pos.mpr (div_pos hδ (by linarith))
    have htol_sq : tol ^ 2 = δ / (2 * (Mg + 1)) := Real.sq_sqrt (by positivity)
    have huc : UniformContinuousOn ψ (Set.Icc (-(R : ℝ)) (R : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hball⟩ := huc tol htol_pos
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * (R : ℝ)) / η)
    let M : ℕ := N0 + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let step : ℝ := (2 * (R : ℝ)) / (M : ℝ)
    have hstep_pos : 0 < step := div_pos (by linarith) hM_pos
    have hstep_lt : step < η := by
      have hM_gt : 2 * (R : ℝ) / η < (M : ℝ) := by
        have : (N0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
        linarith
      have := (div_lt_iff₀ hη).mp hM_gt
      exact (div_lt_iff₀ hM_pos).mpr (by linarith)
    let L : List (ℝ × Box 1) := (List.range M).map fun (k : ℕ) =>
      (ψ (-(R : ℝ) + (k : ℝ) * step),
        ⟨fun _ => -(R : ℝ) + (k : ℝ) * step,
         fun _ => -(R : ℝ) + ((k : ℝ) + 1) * step, fun _ => by linarith⟩)
    have hL_eval : ∀ x : ℝ, evalStep L (fun _ => x) =
        ∑ k ∈ Finset.range M, ψ (-(R : ℝ) + (k : ℝ) * step) *
          box1 (-(R : ℝ) + (k : ℝ) * step) (-(R : ℝ) + ((k : ℝ) + 1) * step) x := by
      intro x; simp only [L, evalStep, List.map_map, boxInd, Fin.prod_univ_one]; rfl
    refine ⟨L, ?_⟩
    have hpt : ∀ y : Fin 1 → ℝ,
        ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0)) ≤
        ENNReal.ofReal (tol ^ 2) * ENNReal.ofReal |gaussDens μ σ (y 0)| +
        ENNReal.ofReal K * (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-1 * |y 0|)) else 0) := by
      intro y
      have hy_eq : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      have hgy_pos := gaussDens_pos μ hσ (y 0)
      by_cases hy : -(R : ℝ) ≤ y 0 ∧ y 0 < (R : ℝ)
      · have hdiv_nn : 0 ≤ (y 0 - (-(R : ℝ))) / step := div_nonneg (by linarith) hstep_pos.le
        have hMstep : (M : ℝ) * step = 2 * (R : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
        have hdiv_lt : (y 0 - (-(R : ℝ))) / step < (M : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]; linarith
        let k₀ : ℕ := Nat.floor ((y 0 - (-(R : ℝ))) / step)
        have hk₀_lt : k₀ < M := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
        have hk₀_le : (k₀ : ℝ) ≤ (y 0 - (-(R : ℝ))) / step := Nat.floor_le hdiv_nn
        have hk₀_gt : (y 0 - (-(R : ℝ))) / step < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hx_in : -(R : ℝ) + (k₀ : ℝ) * step ≤ y 0 ∧ y 0 < -(R : ℝ) + ((k₀ : ℝ) + 1) * step := by
          have h1 := (le_div_iff₀ hstep_pos).mp hk₀_le
          have h2 := (div_lt_iff₀ hstep_pos).mp hk₀_gt
          exact ⟨by linarith, by linarith⟩
        have heval_k0 : evalStep L y = ψ (-(R : ℝ) + (k₀ : ℝ) * step) := by
          rw [hy_eq, hL_eval (y 0), Finset.sum_eq_single k₀]
          · simp only [box1, if_pos hx_in, mul_one]
          · intro k _ hkne
            simp only [box1]; rw [if_neg, mul_zero]
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hlt' : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
              nlinarith only [hlt', hstep_pos, h1, h2, hx_in.1, hx_in.2]
            · have hgt' : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
              nlinarith only [hgt', hstep_pos, h1, h2, hx_in.1, hx_in.2]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
        have hk₀_Icc : -(R : ℝ) + (k₀ : ℝ) * step ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
          have hknn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
          have hkle : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_lt.le
          have hlo : 0 ≤ (k₀ : ℝ) * step := mul_nonneg hknn hstep_pos.le
          have hhi : (k₀ : ℝ) * step ≤ (M : ℝ) * step := mul_le_mul_of_nonneg_right hkle hstep_pos.le
          exact ⟨by linarith only [hlo], by linarith only [hhi, hMstep]⟩
        have hdist : dist (y 0) (-(R : ℝ) + (k₀ : ℝ) * step) < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith only [hx_in.1])]; linarith only [hx_in.2, hstep_lt]
        have hdiff := hball (y 0) ⟨hy.1, hy.2.le⟩ _ hk₀_Icc hdist
        rw [Real.dist_eq, ← heval_k0] at hdiff
        have hsq_le : (ψ (y 0) - evalStep L y) ^ 2 ≤ tol ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
        refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_mul (sq_nonneg tol), abs_of_pos hgy_pos]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq_le hgy_pos.le)
      · have hge : (R : ℝ) ≤ |y 0| := by
          by_contra hlt; push_neg at hlt
          exact hy ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
        have heval0 : evalStep L y = 0 := by
          rw [hy_eq, hL_eval (y 0)]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_lt : k < M := Finset.mem_range.mp hk
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
          have hMstep : (M : ℝ) * step = 2 * (R : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
          simp only [box1]; rw [if_neg, mul_zero]
          rintro ⟨h1, h2⟩
          have hlo : 0 ≤ (k : ℝ) * step := mul_nonneg hk_nn hstep_pos.le
          have hhi : ((k : ℝ) + 1) * step ≤ (M : ℝ) * step := mul_le_mul_of_nonneg_right hk1_le hstep_pos.le
          exact hy ⟨by linarith only [h1, hlo], by linarith only [h2, hhi, hMstep]⟩
        refine le_trans ?_ le_add_self
        rw [heval0, sub_zero, if_pos hge, ← ENNReal.ofReal_mul hK_pos.le, neg_one_mul]
        exact ENNReal.ofReal_le_ofReal (hK_dom (y 0))
    calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0)))
        ≤ ENNReal.ofReal (tol ^ 2) * upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|) +
          ENNReal.ofReal K * upperInt (fun y : Fin 1 → ℝ =>
            if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-1 * |y 0|)) else 0) :=
          le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (sq_nonneg tol) _) (upperInt_smul_le hK_pos.le _)))
      _ ≤ ENNReal.ofReal (tol ^ 2) * ENNReal.ofReal Mg +
          ENNReal.ofReal K * ENNReal.ofReal (2 * (realExp (-1)) ^ R / (1 - realExp (-1))) :=
          add_le_add (mul_le_mul_right hMg_eq.ge _) (mul_le_mul_right (upperInt1_exp_tail_le one_pos R) _)
      _ = ENNReal.ofReal (tol ^ 2 * Mg + K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1)))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg tol), ← ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal δ := by
          refine (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ?_
          have h1 : tol ^ 2 * Mg < δ / 2 := by
            rw [htol_sq]
            have hden : 0 < 2 * (Mg + 1) := by linarith
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith
          linarith

/-- Product-of-1D-continuous-exponential-growth criterion for `IsL2 T₀ σ`. -/
lemma isL2_of_prod_continuous_exp_growth {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    (φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ)
    (hcont : ∀ ω t, Continuous (φ ω t))
    (hgrow : ∀ ω t, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |φ ω t x| ≤ C * realExp (A * |x|)) :
    IsL2 T₀ σ (fun z => ∏ t : Fin n, φ (fun s => (z s).1) t (z t).2) := by
  intro ω
  have hprod_ind : ∀ (k : ℕ) (ψ : Fin k → ℝ → ℝ) (μ : Fin k → ℝ),
      (∀ t, Continuous (ψ t)) →
      (∀ t, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |ψ t x| ≤ C * realExp (A * |x|)) →
      ∀ ε > 0, ∃ L : List (ℝ × Box k),
        upperInt (fun y : Fin k → ℝ =>
          ENNReal.ofReal (((∏ t : Fin k, ψ t (y t)) - evalStep L y) ^ 2 * ∏ t : Fin k, gaussDens (μ t) σ (y t))) <
        ENNReal.ofReal ε := by
    intro k
    induction k with
    | zero =>
        intro ψ μ _ _ ε hε
        let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
        refine ⟨[(1, B0)], ?_⟩
        simp only [Finset.univ_eq_empty, Finset.prod_empty, evalStep, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, boxInd, mul_one, sub_self, sq, mul_zero,
          ENNReal.ofReal_zero, upperInt_zero]
        exact ENNReal.ofReal_pos.mpr hε
    | succ k ih =>
        intro ψ μ hψc hψg ε hε
        have h0_res := isL2_1d_continuous_exp_growth hσ (μ 0) (ψ 0) (hψc 0) (hψg 0)
        set M0 := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)))).toReal
        have hM0_nn : 0 ≤ M0 := ENNReal.toReal_nonneg
        have hM0_eq : ENNReal.ofReal M0 =
            upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0))) :=
          ENNReal.ofReal_toReal h0_res.1.ne
        have htail_lt : upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t))) < ⊤ := by
          have hfac_lt : ∀ t : Fin k, upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0))) ≠ ⊤ :=
            fun t => (isL2_1d_continuous_exp_growth hσ (μ t.succ) (ψ t.succ) (hψc t.succ) (hψg t.succ)).1.ne
          have hp := upperInt_prod_le
            (fun t : Fin k => fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0))) hfac_lt
          have hprod_ne : (∏ t : Fin k, upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0)))) ≠ ⊤ :=
            ENNReal.prod_ne_top fun t _ => hfac_lt t
          have hpt : ∀ y : Fin k → ℝ,
              ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)) =
              ∏ t : Fin k, ENNReal.ofReal ((ψ t.succ (y t)) ^ 2 * gaussDens (μ t.succ) σ (y t)) := by
            intro y
            rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ => mul_nonneg (sq_nonneg _) (gaussDens_pos _ hσ _).le)]
            congr 1; rw [Finset.prod_mul_distrib, Finset.prod_pow]
          simp_rw [hpt]
          exact lt_of_le_of_lt hp (lt_top_iff_ne_top.mpr hprod_ne)
        set M1 := (upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))).toReal
        have hM1_nn : 0 ≤ M1 := ENNReal.toReal_nonneg
        have hM1_eq : ENNReal.ofReal M1 = upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t))) :=
          ENNReal.ofReal_toReal htail_lt.ne
        let δ₀ : ℝ := min 1 (ε / (4 * (M1 + 1)))
        have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos hε (by linarith))
        obtain ⟨L₀, hL₀⟩ := h0_res.2 δ₀ hδ₀_pos
        -- Bound upperInt ((evalStep L₀)^2 * gaussDens (μ 0)) ≤ 2*M0 + 2*δ₀
        have hs0_ub : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) ≤
            ENNReal.ofReal (2 * M0 + 2 * δ₀) := by
          have ht : ∀ y : Fin 1 → ℝ,
              ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)) ≤
              ENNReal.ofReal 2 * ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)) +
              ENNReal.ofReal 2 * ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)) := by
            intro y
            have hg := gaussDens_pos (μ 0) hσ (y 0)
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : (evalStep L₀ y) ^ 2 ≤ 2 * (ψ 0 (y 0)) ^ 2 + 2 * (ψ 0 (y 0) - evalStep L₀ y) ^ 2 := by
              nlinarith [sq_nonneg (evalStep L₀ y - 2 * ψ 0 (y 0))]
            nlinarith
          calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
              ≤ ENNReal.ofReal 2 * upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0))) +
                ENNReal.ofReal 2 * upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) :=
                le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
                  (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
            _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal M0 + ENNReal.ofReal 2 * ENNReal.ofReal δ₀ :=
                add_le_add (mul_le_mul_right hM0_eq.ge _) (mul_le_mul_right hL₀.le _)
            _ = ENNReal.ofReal (2 * M0 + 2 * δ₀) := by
                rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
        let δ₁ : ℝ := ε / (4 * (2 * M0 + 2 * δ₀ + 1))
        have hδ₁_pos : 0 < δ₁ := div_pos hε (by linarith)
        obtain ⟨L₁, hL₁⟩ := ih (fun t => ψ t.succ) (fun t => μ t.succ)
          (fun t => hψc t.succ) (fun t => hψg t.succ) δ₁ hδ₁_pos
        refine ⟨consStep L₀ L₁, ?_⟩
        have hpt : ∀ y : Fin (k + 1) → ℝ,
            ENNReal.ofReal (((∏ t : Fin (k + 1), ψ t (y t)) - evalStep (consStep L₀ L₁) y) ^ 2 *
              ∏ t : Fin (k + 1), gaussDens (μ t) σ (y t)) ≤
            ENNReal.ofReal 2 * (ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)) *
              ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t.succ)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) +
            ENNReal.ofReal 2 * (ENNReal.ofReal ((evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)) *
              ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t.succ)) - evalStep L₁ (fun t => y t.succ)) ^ 2 *
                ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) := by
          intro y
          have hg0 := gaussDens_pos (μ 0) hσ (y 0)
          have hgt : 0 < ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ) :=
            Finset.prod_pos fun t _ => gaussDens_pos _ hσ _
          have ha_nn : 0 ≤ (ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) :=
            mul_nonneg (sq_nonneg _) hg0.le
          have hb_nn : 0 ≤ (evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) :=
            mul_nonneg (sq_nonneg _) hg0.le
          have hterm1_nn : 0 ≤ 2 * ((ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) *
              ((∏ t : Fin k, ψ t.succ (y t.succ)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) :=
            mul_nonneg (by norm_num) (mul_nonneg ha_nn (mul_nonneg (sq_nonneg _) hgt.le))
          have hterm2_nn : 0 ≤ 2 * ((evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) *
              ((∏ t : Fin k, ψ t.succ (y t.succ) - evalStep L₁ (fun t => y t.succ)) ^ 2 *
                ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) :=
            mul_nonneg (by norm_num) (mul_nonneg hb_nn (mul_nonneg (sq_nonneg _) hgt.le))
          rw [← ENNReal.ofReal_mul ha_nn, ← ENNReal.ofReal_mul hb_nn,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add hterm1_nn hterm2_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Fin.prod_univ_succ (fun t => ψ t (y t)), Fin.prod_univ_succ (fun t => gaussDens (μ t) σ (y t)),
            evalStep_consStep]
          set a := ψ 0 (y 0)
          set s0 := evalStep L₀ (fun _ => y 0)
          set b := ∏ t : Fin k, ψ t.succ (y t.succ)
          set s1 := evalStep L₁ (fun t => y t.succ)
          have hsq : (a * b - s0 * s1) ^ 2 ≤ 2 * ((a - s0) * b) ^ 2 + 2 * (s0 * (b - s1)) ^ 2 := by
            have hEq : a * b - s0 * s1 = (a - s0) * b + s0 * (b - s1) := by ring
            rw [hEq]
            nlinarith [sq_nonneg ((a - s0) * b - s0 * (b - s1))]
          have hmul := mul_le_mul_of_nonneg_right hsq (mul_pos hg0 hgt).le
          linarith [show 2 * ((a - s0) * b) ^ 2 * (gaussDens (μ 0) σ (y 0) * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ)) =
              2 * ((a - s0) ^ 2 * gaussDens (μ 0) σ (y 0) * (b ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) by ring,
            show 2 * (s0 * (b - s1)) ^ 2 * (gaussDens (μ 0) σ (y 0) * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ)) =
              2 * (s0 ^ 2 * gaussDens (μ 0) σ (y 0) * ((b - s1) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) by ring]
        have hs0_lt : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) ≠ ⊤ :=
          (lt_of_le_of_lt hs0_ub ENNReal.ofReal_lt_top).ne
        have hcp1 := upperInt_cons_prod_le
          (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
          (fun y : Fin k → ℝ => ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))
          (lt_trans hL₀ ENNReal.ofReal_lt_top).ne htail_lt.ne
        have hcp2 := upperInt_cons_prod_le
          (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
          (fun y : Fin k → ℝ => ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t)) - evalStep L₁ y) ^ 2 *
            ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))
          hs0_lt (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
        calc upperInt (fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (((∏ t : Fin (k + 1), ψ t (y t)) - evalStep (consStep L₀ L₁) y) ^ 2 *
                ∏ t : Fin (k + 1), gaussDens (μ t) σ (y t)))
            ≤ ENNReal.ofReal 2 * (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) *
                upperInt (fun y : Fin k → ℝ => ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))) +
              ENNReal.ofReal 2 * (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) *
                upperInt (fun y : Fin k → ℝ => ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t)) - evalStep L₁ y) ^ 2 *
                  ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))) :=
              le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
                (add_le_add (le_trans (upperInt_smul_le (by norm_num) _) (mul_le_mul_right hcp1 _))
                  (le_trans (upperInt_smul_le (by norm_num) _) (mul_le_mul_right hcp2 _))))
          _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal δ₀ * ENNReal.ofReal M1) +
              ENNReal.ofReal 2 * (ENNReal.ofReal (2 * M0 + 2 * δ₀) * ENNReal.ofReal δ₁) :=
              add_le_add (mul_le_mul_right (mul_le_mul' hL₀.le hM1_eq.ge) _)
                (mul_le_mul_right (mul_le_mul' hs0_ub hL₁.le) _)
          _ = ENNReal.ofReal (2 * (δ₀ * M1) + 2 * ((2 * M0 + 2 * δ₀) * δ₁)) := by
              rw [← ENNReal.ofReal_mul hδ₀_pos.le, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * M0 + 2 * δ₀),
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ < ENNReal.ofReal ε := by
              refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
              have h1 : 2 * (δ₀ * M1) < ε / 2 := by
                have hδ0_le : δ₀ ≤ ε / (4 * (M1 + 1)) := min_le_right _ _
                have hden : 0 < 4 * (M1 + 1) := by linarith
                have hm := (le_div_iff₀ hden).mp hδ0_le
                nlinarith
              have h2 : 2 * ((2 * M0 + 2 * δ₀) * δ₁) < ε / 2 := by
                dsimp only [δ₁]
                have hden : 0 < 4 * (2 * M0 + 2 * δ₀ + 1) := by linarith
                have hcancel : 4 * (2 * M0 + 2 * δ₀ + 1) * (ε / (4 * (2 * M0 + 2 * δ₀ + 1))) = ε :=
                  mul_div_cancel₀ _ hden.ne'
                nlinarith
              linarith
  exact hprod_ind n (φ ω) (fun t => T₀ (ω t)) (hcont ω) (hgrow ω)

lemma isL2_const {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsL2 T₀ σ (fun _ : Sample d n => c) := by
  have h1 : IsL2 T₀ σ (fun _ : Sample d n => (1 : ℝ)) := by
    have h0 := isL2_of_prod_continuous_exp_growth (n := n) T₀ hσ (fun _ _ _ => (1 : ℝ))
      (fun _ _ => continuous_const)
      (fun _ _ => ⟨1, 0, zero_le_one, le_rfl, fun x => by simp [realExp_zero]⟩)
    simpa using h0
  intro ω ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨[], ?_⟩
    simp [evalStep, upperInt_zero, ENNReal.ofReal_pos.mpr hε]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_pos (abs_pos.mpr hc) |>.trans_eq (sq_abs c)
    obtain ⟨L, hL⟩ := h1 ω (ε / c ^ 2) (div_pos hε hc2)
    refine ⟨scaleStep c L, ?_⟩
    have heq : (fun y : Fin n → ℝ => ENNReal.ofReal ((c - evalStep (scaleStep c L) y) ^ 2 * obsDens T₀ σ ω y)) =
        (fun y : Fin n → ℝ => ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((1 - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
      ext y
      rw [evalStep_scale, ← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1; ring
    rw [heq, upperInt_smul_eq hc2]
    calc ENNReal.ofReal (c ^ 2) * upperInt (fun y => ENNReal.ofReal ((1 - evalStep L y) ^ 2 * obsDens T₀ σ ω y))
        < ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (ε / c ^ 2) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc2).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal (c ^ 2 * (ε / c ^ 2)) := (ENNReal.ofReal_mul (sq_nonneg c)).symm
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc2.ne']

lemma isL2_isLebInt {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f : Sample d n → ℝ} (hf : IsL2 T₀ σ f)
    (ω : Fin n → TensorIdx d) :
    IsLebInt (fun y : Fin n → ℝ => f (fun t => (ω t, y t)) * obsDens T₀ σ ω y) :=
  isLebInt_congr (isL2_isLebInt_mul hσ hf (isL2_const n T₀ hσ 1) ω) fun y => by ring

lemma isL2_add {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    IsL2 T₀ σ (fun z => f z + h z) := by
  intro ω ε hε
  obtain ⟨Lf, hLf⟩ := hf ω (ε / 4) (by linarith)
  obtain ⟨Lh, hLh⟩ := hh ω (ε / 4) (by linarith)
  refine ⟨Lf ++ Lh, ?_⟩
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal (((f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) - evalStep (Lf ++ Lh) y) ^ 2 * obsDens T₀ σ ω y) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) +
      ENNReal.ofReal 2 * ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) := by
    intro y
    have hw := obsDens_pos T₀ hσ ω y
    rw [evalStep_append, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((f (fun t => (ω t, y t)) - evalStep Lf y) - (h (fun t => (ω t, y t)) - evalStep Lh y))]
  calc upperInt (fun y => ENNReal.ofReal (((f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) - evalStep (Lf ++ Lh) y) ^ 2 * obsDens T₀ σ ω y))
      ≤ ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) +
        ENNReal.ofReal 2 * upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) :=
        le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
          (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal 2 * ENNReal.ofReal (ε / 4) :=
        ENNReal.add_lt_add
          (ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hLf)
          (ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hLh)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma isL2_smul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) (c : ℝ) {f : Sample d n → ℝ} (hf : IsL2 T₀ σ f) :
    IsL2 T₀ σ (fun z => c * f z) := by
  by_cases hc : c = 0
  · subst hc; simpa using isL2_const n T₀ hσ 0
  have hc2 : 0 < c ^ 2 := by positivity
  intro ω ε hε
  obtain ⟨L, hL⟩ := hf ω (ε / c ^ 2) (div_pos hε hc2)
  refine ⟨scaleStep c L, ?_⟩
  have heq : (fun y : Fin n → ℝ => ENNReal.ofReal ((c * f (fun t => (ω t, y t)) - evalStep (scaleStep c L) y) ^ 2 * obsDens T₀ σ ω y)) =
      (fun y : Fin n → ℝ => ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
    ext y; rw [evalStep_scale, ← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; ring
  rw [heq, upperInt_smul_eq hc2]
  calc ENNReal.ofReal (c ^ 2) * upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y))
      < ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (ε / c ^ 2) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc2).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal (c ^ 2 * (ε / c ^ 2)) := (ENNReal.ofReal_mul (sq_nonneg c)).symm
    _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc2.ne']

lemma isL2_sub {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    IsL2 T₀ σ (fun z => f z - h z) := by
  convert isL2_add hσ hf (isL2_smul hσ (-1) hh) using 1; ext z; ring

lemma isL2_finset_sum {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) (s : Finset ι)
    (f : ι → Sample d n → ℝ) (hf : ∀ i ∈ s, IsL2 T₀ σ (f i)) :
    IsL2 T₀ σ (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL2_const n T₀ hσ 0
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact isL2_add hσ (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma card_tensorIdx_eq_dStar {m : ℕ} (d : Fin m → ℕ) :
    Fintype.card (TensorIdx d) = dStar d := by
  simp [TensorIdx, dStar, Fintype.card_pi, Fintype.card_fin]

lemma expect_const {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (hd : ∀ j, 0 < d j) (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    expect T σ (fun _ : Sample d n => c) = c := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ => c * obsDens T σ ω y) = c := fun ω => by
    rw [lebInt_smul c (isLebInt_obsDens T hσ ω), lebInt_obsDens T hσ ω, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_tensorIdx_eq_dStar, nsmul_eq_mul, Nat.cast_pow]
  have hd_pos : 0 < dStar d := Finset.prod_pos fun j _ => hd j
  have hd_ne : ((dStar d : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_pos.mpr hd_pos).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]

lemma expect_add {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f h : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hh : ∀ ω, IsLebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => f z + h z) = expect T σ f + expect T σ h := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) * obsDens T σ ω y) =
      lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) +
      lebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_add (hf ω) (hh ω)]
    exact lebInt_congr fun y => add_mul _ _ _
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

lemma expect_smul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (c : ℝ) {f : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => c * f z) = c * expect T σ f := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (c * f (fun t => (ω t, y t))) * obsDens T σ ω y) =
      c * lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_smul c (hf ω)]
    exact lebInt_congr fun y => mul_assoc _ _ _
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma expect_sub {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f h : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hh : ∀ ω, IsLebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => f z - h z) = expect T σ f - expect T σ h := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (f (fun t => (ω t, y t)) - h (fun t => (ω t, y t))) * obsDens T σ ω y) =
      lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) -
      lebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_sub (hf ω) (hh ω)]
    exact lebInt_congr fun y => sub_mul _ _ _
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]

lemma expect_finset_sum {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*}
    (T : Tensor d) (σ : ℝ) (s : Finset ι) (f : ι → Sample d n → ℝ)
    (hf : ∀ i ∈ s, ∀ ω, IsLebInt (fun y => f i (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, expect T σ (f i) := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (∑ i ∈ s, f i (fun t => (ω t, y t))) * obsDens T σ ω y) =
      ∑ i ∈ s, lebInt (fun y => f i (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_finset_sum s (fun i y => f i (fun t => (ω t, y t)) * obsDens T σ ω y)
      (fun i hi => hf i hi ω)]
    exact lebInt_congr fun y => Finset.sum_mul _ _ _
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma expect_nonneg {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hnn : ∀ z, 0 ≤ f z) : 0 ≤ expect T σ f := by
  unfold expect
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun ω _ => ?_)
  exact lebInt_nonneg (hf ω) fun y => mul_nonneg (hnn _) (obsDens_pos T hσ ω y).le

lemma var_nonneg {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) :
    0 ≤ var T₀ σ g := by
  have hc : IsL2 T₀ σ (fun z => g z - expect T₀ σ g) := isL2_sub hσ hg (isL2_const n T₀ hσ _)
  have hint : ∀ ω, IsLebInt (fun y => (g (fun t => (ω t, y t)) - expect T₀ σ g) ^ 2 * obsDens T₀ σ ω y) := fun ω =>
    isLebInt_congr (isL2_isLebInt_mul hσ hc hc ω) fun y => by ring
  exact expect_nonneg T₀ hσ hint fun z => sq_nonneg _

lemma expect_congr {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f g : Sample d n → ℝ} (h : ∀ z, f z = g z) :
    expect T σ f = expect T σ g := by
  have hfg : f = g := funext h; rw [hfg]

lemma cov_add_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h₁ h₂ : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh₁ : IsL2 T₀ σ h₁) (hh₂ : IsL2 T₀ σ h₂) :
    cov T₀ σ f (fun z => h₁ z + h₂ z) = cov T₀ σ f h₁ + cov T₀ σ f h₂ := by
  have hsum : expect T₀ σ (fun z => h₁ z + h₂ z) = expect T₀ σ h₁ + expect T₀ σ h₂ :=
    expect_add T₀ σ (f := h₁) (h := h₂) (isL2_isLebInt hσ hh₁) (isL2_isLebInt hσ hh₂)
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hh₁c := isL2_sub hσ hh₁ (isL2_const n T₀ hσ (expect T₀ σ h₁))
  have hh₂c := isL2_sub hσ hh₂ (isL2_const n T₀ hσ (expect T₀ σ h₂))
  have hi1 := isL2_isLebInt_mul hσ hfc hh₁c
  have hi2 := isL2_isLebInt_mul hσ hfc hh₂c
  have halg : ∀ a b c d e k : ℝ, (a - b) * (c + d - (e + k)) = (a - b) * (c - e) + (a - b) * (d - k) := by
    intros; ring
  calc cov T₀ σ f (fun z => h₁ z + h₂ z)
      = expect T₀ σ (fun z => (f z - expect T₀ σ f) * (h₁ z - expect T₀ σ h₁) +
          (f z - expect T₀ σ f) * (h₂ z - expect T₀ σ h₂)) :=
        expect_congr T₀ σ fun z => by
          dsimp only; rw [hsum]; exact halg _ _ _ _ _ _
    _ = cov T₀ σ f h₁ + cov T₀ σ f h₂ :=
        expect_add T₀ σ (f := fun z => (f z - expect T₀ σ f) * (h₁ z - expect T₀ σ h₁))
          (h := fun z => (f z - expect T₀ σ f) * (h₂ z - expect T₀ σ h₂)) hi1 hi2

lemma cov_smul_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    cov T₀ σ f (fun z => c * h z) = c * cov T₀ σ f h := by
  have hsc : expect T₀ σ (fun z => c * h z) = c * expect T₀ σ h :=
    expect_smul T₀ σ c (f := h) (isL2_isLebInt hσ hh)
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hhc := isL2_sub hσ hh (isL2_const n T₀ hσ (expect T₀ σ h))
  have hi := isL2_isLebInt_mul hσ hfc hhc
  have halg : ∀ a b u v : ℝ, (a - b) * (c * u - c * v) = c * ((a - b) * (u - v)) := by
    intros; ring
  calc cov T₀ σ f (fun z => c * h z)
      = expect T₀ σ (fun z => c * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) :=
        expect_congr T₀ σ fun z => by
          dsimp only; rw [hsc]; exact halg _ _ _ _
    _ = c * cov T₀ σ f h :=
        expect_smul T₀ σ c (f := fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h)) hi

lemma cov_const_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (f : Sample d n → ℝ) (c : ℝ) :
    cov T₀ σ f (fun _ => c) = 0 := by
  unfold cov
  rw [expect_const n hd T₀ hσ c]
  simp [expect, lebInt_zero]

lemma cov_eq_expect_mul_of_mean_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) (hh0 : expect T₀ σ h = 0) :
    cov T₀ σ f h = expect T₀ σ (fun z => f z * h z) := by
  have h1 := isL2_isLebInt_mul hσ hf hh
  have h2 := isL2_isLebInt_mul hσ (isL2_const n T₀ hσ (expect T₀ σ f)) hh
  have hsub := expect_sub T₀ σ (f := fun z => f z * h z) (h := fun z => expect T₀ σ f * h z) h1 h2
  have hsm := expect_smul T₀ σ (expect T₀ σ f) (f := h) (isL2_isLebInt hσ hh)
  have halg : ∀ a b u : ℝ, (a - b) * (u - 0) = a * u - b * u := by intros; ring
  calc cov T₀ σ f h
      = expect T₀ σ (fun z => f z * h z - expect T₀ σ f * h z) :=
        expect_congr T₀ σ fun z => by rw [hh0]; exact halg _ _ _
    _ = expect T₀ σ (fun z => f z * h z) - expect T₀ σ (fun z => expect T₀ σ f * h z) := hsub
    _ = expect T₀ σ (fun z => f z * h z) - expect T₀ σ f * expect T₀ σ h := by rw [hsm]
    _ = expect T₀ σ (fun z => f z * h z) := by rw [hh0, mul_zero, sub_zero]

lemma var_eq_expect_sq_of_mean_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) {h : Sample d n → ℝ} (hh0 : expect T₀ σ h = 0) :
    var T₀ σ h = expect T₀ σ (fun z => (h z) ^ 2) := by
  unfold var; simp only [hh0, sub_zero]

lemma var_linear_comb {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (α β : ℝ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    var T₀ σ (fun z => α * f z + β * h z) =
      α ^ 2 * var T₀ σ f + 2 * α * β * cov T₀ σ f h + β ^ 2 * var T₀ σ h := by
  have hαf := isL2_smul hσ α hf
  have hβh := isL2_smul hσ β hh
  have hmean : expect T₀ σ (fun z => α * f z + β * h z) = α * expect T₀ σ f + β * expect T₀ σ h := by
    calc expect T₀ σ (fun z => α * f z + β * h z)
        = expect T₀ σ (fun z => α * f z) + expect T₀ σ (fun z => β * h z) :=
          expect_add T₀ σ (f := fun z => α * f z) (h := fun z => β * h z)
            (isL2_isLebInt hσ hαf) (isL2_isLebInt hσ hβh)
      _ = α * expect T₀ σ f + β * expect T₀ σ h := by
          rw [expect_smul T₀ σ α (f := f) (isL2_isLebInt hσ hf),
            expect_smul T₀ σ β (f := h) (isL2_isLebInt hσ hh)]
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hhc := isL2_sub hσ hh (isL2_const n T₀ hσ (expect T₀ σ h))
  have hff_raw := isL2_isLebInt_mul hσ hfc hfc
  have hhh_raw := isL2_isLebInt_mul hσ hhc hhc
  have hfh := isL2_isLebInt_mul hσ hfc hhc
  have hff : ∀ ω, IsLebInt (fun y => ((f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (hff_raw ω) fun y => by rw [sq]
  have hhh : ∀ ω, IsLebInt (fun y => ((h (fun t => (ω t, y t)) - expect T₀ σ h) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (hhh_raw ω) fun y => by rw [sq]
  have h1 : ∀ ω, IsLebInt (fun y => (α ^ 2 * (f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (α ^ 2) (hff ω)) fun y => by rw [mul_assoc]
  have h2 : ∀ ω, IsLebInt (fun y => ((2 * α * β) * ((f (fun t => (ω t, y t)) - expect T₀ σ f) *
      (h (fun t => (ω t, y t)) - expect T₀ σ h))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (2 * α * β) (hfh ω)) fun y => (mul_assoc (2 * α * β) _ _).symm
  have h3 : ∀ ω, IsLebInt (fun y => (β ^ 2 * (h (fun t => (ω t, y t)) - expect T₀ σ h) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (β ^ 2) (hhh ω)) fun y => by rw [mul_assoc]
  have h12 : ∀ ω, IsLebInt (fun y => ((α ^ 2 * (f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2 +
      (2 * α * β) * ((f (fun t => (ω t, y t)) - expect T₀ σ f) * (h (fun t => (ω t, y t)) - expect T₀ σ h)))) *
      obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_add (h1 ω) (h2 ω)) fun y => by rw [add_mul]
  have ha1 := expect_add T₀ σ
    (f := fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
      (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h)))
    (h := fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) h12 h3
  have ha2 := expect_add T₀ σ
    (f := fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2)
    (h := fun z => (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) h1 h2
  have hs1 := expect_smul T₀ σ (α ^ 2) (f := fun z => (f z - expect T₀ σ f) ^ 2) hff
  have hs2 := expect_smul T₀ σ (2 * α * β) (f := fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h)) hfh
  have hs3 := expect_smul T₀ σ (β ^ 2) (f := fun z => (h z - expect T₀ σ h) ^ 2) hhh
  have halg : ∀ a b u v : ℝ, (α * a + β * u - (α * b + β * v)) ^ 2 =
      (α ^ 2 * (a - b) ^ 2 + (2 * α * β) * ((a - b) * (u - v))) + β ^ 2 * (u - v) ^ 2 := by
    intros; ring
  calc var T₀ σ (fun z => α * f z + β * h z)
      = expect T₀ σ (fun z => (α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
          (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) +
          β ^ 2 * (h z - expect T₀ σ h) ^ 2) :=
        expect_congr T₀ σ fun z => by dsimp only; rw [hmean]; exact halg _ _ _ _
    _ = expect T₀ σ (fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
          (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) +
        expect T₀ σ (fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) := ha1
    _ = (expect T₀ σ (fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2) +
         expect T₀ σ (fun z => (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h)))) +
        expect T₀ σ (fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) := by rw [ha2]
    _ = α ^ 2 * var T₀ σ f + 2 * α * β * cov T₀ σ f h + β ^ 2 * var T₀ σ h := by
        rw [hs1, hs2, hs3]; rfl

/-- Exact Cauchy–Schwarz inequality in `L²(P_{T₀})`: `Cov(f, h)² ≤ Var(f) * Var(h)`. -/
lemma cov_sq_le_var_mul_var {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    (cov T₀ σ f h) ^ 2 ≤ var T₀ σ f * var T₀ σ h := by
  have hquad : ∀ t : ℝ, 0 ≤ var T₀ σ f - 2 * t * cov T₀ σ f h + t ^ 2 * var T₀ σ h := by
    intro t
    have hnn := var_nonneg hσ (isL2_add hσ (isL2_smul hσ 1 hf) (isL2_smul hσ (-t) hh))
    rw [var_linear_comb T₀ hσ 1 (-t) hf hh] at hnn
    linarith
  have hv_nn : 0 ≤ var T₀ σ h := var_nonneg hσ hh
  by_cases hv0 : var T₀ σ h = 0
  · have hcov0 : cov T₀ σ f h = 0 := by
      by_contra hne
      have h1 := hquad ((var T₀ σ f + 1) / (2 * cov T₀ σ f h))
      rw [hv0, mul_zero, add_zero] at h1
      have hcancel : 2 * ((var T₀ σ f + 1) / (2 * cov T₀ σ f h)) * cov T₀ σ f h = var T₀ σ f + 1 := by
        field_simp [hne]
      linarith
    rw [hcov0, hv0]; norm_num
  · have hv_pos : 0 < var T₀ σ h := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have h1 := hquad (cov T₀ σ f h / var T₀ σ h)
    have hmul := mul_nonneg h1 hv_pos.le
    have halg : (var T₀ σ f - 2 * (cov T₀ σ f h / var T₀ σ h) * cov T₀ σ f h +
        (cov T₀ σ f h / var T₀ σ h) ^ 2 * var T₀ σ h) * var T₀ σ h =
        var T₀ σ f * var T₀ σ h - (cov T₀ σ f h) ^ 2 := by
      field_simp [hv_pos.ne']; ring
    linarith

/-- Exact Gaussian likelihood ratio `L_{T/T₀}(ω, Y) = dP_T / dP_{T₀}`. -/
noncomputable def likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) (σ : ℝ) (z : Sample d n) : ℝ :=
  ∏ t : Fin n,
    realExp (((T (z t).1 - T₀ (z t).1) * ((z t).2 - T₀ (z t).1)) / σ ^ 2 -
      (T (z t).1 - T₀ (z t).1) ^ 2 / (2 * σ ^ 2))

lemma likelihoodRatio_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) :
    likelihoodRatio T T₀ σ (fun t => (ω t, y t)) * obsDens T₀ σ ω y = obsDens T σ ω y := by
  simp only [likelihoodRatio, obsDens, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold gaussDens
  rw [mul_left_comm, ← realExp_add]
  congr 2
  field_simp [hσ.ne']; ring

lemma likelihoodRatio_isL2 {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (likelihoodRatio (n := n) T T₀ σ) := by
  let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω t x =>
    realExp (((T (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 -
      (T (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2))
  refine isL2_of_prod_continuous_exp_growth T₀ hσ φ ?_ ?_
  · intro ω t
    dsimp only [φ]
    exact realExp_continuous.comp
      ((((continuous_const.mul (continuous_id.sub continuous_const)).div_const (σ ^ 2)).sub continuous_const))
  · intro ω t
    let Δ := T (ω t) - T₀ (ω t)
    let μ₀ := T₀ (ω t)
    let C := realExp (|Δ * μ₀| / σ ^ 2 + Δ ^ 2 / (2 * σ ^ 2))
    let A := |Δ| / σ ^ 2
    refine ⟨C, A, (realExp_pos _).le, by positivity, fun x => ?_⟩
    dsimp only [φ]
    rw [abs_of_pos (realExp_pos _), ← realExp_add]
    refine realExp_mono ?_
    have h1 : Δ * x ≤ |Δ| * |x| := by have := le_abs_self (Δ * x); rwa [abs_mul] at this
    have h2 : -(Δ * μ₀) ≤ |Δ * μ₀| := neg_le_abs _
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hsplit : (Δ * (x - μ₀)) / σ ^ 2 - Δ ^ 2 / (2 * σ ^ 2) =
        (Δ * x) / σ ^ 2 + (-(Δ * μ₀)) / σ ^ 2 - Δ ^ 2 / (2 * σ ^ 2) := by ring
    rw [hsplit]
    have hd1 : Δ * x / σ ^ 2 ≤ |Δ| / σ ^ 2 * |x| := by
      rw [show |Δ| / σ ^ 2 * |x| = |Δ| * |x| / σ ^ 2 by ring]
      exact div_le_div_of_nonneg_right h1 hσ2.le
    have hd2 : -(Δ * μ₀) / σ ^ 2 ≤ |Δ * μ₀| / σ ^ 2 := div_le_div_of_nonneg_right h2 hσ2.le
    have hd3 : 0 ≤ Δ ^ 2 / (2 * σ ^ 2) := by positivity
    linarith

lemma expect_eq_expect_mul_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (g : Sample d n → ℝ) :
    expect T σ g = expect T₀ σ (fun z => g z * likelihoodRatio T T₀ σ z) := by
  unfold expect
  congr 1
  refine Finset.sum_congr rfl fun ω _ => lebInt_congr fun y => ?_
  rw [mul_assoc, likelihoodRatio_mul_obsDens T T₀ hσ ω y]

lemma expect_likelihoodRatio_eq_one {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    expect T₀ σ (likelihoodRatio (n := n) T T₀ σ) = 1 := by
  have h1 := expect_eq_expect_mul_likelihoodRatio T T₀ hσ (fun _ : Sample d n => (1 : ℝ))
  rw [expect_const n hd T hσ 1] at h1
  simpa using h1.symm

lemma cov_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) :
    cov T₀ σ g (likelihoodRatio T T₀ σ) = expect T σ g - expect T₀ σ g := by
  have hL := likelihoodRatio_isL2 n T T₀ hσ
  have hL1 := expect_likelihoodRatio_eq_one n hd T T₀ hσ
  have hLm : expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) = 0 := by
    have hsub := expect_sub T₀ σ (f := likelihoodRatio T T₀ σ) (h := fun _ => 1)
      (isL2_isLebInt hσ hL) (isL2_isLebInt hσ (isL2_const n T₀ hσ 1))
    rw [hsub, hL1, expect_const n hd T₀ hσ 1, sub_self]
  have hcov_eq : cov T₀ σ g (likelihoodRatio T T₀ σ) =
      cov T₀ σ g (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) := by
    have hsub : (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) =
        (fun z : Sample d n => likelihoodRatio T T₀ σ z + (-1)) := by ext z; ring
    rw [hsub, cov_add_right T₀ hσ hg hL (isL2_const n T₀ hσ (-1)), cov_const_right hd T₀ hσ g (-1), add_zero]
  have hsub2 := expect_sub T₀ σ (f := fun z => g z * likelihoodRatio T T₀ σ z) (h := g)
    (isL2_isLebInt_mul hσ hg hL) (isL2_isLebInt hσ hg)
  calc cov T₀ σ g (likelihoodRatio T T₀ σ)
      = cov T₀ σ g (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) := hcov_eq
    _ = expect T₀ σ (fun z : Sample d n => g z * (likelihoodRatio T T₀ σ z - 1)) :=
        cov_eq_expect_mul_of_mean_zero T₀ hσ hg (isL2_sub hσ hL (isL2_const n T₀ hσ 1)) hLm
    _ = expect T₀ σ (fun z : Sample d n => g z * likelihoodRatio T T₀ σ z - g z) :=
        expect_congr T₀ σ fun z => by ring
    _ = expect T₀ σ (fun z : Sample d n => g z * likelihoodRatio T T₀ σ z) - expect T₀ σ g := hsub2
    _ = expect T σ g - expect T₀ σ g := by rw [← expect_eq_expect_mul_likelihoodRatio T T₀ hσ g]

/-- Exact Gaussian likelihood-ratio Gram kernel:
`E_{T₀}[L_{T₁} L_{T₂}] = ((1/d*) ∑_ω exp((T₁ - T₀)_ω (T₂ - T₀)_ω / σ²))^n`. -/
lemma expect_likelihoodRatio_mul {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (T₀ T₁ T₂ : Tensor d) :
    expect T₀ σ (fun z : Sample d n => likelihoodRatio T₁ T₀ σ z * likelihoodRatio T₂ T₀ σ z) =
      ((dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d,
        realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)) ^ n := by
  have h1d : ∀ idx : TensorIdx d,
      lebInt1 (fun x =>
        realExp (((T₁ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₁ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₂ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ idx) σ x) =
      realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2) := by
    intro idx
    set Δ₁ := T₁ idx - T₀ idx
    set Δ₂ := T₂ idx - T₀ idx
    set μ₀ := T₀ idx
    set t := (Δ₁ + Δ₂) / σ ^ 2
    set c := -((Δ₁ + Δ₂) * μ₀) / σ ^ 2 - (Δ₁ ^ 2 + Δ₂ ^ 2) / (2 * σ ^ 2)
    have hpt : ∀ x : ℝ,
        realExp ((Δ₁ * (x - μ₀)) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2)) *
        realExp ((Δ₂ * (x - μ₀)) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) *
        gaussDens μ₀ σ x =
        realExp c * (realExp (t * x) * gaussDens μ₀ σ x) := by
      intro x
      rw [← mul_assoc, ← realExp_add, ← realExp_add]
      have hexp : Δ₁ * (x - μ₀) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2) +
          (Δ₂ * (x - μ₀) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) = c + t * x := by
        dsimp only [t, c]; field_simp [hσ.ne']; ring
      rw [hexp]
    have hcongr : lebInt1 (fun x =>
        realExp ((Δ₁ * (x - μ₀)) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2)) *
        realExp ((Δ₂ * (x - μ₀)) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) *
        gaussDens μ₀ σ x) =
        lebInt1 (fun x => realExp c * (realExp (t * x) * gaussDens μ₀ σ x)) :=
      lebInt_congr fun y => hpt (y 0)
    rw [hcongr,
      lebInt1_smul (realExp c) (isLebInt1_exp_mul_gaussDens t μ₀ hσ),
      lebInt1_gauss_mgf t μ₀ hσ, ← realExp_add]
    have hexp2 : c + (μ₀ * t + σ ^ 2 * t ^ 2 / 2) = Δ₁ * Δ₂ / σ ^ 2 := by
      dsimp only [t, c]; field_simp [hσ.ne']; ring
    rw [hexp2]
  have h1d_int : ∀ idx : TensorIdx d,
      IsLebInt1 (fun x =>
        realExp (((T₁ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₁ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₂ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ idx) σ x) := by
    intro idx
    set Δ₁ := T₁ idx - T₀ idx
    set Δ₂ := T₂ idx - T₀ idx
    set μ₀ := T₀ idx
    set t := (Δ₁ + Δ₂) / σ ^ 2
    set c := -((Δ₁ + Δ₂) * μ₀) / σ ^ 2 - (Δ₁ ^ 2 + Δ₂ ^ 2) / (2 * σ ^ 2)
    refine isLebInt_congr (isLebInt1_smul (realExp c) (isLebInt1_exp_mul_gaussDens t μ₀ hσ)) fun y => ?_
    dsimp only
    rw [← mul_assoc, ← realExp_add, ← realExp_add]
    have hexp : c + t * y 0 = Δ₁ * (y 0 - μ₀) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2) +
        (Δ₂ * (y 0 - μ₀) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) := by
      dsimp only [t, c]; field_simp [hσ.ne']; ring
    rw [hexp]
  unfold expect
  have hω : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ =>
        (likelihoodRatio T₁ T₀ σ (fun t => (ω t, y t)) *
         likelihoodRatio T₂ T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) =
      ∏ t : Fin n, realExp ((T₁ (ω t) - T₀ (ω t)) * (T₂ (ω t) - T₀ (ω t)) / σ ^ 2) := by
    intro ω
    have hprod_eq : ∀ y : Fin n → ℝ,
        (likelihoodRatio T₁ T₀ σ (fun t => (ω t, y t)) *
         likelihoodRatio T₂ T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y =
        ∏ t : Fin n,
          (realExp (((T₁ (ω t) - T₀ (ω t)) * (y t - T₀ (ω t))) / σ ^ 2 - (T₁ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
           realExp (((T₂ (ω t) - T₀ (ω t)) * (y t - T₀ (ω t))) / σ ^ 2 - (T₂ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
           gaussDens (T₀ (ω t)) σ (y t)) := by
      intro y
      simp only [likelihoodRatio, obsDens, ← Finset.prod_mul_distrib]
    rw [lebInt_congr hprod_eq, lebInt_prod
      (fun t x => realExp (((T₁ (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 - (T₁ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 - (T₂ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ (ω t)) σ x)
      (fun t => h1d_int (ω t))]
    exact Finset.prod_congr rfl fun t _ => h1d (ω t)
  simp_rw [hω]
  have hsum_pow : (∑ ω : Fin n → TensorIdx d,
      ∏ t : Fin n, realExp ((T₁ (ω t) - T₀ (ω t)) * (T₂ (ω t) - T₀ (ω t)) / σ ^ 2)) =
      (∑ idx : TensorIdx d, realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (idx : TensorIdx d) =>
      realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hsum_pow, mul_pow, inv_pow]

/-- Global unbiasedness on the fixed-multilinear-rank Tucker manifold `M_r`
for the linear functional `g_I(T) = ⟨T, I⟩`. -/
def IsUnbiased {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (I : Tensor d) (n : ℕ) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ T ∈ tuckerManifold r, expect T σ g = frobInner T I

/-- Local (first-order) unbiasedness at `T₀ ∈ M_r` for the linear functional `g_I(T) = ⟨T, I⟩`,
literally matching the authoritative SolveAll specification:
`d/ds E_{γ(s)}[g]|_{s=0} = ⟨γ'(0), I⟩` along every smooth curve `γ` in `M_r` with `γ(0) = T₀`. -/
def IsLocallyUnbiased {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ →
    HasDerivAt (fun s => expect (γ s) σ g) (frobInner (deriv γ 0) I) 0

/-- Every globally unbiased estimator on `M_r` is locally unbiased at every `T₀ ∈ M_r`. -/
lemma isUnbiased_imp_locallyUnbiased {m : ℕ} {d : Fin m → ℕ} {r : Fin m → ℕ}
    {T₀ I : Tensor d} (_hT₀ : T₀ ∈ tuckerManifold r) {n : ℕ} {σ : ℝ} {g : Sample d n → ℝ}
    (hunb : IsUnbiased r I n σ g) :
    IsLocallyUnbiased r T₀ I n σ g := by
  intro γ hγ
  have hev : (fun s => expect (γ s) σ g) =ᶠ[𝓝 0] (fun s => frobInner (γ s) I) := by
    filter_upwards [hγ.2.2] with s hs
    exact hunb (γ s) hs
  have hderiv_lin : HasDerivAt (fun s => frobInner (γ s) I) (frobInner (deriv γ 0) I) 0 := by
    have hcoord : ∀ idx : TensorIdx d,
        HasDerivAt (fun s => γ s idx * I idx) (deriv γ 0 idx * I idx) 0 := by
      intro idx
      have hdγ : HasDerivAt γ (deriv γ 0) 0 :=
        (hγ.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt
      have hd_idx : HasDerivAt (fun s => γ s idx) (deriv γ 0 idx) 0 :=
        (hasDerivAt_pi'.mp hdγ) idx
      simpa using hasDerivAt_mul' hd_idx (hasDerivAt_const (0 : ℝ) (I idx))
    simpa [frobInner] using hasDerivAt_finset_sum' Finset.univ (fun idx _ => hcoord idx)
  exact hderiv_lin.congr_of_eventuallyEq hev

end ObservationModel

/-! ## Section 3B (Part 2): Exact First-Order CRLB, Exact Attainment, and Curvature-Tightened Bhattacharyya CRLB -/

section IntrinsicCRLB

open Filter Topology

/-- Helper: `(1 + u)^n - 1 = u * ∑ k ∈ range n, (1 + u)^k`. -/
lemma one_add_pow_sub_one (n : ℕ) (u : ℝ) :
    (1 + u) ^ n - 1 = u * ∑ k ∈ Finset.range n, (1 + u) ^ k := by
  have h := geom_sum_mul (1 + u) n
  have hsub : 1 + u - 1 = u := by ring
  rw [hsub] at h
  linarith

/-- Helper: exact variance of a likelihood ratio `L_{T/T₀}`. -/
lemma var_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    var T₀ σ (likelihoodRatio (n := n) T T₀ σ) =
      expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) - 1 := by
  have hL := likelihoodRatio_isL2 n T T₀ hσ
  have hL1 := expect_likelihoodRatio_eq_one n hd T T₀ hσ
  have hLsq := isL2_isLebInt_mul hσ hL hL
  have hL1int := isL2_isLebInt hσ hL
  have h1int := isL2_isLebInt hσ (isL2_const n T₀ hσ 1)
  have h2Lint : ∀ ω, IsLebInt (fun y => (2 * likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul 2 (hL1int ω)) fun y => (mul_assoc 2 _ _).symm
  have hsub_int : ∀ ω, IsLebInt (fun y => (likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t)) *
      likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t)) -
      2 * likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_sub (hLsq ω) (h2Lint ω)) fun y => by rw [sub_mul]
  have halg : ∀ a : ℝ, (a - 1) ^ 2 = (a * a - 2 * a) + 1 := fun a => by ring
  calc var T₀ σ (likelihoodRatio (n := n) T T₀ σ)
      = expect T₀ σ (fun z : Sample d n => (likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z -
          2 * likelihoodRatio T T₀ σ z) + 1) :=
        expect_congr T₀ σ fun z => by rw [hL1]; exact halg _
    _ = expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z -
          2 * likelihoodRatio T T₀ σ z) + expect T₀ σ (fun _ : Sample d n => (1 : ℝ)) :=
        expect_add T₀ σ
          (f := fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z - 2 * likelihoodRatio T T₀ σ z)
          (h := fun _ : Sample d n => (1 : ℝ)) hsub_int h1int
    _ = (expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) -
          expect T₀ σ (fun z : Sample d n => 2 * likelihoodRatio T T₀ σ z)) + 1 := by
        rw [expect_sub T₀ σ
          (f := fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z)
          (h := fun z : Sample d n => 2 * likelihoodRatio T T₀ σ z) hLsq h2Lint,
          expect_const n hd T₀ hσ 1]
    _ = expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) - 1 := by
        rw [expect_smul T₀ σ 2 (f := likelihoodRatio (n := n) T T₀ σ) hL1int, hL1]; ring

/-- Helper: right-sided slope limit from `HasDerivAt` at `0`. -/
lemma hasDerivAt_tendsto_div_right {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun h : ℝ => (f h - f 0) / h) (𝓝[>] 0) (𝓝 f') := by
  have h0 : Tendsto (fun h : ℝ => ‖h - 0‖⁻¹ * ‖f h - f 0 - (h - 0) • f'‖) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto.mp hf).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp h0) ε hε
  filter_upwards [self_mem_nhdsWithin, hev] with h (hh : 0 < h) hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] at hdist
  rw [Real.dist_eq]
  have heq : |(f h - f 0) / h - f'| = ‖h - 0‖⁻¹ * ‖f h - f 0 - (h - 0) • f'‖ := by
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hh]
    have h1 : (f h - f 0) / h - f' = h⁻¹ * (f h - f 0 - h * f') := by field_simp [hh.ne']
    rw [h1, abs_mul, abs_inv, abs_of_pos hh]
  rwa [heq]

/-- **Part I — Exact Nonasymptotic First-Order Constrained CRLB on General-Rank Tucker Manifolds:**
For every `m ≥ 2`, arbitrary ambient dimensions `d`, arbitrary feasible multilinear rank
`1 ≤ r_j ≤ d_j`, every `T₀ ∈ M_r`, every linear functional query `I`, every sample size `n ≥ 1`,
every noise level `σ > 0`, and every `L²(P_{T₀})` locally unbiased scalar estimator `g`,
`Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F²`
with zero `(1 - o(1))` curvature discount and zero incoherence or SNR assumptions. -/
theorem firstOrder_crlb_locallyUnbiased {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hgL2 : IsL2 T₀ σ g)
    (hloc : IsLocallyUnbiased r T₀ I n σ g) :
    (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) ≤ var T₀ σ g := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set V : Tensor d := projTangent r T₀ I
  by_cases hV0 : frobNormSq V = 0
  · rw [hV0, mul_zero]; exact var_nonneg hσ hgL2
  have hV_pos : 0 < frobNormSq V := lt_of_le_of_ne (frobNormSq_nonneg V) (Ne.symm hV0)
  have hV_mem : V ∈ tangentSpace r T₀ := projSubspace_mem (tangentSpace r T₀) I
  have hVI : frobInner V I = frobNormSq V := by
    have horth := projSubspace_orth (tangentSpace r T₀) I hV_mem
    rw [frobInner_sub_left] at horth
    change frobInner I V - frobInner V V = 0 at horth
    rw [frobInner_comm, frobNormSq]
    linarith
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hV_gauge : V ∈ tuckerTangentSubspace td := by
    rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  rcases hV_gauge with ⟨gV, hgV⟩
  let γ : ℝ → Tensor d := polyCurve td gV
  have hγ_smooth : IsSmoothCurveIn r T₀ γ := polyCurve_isSmoothCurveIn hm0 hr1 hT₀ td gV
  have hγ_deriv : HasDerivAt γ V 0 := hgV ▸ polyCurve_hasDerivAt td gV
  have hγ_d0 : deriv γ 0 = V := hγ_deriv.deriv
  have hE_deriv : HasDerivAt (fun s => expect (γ s) σ g) (frobNormSq V) 0 := by
    have h := hloc γ hγ_smooth
    rwa [hγ_d0, hVI] at h
  -- LHS limit: ((E_{γ(h)}[g] - E_{T₀}[g]) / h)^2 → ‖V‖_F^4
  have hLHS_lim : Tendsto (fun h : ℝ => ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2)
      (𝓝[>] 0) (𝓝 (frobNormSq V ^ 2)) := by
    have hslope : Tendsto (fun h : ℝ => (expect (γ h) σ g - expect (γ 0) σ g) / h)
        (𝓝[>] 0) (𝓝 (frobNormSq V)) := hasDerivAt_tendsto_div_right hE_deriv
    have h0 : γ 0 = T₀ := polyCurve_zero td gV
    simp only [h0] at hslope
    exact hslope.pow 2
  -- RHS limit: (E_{T₀}[L_{γ(h)}^2] - 1) / h^2 → (n / (σ^2 d*)) ‖V‖_F^2
  let u : ℝ → ℝ := fun h =>
    (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1)
  have hcoord_slope : ∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => (γ h idx - T₀ idx) / h) (𝓝[>] 0) (𝓝 (V idx)) := by
    intro idx
    have hd_idx : HasDerivAt (fun s => γ s idx) (V idx) 0 := (hasDerivAt_pi'.mp hγ_deriv) idx
    have h0 : γ 0 idx = T₀ idx := congrFun (polyCurve_zero td gV) idx
    simpa [h0] using hasDerivAt_tendsto_div_right hd_idx
  have hterm_lim : ∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1) / h ^ 2)
        (𝓝[>] 0) (𝓝 ((V idx) ^ 2 / σ ^ 2)) := by
    intro idx
    let q : ℝ → ℝ := fun h => (γ h idx - T₀ idx) / h
    let x : ℝ → ℝ := fun h => (γ h idx - T₀ idx) ^ 2 / σ ^ 2
    have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (V idx)) := hcoord_slope idx
    have hq2_lim : Tendsto (fun h => (q h) ^ 2 / σ ^ 2) (𝓝[>] 0) (𝓝 ((V idx) ^ 2 / σ ^ 2)) :=
      (hq_lim.pow 2).div_const (σ ^ 2)
    have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hx_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), x h = h ^ 2 * ((q h) ^ 2 / σ ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [x, q]
      field_simp [hh.ne', hσ.ne']
    have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h => h ^ 2 * ((q h) ^ 2 / σ ^ 2)) (𝓝[>] 0) (𝓝 (0 ^ 2 * ((V idx) ^ 2 / σ ^ 2))) :=
        (hid_lim.pow 2).mul hq2_lim
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h0
      exact h0.congr' (hx_eq.mono fun _ hh => hh.symm)
    have hrem_lim : Tendsto (fun h : ℝ => (realExp (x h) - (1 + x h)) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |x h| ≤ 1 := by
        have hlt : ∀ᶠ h in 𝓝[>] (0 : ℝ), x h ∈ Metric.ball (0 : ℝ) 1 :=
          hx_lim (Metric.ball_mem_nhds 0 one_pos)
        filter_upwards [hlt] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        exact hh.le
      have hbound_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ‖(realExp (x h) - (1 + x h)) / h ^ 2‖ ≤ 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hx_eq, hsmall] with h (hh : 0 < h) hxh hxs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hh)]
        have ht := realExp_taylor1_bound hxs
        have hx_nn : 0 ≤ x h := by dsimp only [x]; positivity
        rw [abs_of_nonneg hx_nn] at ht
        rw [div_le_iff₀ (sq_pos_of_pos hh)]
        calc |realExp (x h) - (1 + x h)|
            ≤ 2 * (x h) ^ 2 := ht
          _ = 2 * (h ^ 2 * ((q h) ^ 2 / σ ^ 2)) ^ 2 := by rw [hxh]
          _ = 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2 * h ^ 2 := by ring
      have hub_lim : Tendsto (fun h : ℝ => 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hid_lim.pow 2)).mul (hq2_lim.pow 2)
        simpa using h
      exact squeeze_zero_norm' hbound_ev hub_lim
    have hsum_lim := hq2_lim.add hrem_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hx_eq] with h (hh : 0 < h) hxh
    have hdiv : x h / h ^ 2 = (q h) ^ 2 / σ ^ 2 := by rw [hxh]; field_simp [hh.ne']
    have hsplit : (q h) ^ 2 / σ ^ 2 + (realExp (x h) - (1 + x h)) / h ^ 2 =
        (realExp (x h) - 1) / h ^ 2 := by
      rw [← hdiv]; ring
    exact hsplit
  have hu_div_lim : Tendsto (fun h : ℝ => u h / h ^ 2) (𝓝[>] 0)
      (𝓝 ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))) := by
    have hsum := tendsto_finset_sum Finset.univ fun idx _ => hterm_lim idx
    have hmul := hsum.const_mul (dStar d : ℝ)⁻¹
    have hval : (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (V idx) ^ 2 / σ ^ 2 =
        (dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2) := by
      rw [frobNormSq, frobInner]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      congr 2; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hval] at hmul
    refine hmul.congr fun h => ?_
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]; ring
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hprod := (hid_lim.pow 2).mul hu_div_lim
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']
  have hRHS_lim : Tendsto (fun h : ℝ => var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2))
      (𝓝[>] 0) (𝓝 (var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))))) := by
    have hgeom_lim : Tendsto (fun h : ℝ => ∑ k ∈ Finset.range n, (1 + u h) ^ k) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
      have h1 : Tendsto (fun h : ℝ => 1 + u h) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add hu_lim
      have hs := tendsto_finset_sum (Finset.range n) fun k _ => h1.pow k
      simpa using hs
    have hvar_lim : Tendsto (fun h : ℝ => var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2)
        (𝓝[>] 0) (𝓝 ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2)))) := by
      have hprod := hgeom_lim.mul hu_div_lim
      refine hprod.congr fun h => ?_
      rw [var_likelihoodRatio hd (γ h) T₀ hσ, expect_likelihoodRatio_mul n hσ T₀ (γ h) (γ h)]
      have h1u : (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, realExp ((γ h idx - T₀ idx) * (γ h idx - T₀ idx) / σ ^ 2) =
          1 + u h := by
        simp only [u]
        have hsum_sub : ∑ idx : TensorIdx d, (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1) =
            (∑ idx : TensorIdx d, realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2)) - (dStar d : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar, nsmul_eq_mul, mul_one]
        rw [hsum_sub, mul_sub, inv_mul_cancel₀ hdStar_pos.ne']
        have hsq : ∀ idx : TensorIdx d, (γ h idx - T₀ idx) * (γ h idx - T₀ idx) = (γ h idx - T₀ idx) ^ 2 :=
          fun idx => (sq _).symm
        simp_rw [hsq]; ring
      rw [h1u, one_add_pow_sub_one n (u h)]
      ring
    exact hvar_lim.const_mul (var T₀ σ g)
  -- Pointwise Cauchy–Schwarz inequality for every h > 0:
  have hpt_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2 ≤
        var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hcs := cov_sq_le_var_mul_var T₀ hσ hgL2 (likelihoodRatio_isL2 n (γ h) T₀ hσ)
    rw [cov_likelihoodRatio hd (γ h) T₀ hσ hgL2] at hcs
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    have hdiv := div_le_div_of_nonneg_right hcs hh2.le
    have hL : ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2 = (expect (γ h) σ g - expect T₀ σ g) ^ 2 / h ^ 2 := by
      rw [div_pow]
    have hR : var T₀ σ g * var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2 =
        var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2) := by ring
    rw [hL, ← hR]; exact hdiv
  have hlim_le : frobNormSq V ^ 2 ≤ var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))) :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hpt_le
  -- Cancel frobNormSq V > 0 and solve for var T₀ σ g:
  have hcoef_pos : 0 < σ ^ 2 * (dStar d : ℝ) / (n : ℝ) := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hlim_le hcoef_pos.le
  have hR_simp : (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) *
      (var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2)))) =
      frobNormSq V * var T₀ σ g := by
    field_simp [hσ.ne', hdStar_pos.ne', hn_pos.ne']
  have hL_simp : (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V ^ 2 =
      frobNormSq V * ((σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V) := by ring
  rw [hL_simp, hR_simp] at hmul_le
  exact le_of_mul_le_mul_left hmul_le hV_pos

/-! ### Exact Attainment of Part I by the Explicit Locally Unbiased Affine Estimator -/

/-- Single-observation linear score term `(Y_t - (T₀)_{ω_t}) V_{ω_t}`. -/
def coordLinear {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ V : Tensor d) (t : Fin n) (z : Sample d n) : ℝ :=
  ((z t).2 - T₀ (z t).1) * V (z t).1

/-- Explicit oracle locally unbiased affine estimator attaining the exact Part I CRLB with equality:
`g_loc(ω, Y) = ⟨T₀, I⟩ + (d* / n) ∑_{t=1}^n (Y_t - (T₀)_{ω_t}) [P_{T₀}(I)]_{ω_t}`. -/
noncomputable def oracleEst {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) (z : Sample d n) : ℝ :=
  frobInner T₀ I + ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear T₀ (projTangent r T₀ I) t z

/-- Sum over all `n`-tuples of tensor indices of a function depending only on coordinate `t`. -/
lemma sum_fun_apply_eq {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (_hn : 1 ≤ n)
    (t : Fin n) (F : TensorIdx d → ℝ) :
    ∑ ω : Fin n → TensorIdx d, F (ω t) =
      (dStar d : ℝ) ^ (n - 1) * ∑ idx : TensorIdx d, F idx := by
  let e : (Fin n → TensorIdx d) ≃ TensorIdx d × ({s : Fin n // s ≠ t} → TensorIdx d) :=
    { toFun := fun ω => (ω t, fun s => ω s.1)
      invFun := fun p s => if h : s = t then p.1 else p.2 ⟨s, h⟩
      left_inv := fun ω => by ext s; by_cases h : s = t <;> simp [h]
      right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
  have hsum : ∑ ω : Fin n → TensorIdx d, F (ω t) =
      ∑ p : TensorIdx d × ({s : Fin n // s ≠ t} → TensorIdx d), F p.1 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_tensorIdx_eq_dStar,
    nsmul_eq_mul]
  have hcard : Fintype.card {s : Fin n // s ≠ t} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, Nat.cast_pow, ← Finset.mul_sum]

lemma coordLinear_isL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t : Fin n) :
    IsL2 T₀ σ (coordLinear (n := n) T₀ V t) := by
  let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω s x =>
    if s = t then (x - T₀ (ω s)) * V (ω s) else 1
  have hprod : IsL2 T₀ σ (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) := by
    refine isL2_of_prod_continuous_exp_growth T₀ hσ φ ?_ ?_
    · intro ω s
      dsimp only [φ]
      split_ifs
      · exact (continuous_id.sub continuous_const).mul continuous_const
      · exact continuous_const
    · intro ω s
      dsimp only [φ]
      split_ifs
      · let c1 := |V (ω s)|
        let c0 := |T₀ (ω s)| * |V (ω s)|
        refine ⟨c1 + c0, 1, by positivity, zero_le_one, fun x => ?_⟩
        have h1 : |(x - T₀ (ω s)) * V (ω s)| ≤ c1 * |x| + c0 := by
          rw [abs_mul]
          have hsub : |x - T₀ (ω s)| ≤ |x| + |T₀ (ω s)| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-T₀ (ω s))
          calc |x - T₀ (ω s)| * |V (ω s)|
              ≤ (|x| + |T₀ (ω s)|) * |V (ω s)| := mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
            _ = c1 * |x| + c0 := by dsimp only [c1, c0]; ring
        have hexp1 : 1 ≤ realExp |x| := realExp_ge_one_of_nonneg (abs_nonneg x)
        have hexp2 : |x| ≤ realExp |x| := by linarith [realExp_ge_one_add_of_nonneg (abs_nonneg x)]
        have hnn1 : 0 ≤ c1 := abs_nonneg _
        have hnn0 : 0 ≤ c0 := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [one_mul]
        calc |(x - T₀ (ω s)) * V (ω s)|
            ≤ c1 * |x| + c0 := h1
          _ ≤ c1 * realExp |x| + c0 * realExp |x| :=
              add_le_add (mul_le_mul_of_nonneg_left hexp2 hnn1) (by nlinarith only [hnn0, hexp1])
          _ = (c1 + c0) * realExp |x| := by ring
      · refine ⟨1, 0, zero_le_one, le_rfl, fun x => by simp [realExp_zero]⟩
  have heq : (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) =
      coordLinear (n := n) T₀ V t := by
    ext z
    rw [Finset.prod_eq_single t]
    · simp [φ, coordLinear]
    · intro s _ hst; simp [φ, hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  rwa [heq] at hprod

lemma oracleEst_isL2 {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (oracleEst r T₀ I n) := by
  unfold oracleEst
  exact isL2_add hσ (isL2_const n T₀ hσ _)
    (isL2_smul hσ _ (isL2_finset_sum hσ Finset.univ _ fun t _ => coordLinear_isL2 T₀ _ hσ t))

lemma expect_coordLinear {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t : Fin n) :
    expect T σ (coordLinear (n := n) T₀ V t) = (dStar d : ℝ)⁻¹ * frobInner (T - T₀) V := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have h1d_int : ∀ idx : TensorIdx d,
      IsLebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) := by
    intro idx
    have hm1 : IsLebInt1 (fun x => (x - T idx) * gaussDens (T idx) σ x) := by
      simpa using isLebInt1_pow_mul_gaussDens 1 (T idx) hσ
    have hm0 := isLebInt1_gaussDens (T idx) hσ
    have hcomb := isLebInt1_smul (V idx) (isLebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0))
    refine isLebInt_congr hcomb fun y => ?_; ring
  have h1d_val : ∀ idx : TensorIdx d,
      lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) =
        (T idx - T₀ idx) * V idx := by
    intro idx
    have hm1 : IsLebInt1 (fun x => (x - T idx) * gaussDens (T idx) σ x) := by
      simpa using isLebInt1_pow_mul_gaussDens 1 (T idx) hσ
    have hm0 := isLebInt1_gaussDens (T idx) hσ
    have heq : lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) =
        lebInt1 (fun x => V idx * ((x - T idx) * gaussDens (T idx) σ x +
          (T idx - T₀ idx) * gaussDens (T idx) σ x)) := lebInt_congr fun y => by ring
    rw [heq, lebInt1_smul (V idx) (isLebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0)),
      lebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0),
      lebInt1_smul (T idx - T₀ idx) hm0,
      lebInt1_gauss_mean (T idx) hσ, lebInt1_gaussDens (T idx) hσ]
    ring
  unfold expect
  have hω : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ => coordLinear (n := n) T₀ V t (fun s => (ω s, y s)) * obsDens T σ ω y) =
        (T (ω t) - T₀ (ω t)) * V (ω t) := by
    intro ω
    let g1 : Fin n → ℝ → ℝ := fun s x =>
      if s = t then ((x - T₀ (ω s)) * V (ω s)) * gaussDens (T (ω s)) σ x
      else gaussDens (T (ω s)) σ x
    have hprod_eq : ∀ y : Fin n → ℝ,
        coordLinear (n := n) T₀ V t (fun s => (ω s, y s)) * obsDens T σ ω y =
        ∏ s : Fin n, g1 s (y s) := by
      intro y
      simp only [coordLinear, obsDens]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t)]
      have hrest : ∏ s ∈ Finset.univ.erase t, gaussDens (T (ω s)) σ (y s) =
          ∏ s ∈ Finset.univ.erase t, g1 s (y s) :=
        Finset.prod_congr rfl fun s hs => by simp [g1, (Finset.mem_erase.mp hs).1]
      rw [hrest]; simp only [g1, ↓reduceIte]; ring
    rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
      dsimp only [g1]; split_ifs
      · exact h1d_int (ω s)
      · exact isLebInt1_gaussDens (T (ω s)) hσ]
    rw [Finset.prod_eq_single t]
    · simp only [g1, ↓reduceIte]; exact h1d_val (ω t)
    · intro s _ hst; simp only [g1, hst, ↓reduceIte]; exact lebInt1_gaussDens (T (ω s)) hσ
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hω]
  rw [sum_fun_apply_eq hn t (fun idx => (T idx - T₀ idx) * V idx)]
  have hpow : (dStar d : ℝ) ^ n = (dStar d : ℝ) ^ (n - 1) * (dStar d : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]
  have hp_ne : ((dStar d : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ hdStar_pos.ne'
  simp only [frobInner, Pi.sub_apply]
  field_simp [hp_ne, hdStar_pos.ne']

lemma expect_oracleEst {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T T₀ I : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    expect T σ (oracleEst r T₀ I n) = frobInner T₀ I + frobInner (T - T₀) (projTangent r T₀ I) := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoord_int : ∀ t : Fin n, ∀ ω : Fin n → TensorIdx d,
      IsLebInt (fun y => coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s)) * obsDens T σ ω y) := by
    intro t ω
    have hL2 : IsL2 T σ (coordLinear (n := n) T₀ (projTangent r T₀ I) t) := by
      -- coordLinear T₀ V t = coordLinear T V t + (T - T₀) * V (constant in y)
      have h1 := coordLinear_isL2 T (projTangent r T₀ I) hσ t
      let cfun : Sample d n → ℝ := fun z => (T (z t).1 - T₀ (z t).1) * projTangent r T₀ I (z t).1
      have h2 : IsL2 T σ cfun := by
        let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω s _ =>
          if s = t then (T (ω s) - T₀ (ω s)) * projTangent r T₀ I (ω s) else 1
        have hp := isL2_of_prod_continuous_exp_growth T hσ φ
          (fun _ _ => by dsimp only [φ]; split_ifs <;> exact continuous_const)
          (fun ω s => by
            dsimp only [φ]
            split_ifs
            · exact ⟨|(T (ω s) - T₀ (ω s)) * projTangent r T₀ I (ω s)|, 0, abs_nonneg _, le_rfl,
                fun _ => by simp [realExp_zero]⟩
            · exact ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp [realExp_zero]⟩)
        have heq : (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) = cfun := by
          ext z; rw [Finset.prod_eq_single t]
          · simp [φ, cfun]
          · intro s _ hst; simp [φ, hst]
          · intro ht; exact absurd (Finset.mem_univ t) ht
        rwa [heq] at hp
      have hadd := isL2_add hσ h1 h2
      have heq : (fun z : Sample d n => coordLinear (n := n) T (projTangent r T₀ I) t z + cfun z) =
          coordLinear (n := n) T₀ (projTangent r T₀ I) t := by
        ext z; simp only [coordLinear, cfun]; ring
      rwa [heq] at hadd
    exact isL2_isLebInt hσ hL2 ω
  have hsum_int : ∀ ω, IsLebInt (fun y =>
      (∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s))) * obsDens T σ ω y) := fun ω =>
    isLebInt_congr (isLebInt_finset_sum Finset.univ _ fun t _ => hcoord_int t ω) fun y => (Finset.sum_mul _ _ _).symm
  have hsmul_int : ∀ ω, IsLebInt (fun y =>
      (((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s))) *
      obsDens T σ ω y) := fun ω =>
    isLebInt_congr (isLebInt_smul _ (hsum_int ω)) fun y => (mul_assoc _ _ _).symm
  have hconst_int := isL2_isLebInt hσ (isL2_const n T hσ (frobInner T₀ I))
  unfold oracleEst
  rw [expect_add T σ (f := fun _ => frobInner T₀ I)
      (h := fun z => ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t z)
      hconst_int hsmul_int,
    expect_const n hd T hσ (frobInner T₀ I),
    expect_smul T σ ((dStar d : ℝ) / (n : ℝ))
      (f := fun z => ∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t z) hsum_int,
    expect_finset_sum T σ Finset.univ _ fun t _ => hcoord_int t]
  simp_rw [expect_coordLinear hn hd T T₀ (projTangent r T₀ I) hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdStar_pos.ne', hn_pos.ne']

lemma expect_coordLinear_mul {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t₁ t₂ : Fin n) :
    expect T₀ σ (fun z : Sample d n => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) =
      if t₁ = t₂ then (dStar d : ℝ)⁻¹ * (σ ^ 2 * frobNormSq V) else 0 := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  by_cases ht : t₁ = t₂
  · subst ht
    rw [if_pos rfl]
    have h1d_int : ∀ idx : TensorIdx d,
        IsLebInt1 (fun x => (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) := by
      intro idx
      have h2 := isLebInt1_pow_mul_gaussDens 2 (T₀ idx) hσ
      refine isLebInt_congr (isLebInt1_smul ((V idx) ^ 2) h2) fun y => ?_; ring
    have h1d_val : ∀ idx : TensorIdx d,
        lebInt1 (fun x => (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) =
          σ ^ 2 * (V idx) ^ 2 := by
      intro idx
      have h2 := isLebInt1_pow_mul_gaussDens 2 (T₀ idx) hσ
      have heq : lebInt1 (fun x => (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) =
          lebInt1 (fun x => (V idx) ^ 2 * ((x - T₀ idx) ^ 2 * gaussDens (T₀ idx) σ x)) :=
        lebInt_congr fun y => by ring
      rw [heq, lebInt1_smul ((V idx) ^ 2) h2, lebInt1_gauss_var (T₀ idx) hσ]; ring
    unfold expect
    have hω : ∀ ω : Fin n → TensorIdx d,
        lebInt (fun y : Fin n → ℝ =>
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s))) * obsDens T₀ σ ω y) =
        σ ^ 2 * (V (ω t₁)) ^ 2 := by
      intro ω
      let g1 : Fin n → ℝ → ℝ := fun s x =>
        if s = t₁ then (((x - T₀ (ω s)) * V (ω s)) * ((x - T₀ (ω s)) * V (ω s))) * gaussDens (T₀ (ω s)) σ x
        else gaussDens (T₀ (ω s)) σ x
      have hprod_eq : ∀ y : Fin n → ℝ,
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s))) * obsDens T₀ σ ω y =
          ∏ s : Fin n, g1 s (y s) := by
        intro y
        simp only [coordLinear, obsDens]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t₁)]
        have hrest : ∏ s ∈ Finset.univ.erase t₁, gaussDens (T₀ (ω s)) σ (y s) =
            ∏ s ∈ Finset.univ.erase t₁, g1 s (y s) :=
          Finset.prod_congr rfl fun s hs => by simp [g1, (Finset.mem_erase.mp hs).1]
        rw [hrest]; simp only [g1, ↓reduceIte]; ring
      rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
        dsimp only [g1]; split_ifs
        · exact h1d_int (ω s)
        · exact isLebInt1_gaussDens (T₀ (ω s)) hσ]
      rw [Finset.prod_eq_single t₁]
      · simp only [g1, ↓reduceIte]; exact h1d_val (ω t₁)
      · intro s _ hst; simp only [g1, hst, ↓reduceIte]; exact lebInt1_gaussDens (T₀ (ω s)) hσ
      · intro ht; exact absurd (Finset.mem_univ t₁) ht
    simp_rw [hω]
    rw [sum_fun_apply_eq hn t₁ (fun idx => σ ^ 2 * (V idx) ^ 2), ← Finset.mul_sum]
    have hpow : (dStar d : ℝ) ^ n = (dStar d : ℝ) ^ (n - 1) * (dStar d : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hpow]
    have hp_ne : ((dStar d : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ hdStar_pos.ne'
    have hfn : ∑ idx : TensorIdx d, (V idx) ^ 2 = frobNormSq V := by
      simp only [frobNormSq, frobInner]; exact Finset.sum_congr rfl fun _ _ => sq _
    rw [hfn]
    field_simp [hp_ne, hdStar_pos.ne']
  · rw [if_neg ht]
    have h1d_int : ∀ idx : TensorIdx d,
        IsLebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) := by
      intro idx
      have hm1 : IsLebInt1 (fun x => (x - T₀ idx) * gaussDens (T₀ idx) σ x) := by
        simpa using isLebInt1_pow_mul_gaussDens 1 (T₀ idx) hσ
      refine isLebInt_congr (isLebInt1_smul (V idx) hm1) fun y => ?_; ring
    have h1d_zero : ∀ idx : TensorIdx d,
        lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) = 0 := by
      intro idx
      have hm1 : IsLebInt1 (fun x => (x - T₀ idx) * gaussDens (T₀ idx) σ x) := by
        simpa using isLebInt1_pow_mul_gaussDens 1 (T₀ idx) hσ
      have heq : lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) =
          lebInt1 (fun x => V idx * ((x - T₀ idx) * gaussDens (T₀ idx) σ x)) :=
        lebInt_congr fun y => by ring
      rw [heq, lebInt1_smul (V idx) hm1, lebInt1_gauss_mean (T₀ idx) hσ, mul_zero]
    unfold expect
    have hω : ∀ ω : Fin n → TensorIdx d,
        lebInt (fun y : Fin n → ℝ =>
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y) = 0 := by
      intro ω
      let g1 : Fin n → ℝ → ℝ := fun s x =>
        if s = t₁ ∨ s = t₂ then ((x - T₀ (ω s)) * V (ω s)) * gaussDens (T₀ (ω s)) σ x
        else gaussDens (T₀ (ω s)) σ x
      have hprod_eq : ∀ y : Fin n → ℝ,
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y =
          ∏ s : Fin n, g1 s (y s) := by
        intro y
        simp only [coordLinear, obsDens]
        have hmem2 : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨Ne.symm ht, Finset.mem_univ t₂⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase (Finset.univ.erase t₁) _ hmem2,
          ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun s => g1 s (y s)) hmem2]
        have hrest : ∏ s ∈ (Finset.univ.erase t₁).erase t₂, gaussDens (T₀ (ω s)) σ (y s) =
            ∏ s ∈ (Finset.univ.erase t₁).erase t₂, g1 s (y s) :=
          Finset.prod_congr rfl fun s hs => by
            have hs2 := (Finset.mem_erase.mp hs).1
            have hs1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            simp [g1, hs1, hs2]
        rw [hrest]; simp only [g1, true_or, or_true, ↓reduceIte]; ring
      rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
        dsimp only [g1]; split_ifs
        · exact h1d_int (ω s)
        · exact isLebInt1_gaussDens (T₀ (ω s)) hσ]
      refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
      simp only [g1, true_or, ↓reduceIte]; exact h1d_zero (ω t₁)
    simp_rw [hω, Finset.sum_const_zero, mul_zero]

/-- **Exact Sharpness / Attainment of Part I:**
The explicit locally unbiased affine estimator `oracleEst r T₀ I n` is `L²(P_{T₀})`, locally unbiased
at `T₀`, and attains the exact nonasymptotic Part I CRLB with equality:
`Var_{T₀}(oracleEst) = (σ² d* / n) ‖P_{T₀}(I)‖_F²`. -/
theorem firstOrder_crlb_attained {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (oracleEst r T₀ I n) ∧
    expect T₀ σ (oracleEst r T₀ I n) = frobInner T₀ I ∧
    IsLocallyUnbiased r T₀ I n σ (oracleEst r T₀ I n) ∧
    var T₀ σ (oracleEst r T₀ I n) = (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨oracleEst_isL2 r T₀ I n hσ,
    by rw [expect_oracleEst r hn hd T₀ T₀ I hσ, sub_self, frobInner_zero_left, add_zero], ?_, ?_⟩
  · -- Local unbiasedness
    intro γ hγ
    have hE_eq : (fun s => expect (γ s) σ (oracleEst r T₀ I n)) =
        (fun s => frobInner T₀ I + frobInner (γ s - T₀) (projTangent r T₀ I)) := by
      ext s; exact expect_oracleEst r hn hd (γ s) T₀ I hσ
    rw [hE_eq]
    have hdγ : HasDerivAt γ (deriv γ 0) 0 :=
      (hγ.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt
    have hV_mem : deriv γ 0 ∈ tangentSpace r T₀ := by
      rw [mem_tangentSpace_iff_geometric hm0 hr1 hT₀]
      exact ⟨γ, hγ, hdγ⟩
    have hproj_eq : frobInner (deriv γ 0) (projTangent r T₀ I) = frobInner (deriv γ 0) I := by
      have horth := projSubspace_orth (tangentSpace r T₀) I hV_mem
      rw [frobInner_sub_left] at horth
      change frobInner I (deriv γ 0) - frobInner (projTangent r T₀ I) (deriv γ 0) = 0 at horth
      rw [frobInner_comm (deriv γ 0) (projTangent r T₀ I), frobInner_comm (deriv γ 0) I]
      linarith
    have hlin : HasDerivAt (fun s => frobInner (γ s - T₀) (projTangent r T₀ I))
        (frobInner (deriv γ 0) (projTangent r T₀ I)) 0 := by
      have hcoord : ∀ idx : TensorIdx d,
          HasDerivAt (fun s => (γ s idx - T₀ idx) * projTangent r T₀ I idx)
            (deriv γ 0 idx * projTangent r T₀ I idx) 0 := by
        intro idx
        have h1 : HasDerivAt (fun s => γ s idx - T₀ idx) (deriv γ 0 idx) 0 := by
          simpa using hasDerivAt_sub' ((hasDerivAt_pi'.mp hdγ) idx) (hasDerivAt_const (0 : ℝ) (T₀ idx))
        simpa using hasDerivAt_mul' h1 (hasDerivAt_const (0 : ℝ) (projTangent r T₀ I idx))
      simpa [frobInner] using hasDerivAt_finset_sum' Finset.univ fun idx _ => hcoord idx
    rw [← hproj_eq]
    simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (frobInner T₀ I)) hlin
  · -- Exact variance
    set V := projTangent r T₀ I
    have hmean0 : expect T₀ σ (oracleEst r T₀ I n) = frobInner T₀ I := by
      rw [expect_oracleEst r hn hd T₀ T₀ I hσ, sub_self, frobInner_zero_left, add_zero]
    have hpair_int := fun t₁ t₂ : Fin n =>
      isL2_isLebInt_mul hσ (coordLinear_isL2 (n := n) T₀ V hσ t₁) (coordLinear_isL2 (n := n) T₀ V hσ t₂)
    have hinner_int := fun (t₁ : Fin n) (ω : Fin n → TensorIdx d) =>
      isLebInt_congr (isLebInt_finset_sum Finset.univ
        (fun t₂ y => coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
          coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s)) * obsDens T₀ σ ω y)
        fun t₂ _ => hpair_int t₁ t₂ ω)
        fun y => (Finset.sum_mul _ _ _).symm
    have houter_int := fun (ω : Fin n → TensorIdx d) =>
      isLebInt_congr (isLebInt_finset_sum Finset.univ
        (fun t₁ y => (∑ t₂ : Fin n, coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
          coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y)
        fun t₁ _ => hinner_int t₁ ω)
        fun y => (Finset.sum_mul _ _ _).symm
    calc var T₀ σ (oracleEst r T₀ I n)
        = expect T₀ σ (fun z => ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) := by
          unfold var
          refine expect_congr T₀ σ fun z => ?_
          rw [hmean0]
          dsimp only [oracleEst]
          have hsub : frobInner T₀ I + ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear T₀ V t z - frobInner T₀ I =
              ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear T₀ V t z := by ring
          rw [hsub, mul_pow, sq (∑ t : Fin n, coordLinear T₀ V t z), Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum _ _ _
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            expect T₀ σ (fun z => ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) :=
          expect_smul T₀ σ _
            (f := fun z => ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) houter_int
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, expect T₀ σ (fun z => ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) := by
          rw [expect_finset_sum T₀ σ Finset.univ
            (fun t₁ z => ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z)
            fun t₁ _ => hinner_int t₁]
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ∑ t₂ : Fin n, expect T₀ σ (fun z => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) := by
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => ?_
          exact expect_finset_sum T₀ σ Finset.univ
            (fun t₂ z => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z)
            fun t₂ _ => hpair_int t₁ t₂
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ((dStar d : ℝ)⁻¹ * (σ ^ 2 * frobNormSq V)) := by
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => ?_
          simp_rw [expect_coordLinear_mul hn hd T₀ V hσ]
          rw [Finset.sum_ite_eq Finset.univ t₁]
          simp
      _ = (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hdStar_pos.ne', hn_pos.ne']

/-! ### `ℤ/2 × ℤ/2` Parity-Jet Algebra, Corrected Polynomial Surface, and Part II Curvature-Tightened Bhattacharyya CRLB -/

/-- Sign encoding of `Bool`: `true ↦ +1`, `false ↦ -1`. -/
def bSgn (b : Bool) : ℝ := if b then 1 else -1

lemma sum_bSgn : ∑ b : Bool, bSgn b = 0 := by simp [bSgn]

lemma sum_bSgn_sq : ∑ b : Bool, bSgn b ^ 2 = 2 := by simp [bSgn]

/-- The four `ℤ/2 × ℤ/2` parity averages of a 2-variable function `f : ℝ → ℝ → ℝ` at step `h`. -/
noncomputable def p00 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h + f h (-h) + f (-h) h + f (-h) (-h)) / 4
noncomputable def p10 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h + f h (-h) - f (-h) h - f (-h) (-h)) / 4
noncomputable def p01 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h - f h (-h) + f (-h) h - f (-h) (-h)) / 4
noncomputable def p11 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h - f h (-h) - f (-h) h + f (-h) (-h)) / 4

lemma parity_reconstruct (f : ℝ → ℝ → ℝ) (h : ℝ) (b₁ b₂ : Bool) :
    f (bSgn b₁ * h) (bSgn b₂ * h) =
      p00 f h + bSgn b₁ * p10 f h + bSgn b₂ * p01 f h + (bSgn b₁ * bSgn b₂) * p11 f h := by
  cases b₁ <;> cases b₂ <;> simp [bSgn, p00, p10, p01, p11] <;> ring

lemma p00_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p00 (fun s t => f s t * g s t) h =
      p00 f h * p00 g h + p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h := by
  unfold p00 p10 p01 p11; ring

lemma p10_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p10 (fun s t => f s t * g s t) h =
      p00 f h * p10 g h + p10 f h * p00 g h + p01 f h * p11 g h + p11 f h * p01 g h := by
  unfold p00 p10 p01 p11; ring

lemma p01_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p01 (fun s t => f s t * g s t) h =
      p00 f h * p01 g h + p01 f h * p00 g h + p10 f h * p11 g h + p11 f h * p10 g h := by
  unfold p00 p10 p01 p11; ring

lemma p11_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p11 (fun s t => f s t * g s t) h =
      p00 f h * p11 g h + p11 f h * p00 g h + p10 f h * p01 g h + p01 f h * p10 g h := by
  unfold p00 p10 p01 p11; ring

/-- Exact parity-jet predicate for a 2-parameter function `f(s, t)` around `(0, 0)`. -/
def HasParityJet (f : ℝ → ℝ → ℝ) (c₀ c₁₀ c₀₁ c₁₁ : ℝ) : Prop :=
  ∃ M ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
    |p00 f h - c₀| ≤ M * h ^ 2 ∧
    |p10 f h - h * c₁₀| ≤ M * |h| ^ 3 ∧
    |p01 f h - h * c₀₁| ≤ M * |h| ^ 3 ∧
    |p11 f h - h ^ 2 * c₁₁| ≤ M * h ^ 4

lemma hasParityJet_affine_bilinear (a b c e : ℝ) :
    HasParityJet (fun s t => a + s * b + t * c + s * t * e) a b c e := by
  refine ⟨0, le_rfl, fun h _ => ?_⟩
  have h00 : p00 (fun s t => a + s * b + t * c + s * t * e) h - a = 0 := by unfold p00; ring
  have h10 : p10 (fun s t => a + s * b + t * c + s * t * e) h - h * b = 0 := by unfold p10; ring
  have h01 : p01 (fun s t => a + s * b + t * c + s * t * e) h - h * c = 0 := by unfold p01; ring
  have h11 : p11 (fun s t => a + s * b + t * c + s * t * e) h - h ^ 2 * e = 0 := by unfold p11; ring
  rw [h00, h10, h01, h11]; simp

lemma hasParityJet_add {f g : ℝ → ℝ → ℝ} {a₀ a₁₀ a₀₁ a₁₁ b₀ b₁₀ b₀₁ b₁₁ : ℝ}
    (hf : HasParityJet f a₀ a₁₀ a₀₁ a₁₁) (hg : HasParityJet g b₀ b₁₀ b₀₁ b₁₁) :
    HasParityJet (fun s t => f s t + g s t) (a₀ + b₀) (a₁₀ + b₁₀) (a₀₁ + b₀₁) (a₁₁ + b₁₁) := by
  rcases hf with ⟨Mf, hMf, hfb⟩
  rcases hg with ⟨Mg, hMg, hgb⟩
  refine ⟨Mf + Mg, by linarith, fun h hh => ?_⟩
  rcases hfb h hh with ⟨hf00, hf10, hf01, hf11⟩
  rcases hgb h hh with ⟨hg00, hg10, hg01, hg11⟩
  have h00 : p00 (fun s t => f s t + g s t) h - (a₀ + b₀) = (p00 f h - a₀) + (p00 g h - b₀) := by
    unfold p00; ring
  have h10 : p10 (fun s t => f s t + g s t) h - h * (a₁₀ + b₁₀) =
      (p10 f h - h * a₁₀) + (p10 g h - h * b₁₀) := by unfold p10; ring
  have h01 : p01 (fun s t => f s t + g s t) h - h * (a₀₁ + b₀₁) =
      (p01 f h - h * a₀₁) + (p01 g h - h * b₀₁) := by unfold p01; ring
  have h11 : p11 (fun s t => f s t + g s t) h - h ^ 2 * (a₁₁ + b₁₁) =
      (p11 f h - h ^ 2 * a₁₁) + (p11 g h - h ^ 2 * b₁₁) := by unfold p11; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]
    calc |(p00 f h - a₀) + (p00 g h - b₀)|
        ≤ |p00 f h - a₀| + |p00 g h - b₀| := abs_add_le _ _
      _ ≤ (Mf + Mg) * h ^ 2 := by linarith
  · rw [h10]
    calc |(p10 f h - h * a₁₀) + (p10 g h - h * b₁₀)|
        ≤ |p10 f h - h * a₁₀| + |p10 g h - h * b₁₀| := abs_add_le _ _
      _ ≤ (Mf + Mg) * |h| ^ 3 := by linarith
  · rw [h01]
    calc |(p01 f h - h * a₀₁) + (p01 g h - h * b₀₁)|
        ≤ |p01 f h - h * a₀₁| + |p01 g h - h * b₀₁| := abs_add_le _ _
      _ ≤ (Mf + Mg) * |h| ^ 3 := by linarith
  · rw [h11]
    calc |(p11 f h - h ^ 2 * a₁₁) + (p11 g h - h ^ 2 * b₁₁)|
        ≤ |p11 f h - h ^ 2 * a₁₁| + |p11 g h - h ^ 2 * b₁₁| := abs_add_le _ _
      _ ≤ (Mf + Mg) * h ^ 4 := by linarith

lemma hasParityJet_mul {f g : ℝ → ℝ → ℝ} {a₀ a₁₀ a₀₁ a₁₁ b₀ b₁₀ b₀₁ b₁₁ : ℝ}
    (hf : HasParityJet f a₀ a₁₀ a₀₁ a₁₁) (hg : HasParityJet g b₀ b₁₀ b₀₁ b₁₁) :
    HasParityJet (fun s t => f s t * g s t)
      (a₀ * b₀)
      (a₀ * b₁₀ + a₁₀ * b₀)
      (a₀ * b₀₁ + a₀₁ * b₀)
      (a₀ * b₁₁ + a₁₁ * b₀ + a₁₀ * b₀₁ + a₀₁ * b₁₀) := by
  rcases hf with ⟨Mf, hMf, hfb⟩
  rcases hg with ⟨Mg, hMg, hgb⟩
  let A0 := |a₀| + Mf
  let A10 := |a₁₀| + Mf
  let A01 := |a₀₁| + Mf
  let A11 := |a₁₁| + Mf
  let B0 := |b₀| + Mg
  let B10 := |b₁₀| + Mg
  let B01 := |b₀₁| + Mg
  let B11 := |b₁₁| + Mg
  let M1 : ℝ := Mf * B0 + |a₀| * Mg + A10 * B10 + A01 * B01 + A11 * B11
  let M2 : ℝ := Mf * B10 + |a₀| * Mg + Mf * B0 + |a₁₀| * Mg + A01 * B11 + A11 * B01
  let M3 : ℝ := Mf * B01 + |a₀| * Mg + Mf * B0 + |a₀₁| * Mg + A10 * B11 + A11 * B10
  let M4 : ℝ := Mf * B11 + |a₀| * Mg + Mf * B0 + |a₁₁| * Mg + Mf * B01 + |a₁₀| * Mg + Mf * B10 + |a₀₁| * Mg
  let M : ℝ := M1 + M2 + M3 + M4
  have hM1_nn : 0 ≤ M1 := by positivity
  have hM2_nn : 0 ≤ M2 := by positivity
  have hM3_nn : 0 ≤ M3 := by positivity
  have hM4_nn : 0 ≤ M4 := by positivity
  have hM_nn : 0 ≤ M := by dsimp only [M]; linarith
  refine ⟨M, hM_nn, fun h hh => ?_⟩
  rcases hfb h hh with ⟨hf00, hf10, hf01, hf11⟩
  rcases hgb h hh with ⟨hg00, hg10, hg01, hg11⟩
  have hh_nn : 0 ≤ |h| := abs_nonneg h
  have hh2_le1 : h ^ 2 ≤ 1 := by
    have h1 : |h| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hh_nn hh 2
    simpa [sq_abs] using h1
  have hh2_eq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
  have hh4_eq : h ^ 4 = |h| ^ 4 := by
    have : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [this, hh2_eq]; ring
  have hpow3_le1 : |h| ^ 3 ≤ |h| := by
    calc |h| ^ 3 = |h| * h ^ 2 := by rw [hh2_eq]; ring
      _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left hh2_le1 hh_nn
      _ = |h| := mul_one _
  have hpow4_le2 : h ^ 4 ≤ h ^ 2 := by
    calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
      _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh2_le1 (sq_nonneg h)
      _ = h ^ 2 := mul_one _
  have hA0_b : |p00 f h| ≤ A0 := by
    have htri := abs_add_le (p00 f h - a₀) a₀
    rw [sub_add_cancel] at htri
    calc |p00 f h| ≤ Mf * h ^ 2 + |a₀| := by linarith
      _ ≤ Mf * 1 + |a₀| := add_le_add (mul_le_mul_of_nonneg_left hh2_le1 hMf) le_rfl
      _ = A0 := by dsimp only [A0]; ring
  have hB0_b : |p00 g h| ≤ B0 := by
    have htri := abs_add_le (p00 g h - b₀) b₀
    rw [sub_add_cancel] at htri
    calc |p00 g h| ≤ Mg * h ^ 2 + |b₀| := by linarith
      _ ≤ Mg * 1 + |b₀| := add_le_add (mul_le_mul_of_nonneg_left hh2_le1 hMg) le_rfl
      _ = B0 := by dsimp only [B0]; ring
  have hA10_b : |p10 f h| ≤ A10 * |h| := by
    have htri := abs_add_le (p10 f h - h * a₁₀) (h * a₁₀)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p10 f h| ≤ Mf * |h| ^ 3 + |h| * |a₁₀| := by linarith
      _ ≤ Mf * |h| + |h| * |a₁₀| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMf) le_rfl
      _ = A10 * |h| := by dsimp only [A10]; ring
  have hB10_b : |p10 g h| ≤ B10 * |h| := by
    have htri := abs_add_le (p10 g h - h * b₁₀) (h * b₁₀)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p10 g h| ≤ Mg * |h| ^ 3 + |h| * |b₁₀| := by linarith
      _ ≤ Mg * |h| + |h| * |b₁₀| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMg) le_rfl
      _ = B10 * |h| := by dsimp only [B10]; ring
  have hA01_b : |p01 f h| ≤ A01 * |h| := by
    have htri := abs_add_le (p01 f h - h * a₀₁) (h * a₀₁)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p01 f h| ≤ Mf * |h| ^ 3 + |h| * |a₀₁| := by linarith
      _ ≤ Mf * |h| + |h| * |a₀₁| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMf) le_rfl
      _ = A01 * |h| := by dsimp only [A01]; ring
  have hB01_b : |p01 g h| ≤ B01 * |h| := by
    have htri := abs_add_le (p01 g h - h * b₀₁) (h * b₀₁)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p01 g h| ≤ Mg * |h| ^ 3 + |h| * |b₀₁| := by linarith
      _ ≤ Mg * |h| + |h| * |b₀₁| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMg) le_rfl
      _ = B01 * |h| := by dsimp only [B01]; ring
  have hA11_b : |p11 f h| ≤ A11 * h ^ 2 := by
    have htri := abs_add_le (p11 f h - h ^ 2 * a₁₁) (h ^ 2 * a₁₁)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at htri
    calc |p11 f h| ≤ Mf * h ^ 4 + h ^ 2 * |a₁₁| := by linarith
      _ ≤ Mf * h ^ 2 + h ^ 2 * |a₁₁| := add_le_add (mul_le_mul_of_nonneg_left hpow4_le2 hMf) le_rfl
      _ = A11 * h ^ 2 := by dsimp only [A11]; ring
  have hB11_b : |p11 g h| ≤ B11 * h ^ 2 := by
    have htri := abs_add_le (p11 g h - h ^ 2 * b₁₁) (h ^ 2 * b₁₁)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at htri
    calc |p11 g h| ≤ Mg * h ^ 4 + h ^ 2 * |b₁₁| := by linarith
      _ ≤ Mg * h ^ 2 + h ^ 2 * |b₁₁| := add_le_add (mul_le_mul_of_nonneg_left hpow4_le2 hMg) le_rfl
      _ = B11 * h ^ 2 := by dsimp only [B11]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- p00
    rw [p00_mul]
    have hsplit : p00 f h * p00 g h + p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h - a₀ * b₀ =
        (p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) +
        p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p00 g h| ≤ Mf * B0 * h ^ 2 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p00 g h| ≤ (Mf * h ^ 2) * B0 :=
            mul_le_mul hf00 hB0_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B0 * h ^ 2 := by ring
    have ht2 : |a₀ * (p00 g h - b₀)| ≤ |a₀| * Mg * h ^ 2 := by
      rw [abs_mul]
      calc |a₀| * |p00 g h - b₀| ≤ |a₀| * (Mg * h ^ 2) := mul_le_mul_of_nonneg_left hg00 (abs_nonneg a₀)
        _ = |a₀| * Mg * h ^ 2 := by ring
    have ht3 : |p10 f h * p10 g h| ≤ A10 * B10 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA10_b hB10_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
      calc |p10 f h| * |p10 g h| ≤ (A10 * |h|) * (B10 * |h|) := this
        _ = A10 * B10 * h ^ 2 := by rw [hh2_eq]; ring
    have ht4 : |p01 f h * p01 g h| ≤ A01 * B01 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA01_b hB01_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
      calc |p01 f h| * |p01 g h| ≤ (A01 * |h|) * (B01 * |h|) := this
        _ = A01 * B01 * h ^ 2 := by rw [hh2_eq]; ring
    have ht5 : |p11 f h * p11 g h| ≤ A11 * B11 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA11_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
      calc |p11 f h| * |p11 g h| ≤ (A11 * h ^ 2) * (B11 * h ^ 2) := this
        _ = A11 * B11 * h ^ 4 := by ring
        _ ≤ A11 * B11 * h ^ 2 := mul_le_mul_of_nonneg_left hpow4_le2 (by positivity)
    have htri : |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) +
        p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h| ≤
        |(p00 f h - a₀) * p00 g h| + |a₀ * (p00 g h - b₀)| +
        |p10 f h * p10 g h| + |p01 f h * p01 g h| + |p11 f h * p11 g h| := by
      calc _ ≤ |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) + p10 f h * p10 g h + p01 f h * p01 g h| +
              |p11 f h * p11 g h| := abs_add_le _ _
        _ ≤ |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) + p10 f h * p10 g h| +
              |p01 f h * p01 g h| + |p11 f h * p11 g h| := by linarith [abs_add_le ((p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) + p10 f h * p10 g h) (p01 f h * p01 g h)]
        _ ≤ |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀)| + |p10 f h * p10 g h| +
              |p01 f h * p01 g h| + |p11 f h * p11 g h| := by linarith [abs_add_le ((p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀)) (p10 f h * p10 g h)]
        _ ≤ _ := by linarith [abs_add_le ((p00 f h - a₀) * p00 g h) (a₀ * (p00 g h - b₀))]
    have hM1 : Mf * B0 + |a₀| * Mg + A10 * B10 + A01 * B01 + A11 * B11 ≤ M := by
      change M1 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM1 (sq_nonneg h)
    linarith
  · -- p10
    rw [p10_mul]
    have hsplit : p00 f h * p10 g h + p10 f h * p00 g h + p01 f h * p11 g h + p11 f h * p01 g h -
        h * (a₀ * b₁₀ + a₁₀ * b₀) =
        (p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
        (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) +
        p01 f h * p11 g h + p11 f h * p01 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p10 g h| ≤ Mf * B10 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p10 g h| ≤ (Mf * h ^ 2) * (B10 * |h|) :=
            mul_le_mul hf00 hB10_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B10 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht2 : |a₀ * (p10 g h - h * b₁₀)| ≤ |a₀| * Mg * |h| ^ 3 := by
      rw [abs_mul]
      calc |a₀| * |p10 g h - h * b₁₀| ≤ |a₀| * (Mg * |h| ^ 3) := mul_le_mul_of_nonneg_left hg10 (abs_nonneg a₀)
        _ = |a₀| * Mg * |h| ^ 3 := by ring
    have ht3 : |(p10 f h - h * a₁₀) * p00 g h| ≤ Mf * B0 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p10 f h - h * a₁₀| * |p00 g h| ≤ (Mf * |h| ^ 3) * B0 :=
            mul_le_mul hf10 hB0_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B0 * |h| ^ 3 := by ring
    have ht4 : |(h * a₁₀) * (p00 g h - b₀)| ≤ |a₁₀| * Mg * |h| ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₁₀| * |p00 g h - b₀| ≤ (|h| * |a₁₀|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₁₀| * Mg * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht5 : |p01 f h * p11 g h| ≤ A01 * B11 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p01 f h| * |p11 g h| ≤ (A01 * |h|) * (B11 * h ^ 2) :=
            mul_le_mul hA01_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
        _ = A01 * B11 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht6 : |p11 f h * p01 g h| ≤ A11 * B01 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p11 f h| * |p01 g h| ≤ (A11 * h ^ 2) * (B01 * |h|) :=
            mul_le_mul hA11_b hB01_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
        _ = A11 * B01 * |h| ^ 3 := by rw [hh2_eq]; ring
    have htri : |(p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
        (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) +
        p01 f h * p11 g h + p11 f h * p01 g h| ≤
        |(p00 f h - a₀) * p10 g h| + |a₀ * (p10 g h - h * b₁₀)| +
        |(p10 f h - h * a₁₀) * p00 g h| + |(h * a₁₀) * (p00 g h - b₀)| +
        |p01 f h * p11 g h| + |p11 f h * p01 g h| := by
      linarith [abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) + (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) + p01 f h * p11 g h) (p11 f h * p01 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) + (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀)) (p01 f h * p11 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) + (p10 f h - h * a₁₀) * p00 g h) ((h * a₁₀) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀)) ((p10 f h - h * a₁₀) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h) (a₀ * (p10 g h - h * b₁₀))]
    have hM2 : Mf * B10 + |a₀| * Mg + Mf * B0 + |a₁₀| * Mg + A01 * B11 + A11 * B01 ≤ M := by
      change M2 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM2 (pow_nonneg hh_nn 3)
    linarith
  · -- p01
    rw [p01_mul]
    have hsplit : p00 f h * p01 g h + p01 f h * p00 g h + p10 f h * p11 g h + p11 f h * p10 g h -
        h * (a₀ * b₀₁ + a₀₁ * b₀) =
        (p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) +
        p10 f h * p11 g h + p11 f h * p10 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p01 g h| ≤ Mf * B01 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p01 g h| ≤ (Mf * h ^ 2) * (B01 * |h|) :=
            mul_le_mul hf00 hB01_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B01 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht2 : |a₀ * (p01 g h - h * b₀₁)| ≤ |a₀| * Mg * |h| ^ 3 := by
      rw [abs_mul]
      calc |a₀| * |p01 g h - h * b₀₁| ≤ |a₀| * (Mg * |h| ^ 3) := mul_le_mul_of_nonneg_left hg01 (abs_nonneg a₀)
        _ = |a₀| * Mg * |h| ^ 3 := by ring
    have ht3 : |(p01 f h - h * a₀₁) * p00 g h| ≤ Mf * B0 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p01 f h - h * a₀₁| * |p00 g h| ≤ (Mf * |h| ^ 3) * B0 :=
            mul_le_mul hf01 hB0_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B0 * |h| ^ 3 := by ring
    have ht4 : |(h * a₀₁) * (p00 g h - b₀)| ≤ |a₀₁| * Mg * |h| ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₀₁| * |p00 g h - b₀| ≤ (|h| * |a₀₁|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₀₁| * Mg * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht5 : |p10 f h * p11 g h| ≤ A10 * B11 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p10 f h| * |p11 g h| ≤ (A10 * |h|) * (B11 * h ^ 2) :=
            mul_le_mul hA10_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
        _ = A10 * B11 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht6 : |p11 f h * p10 g h| ≤ A11 * B10 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p11 f h| * |p10 g h| ≤ (A11 * h ^ 2) * (B10 * |h|) :=
            mul_le_mul hA11_b hB10_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
        _ = A11 * B10 * |h| ^ 3 := by rw [hh2_eq]; ring
    have htri : |(p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) +
        p10 f h * p11 g h + p11 f h * p10 g h| ≤
        |(p00 f h - a₀) * p01 g h| + |a₀ * (p01 g h - h * b₀₁)| +
        |(p01 f h - h * a₀₁) * p00 g h| + |(h * a₀₁) * (p00 g h - b₀)| +
        |p10 f h * p11 g h| + |p11 f h * p10 g h| := by
      linarith [abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) + (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) + p10 f h * p11 g h) (p11 f h * p10 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) + (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀)) (p10 f h * p11 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) + (p01 f h - h * a₀₁) * p00 g h) ((h * a₀₁) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁)) ((p01 f h - h * a₀₁) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h) (a₀ * (p01 g h - h * b₀₁))]
    have hM3 : Mf * B01 + |a₀| * Mg + Mf * B0 + |a₀₁| * Mg + A10 * B11 + A11 * B10 ≤ M := by
      change M3 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM3 (pow_nonneg hh_nn 3)
    linarith
  · -- p11
    rw [p11_mul]
    have hsplit : p00 f h * p11 g h + p11 f h * p00 g h + p10 f h * p01 g h + p01 f h * p10 g h -
        h ^ 2 * (a₀ * b₁₁ + a₁₁ * b₀ + a₁₀ * b₀₁ + a₀₁ * b₁₀) =
        (p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
        (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
        (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p10 g h + (h * a₀₁) * (p10 g h - h * b₁₀) := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p11 g h| ≤ Mf * B11 * h ^ 4 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p11 g h| ≤ (Mf * h ^ 2) * (B11 * h ^ 2) :=
            mul_le_mul hf00 hB11_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B11 * h ^ 4 := by ring
    have ht2 : |a₀ * (p11 g h - h ^ 2 * b₁₁)| ≤ |a₀| * Mg * h ^ 4 := by
      rw [abs_mul]
      calc |a₀| * |p11 g h - h ^ 2 * b₁₁| ≤ |a₀| * (Mg * h ^ 4) := mul_le_mul_of_nonneg_left hg11 (abs_nonneg a₀)
        _ = |a₀| * Mg * h ^ 4 := by ring
    have ht3 : |(p11 f h - h ^ 2 * a₁₁) * p00 g h| ≤ Mf * B0 * h ^ 4 := by
      rw [abs_mul]
      calc |p11 f h - h ^ 2 * a₁₁| * |p00 g h| ≤ (Mf * h ^ 4) * B0 :=
            mul_le_mul hf11 hB0_b (abs_nonneg _) (mul_nonneg hMf (by positivity))
        _ = Mf * B0 * h ^ 4 := by ring
    have ht4 : |(h ^ 2 * a₁₁) * (p00 g h - b₀)| ≤ |a₁₁| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      calc h ^ 2 * |a₁₁| * |p00 g h - b₀| ≤ (h ^ 2 * |a₁₁|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg (sq_nonneg h) (abs_nonneg _))
        _ = |a₁₁| * Mg * h ^ 4 := by ring
    have ht5 : |(p10 f h - h * a₁₀) * p01 g h| ≤ Mf * B01 * h ^ 4 := by
      rw [abs_mul]
      calc |p10 f h - h * a₁₀| * |p01 g h| ≤ (Mf * |h| ^ 3) * (B01 * |h|) :=
            mul_le_mul hf10 hB01_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B01 * h ^ 4 := by rw [hh4_eq]; ring
    have ht6 : |(h * a₁₀) * (p01 g h - h * b₀₁)| ≤ |a₁₀| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₁₀| * |p01 g h - h * b₀₁| ≤ (|h| * |a₁₀|) * (Mg * |h| ^ 3) :=
            mul_le_mul_of_nonneg_left hg01 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₁₀| * Mg * h ^ 4 := by rw [hh4_eq]; ring
    have ht7 : |(p01 f h - h * a₀₁) * p10 g h| ≤ Mf * B10 * h ^ 4 := by
      rw [abs_mul]
      calc |p01 f h - h * a₀₁| * |p10 g h| ≤ (Mf * |h| ^ 3) * (B10 * |h|) :=
            mul_le_mul hf01 hB10_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B10 * h ^ 4 := by rw [hh4_eq]; ring
    have ht8 : |(h * a₀₁) * (p10 g h - h * b₁₀)| ≤ |a₀₁| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₀₁| * |p10 g h - h * b₁₀| ≤ (|h| * |a₀₁|) * (Mg * |h| ^ 3) :=
            mul_le_mul_of_nonneg_left hg10 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₀₁| * Mg * h ^ 4 := by rw [hh4_eq]; ring
    have htri : |(p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
        (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
        (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p10 g h + (h * a₀₁) * (p10 g h - h * b₁₀)| ≤
        |(p00 f h - a₀) * p11 g h| + |a₀ * (p11 g h - h ^ 2 * b₁₁)| +
        |(p11 f h - h ^ 2 * a₁₁) * p00 g h| + |(h ^ 2 * a₁₁) * (p00 g h - b₀)| +
        |(p10 f h - h * a₁₀) * p01 g h| + |(h * a₁₀) * (p01 g h - h * b₀₁)| +
        |(p01 f h - h * a₀₁) * p10 g h| + |(h * a₀₁) * (p10 g h - h * b₁₀)| := by
      linarith [
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) + (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) + (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) + (p01 f h - h * a₀₁) * p10 g h) ((h * a₀₁) * (p10 g h - h * b₁₀)),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) + (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) + (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁)) ((p01 f h - h * a₀₁) * p10 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) + (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) + (p10 f h - h * a₁₀) * p01 g h) ((h * a₁₀) * (p01 g h - h * b₀₁)),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) + (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀)) ((p10 f h - h * a₁₀) * p01 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) + (p11 f h - h ^ 2 * a₁₁) * p00 g h) ((h ^ 2 * a₁₁) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁)) ((p11 f h - h ^ 2 * a₁₁) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h) (a₀ * (p11 g h - h ^ 2 * b₁₁))]
    have hM4 : Mf * B11 + |a₀| * Mg + Mf * B0 + |a₁₁| * Mg + Mf * B01 + |a₁₀| * Mg + Mf * B10 + |a₀₁| * Mg ≤ M := by
      change M4 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM4 (by positivity : 0 ≤ h ^ 4)
    linarith

lemma hasParityJet_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (a b c e : ι → ℝ)
    (hf : ∀ i ∈ s, HasParityJet (f i) (a i) (b i) (c i) (e i)) :
    HasParityJet (fun x y => ∑ i ∈ s, f i x y)
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasParityJet_affine_bilinear 0 0 0 0
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact hasParityJet_add (hf x (Finset.mem_insert_self x s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasParityJet_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (a b c e : ι → ℝ)
    (hf : ∀ i ∈ s, HasParityJet (f i) (a i) (b i) (c i) (e i)) :
    HasParityJet (fun x y => ∏ i ∈ s, f i x y)
      (∏ i ∈ s, a i)
      (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j)
      (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j)
      ((∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasParityJet_affine_bilinear 1 0 0 0
  | insert x s hx ih =>
      have hmul := hasParityJet_mul (hf x (Finset.mem_insert_self x s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq_f : (fun u v => ∏ i ∈ insert x s, f i u v) = (fun u v => f x u v * ∏ i ∈ s, f i u v) := by
        ext u v; exact Finset.prod_insert hx
      have heq_0 : ∏ i ∈ insert x s, a i = a x * ∏ i ∈ s, a i := Finset.prod_insert hx
      have herase_ne : ∀ i ∈ s, (insert x s).erase i = insert x (s.erase i) := fun i hi => by
        ext k; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hki, rfl | hk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hki, hk⟩
        · rintro (rfl | ⟨hki, hk⟩)
          · exact ⟨fun h => hx (h ▸ hi), Or.inl rfl⟩
          · exact ⟨hki, Or.inr hk⟩
      have hprod_erase : ∀ i ∈ s, ∏ j ∈ (insert x s).erase i, a j = a x * ∏ j ∈ s.erase i, a j := by
        intro i hi
        rw [herase_ne i hi, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      have heq_10 : ∑ i ∈ insert x s, b i * ∏ j ∈ (insert x s).erase i, a j =
          a x * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) + b x * ∏ i ∈ s, a i := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
      have heq_01 : ∑ i ∈ insert x s, c i * ∏ j ∈ (insert x s).erase i, a j =
          a x * (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j) + c x * ∏ i ∈ s, a i := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
      have heq_11 : (∑ i ∈ insert x s, e i * ∏ j ∈ (insert x s).erase i, a j) +
          ∑ i ∈ insert x s, ∑ j ∈ (insert x s).erase i, b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
          a x * ((∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) +
            ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k) +
          e x * (∏ i ∈ s, a i) +
          b x * (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j) +
          c x * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) := by
        have he_sum : ∑ i ∈ insert x s, e i * ∏ j ∈ (insert x s).erase i, a j =
            a x * (∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) + e x * ∏ i ∈ s, a i := by
          rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
          congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
        have hdbl : ∑ i ∈ insert x s, ∑ j ∈ (insert x s).erase i,
              b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
            b x * (∑ j ∈ s, c j * ∏ k ∈ s.erase j, a k) +
            c x * (∑ i ∈ s, b i * ∏ k ∈ s.erase i, a k) +
            a x * ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
          rw [Finset.sum_insert hx, Finset.erase_insert hx]
          have hfirst : ∑ j ∈ s, b x * c j * ∏ k ∈ s.erase j, a k =
              b x * ∑ j ∈ s, c j * ∏ k ∈ s.erase j, a k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hrest : ∑ i ∈ s, ∑ j ∈ (insert x s).erase i,
                b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
              c x * (∑ i ∈ s, b i * ∏ k ∈ s.erase i, a k) +
              a x * ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
            have hinner : ∀ i ∈ s, ∑ j ∈ (insert x s).erase i,
                b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
                c x * (b i * ∏ k ∈ s.erase i, a k) +
                a x * ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
              intro i hi
              have hxni : x ∉ s.erase i := fun h => hx (Finset.mem_of_mem_erase h)
              rw [herase_ne i hi, Finset.sum_insert hxni, Finset.erase_insert hxni, Finset.mul_sum]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun j hj => ?_
                have hjx : j ≠ x := fun h => hxni (h ▸ hj)
                have her : (insert x (s.erase i)).erase j = insert x ((s.erase i).erase j) := by
                  ext k; simp only [Finset.mem_erase, Finset.mem_insert]
                  constructor
                  · rintro ⟨hkj, rfl | hk⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hkj, hk⟩
                  · rintro (rfl | ⟨hkj, hk⟩)
                    · exact ⟨hjx.symm, Or.inl rfl⟩
                    · exact ⟨hkj, Or.inr hk⟩
                rw [her, Finset.prod_insert (fun h => hxni (Finset.mem_of_mem_erase h))]; ring
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hfirst, hrest]; ring
        rw [he_sum, hdbl]; ring
      rw [heq_f, heq_0, heq_10, heq_01, heq_11]
      exact hmul

/-- Tangential-acceleration-corrected polynomial surface on `M_r`:
`S(s, t) = (C + s dC₁ + t dC₂) ×_j (U_j + s dU₁_j + t dU₂_j - s t ddU_j)`. -/
def corrPolySurface {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (s t : ℝ) : Tensor d :=
  tuckerProd (td.core + s • g₁.dCore + t • g₂.dCore)
    (fun j => td.factor j + s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j)

lemma corrPolySurface_mem_tuckerManifold {m : ℕ} {d r : Fin m → ℕ}
    (hm : 0 < m) (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hddU_orth : ∀ j, (td.factor j)ᵀ * ddU j = 0) :
    ∃ δ > 0, ∀ s t : ℝ, |s| < δ → |t| < δ →
      corrPolySurface td g₁ g₂ ddU s t ∈ tuckerManifold r := by
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  let denom : ℝ := frobNorm g₁.dCore + frobNorm g₂.dCore + 1
  have hden : 0 < denom := by dsimp only [denom]; linarith [frobNorm_nonneg g₁.dCore, frobNorm_nonneg g₂.dCore]
  refine ⟨sigmaMin hm T₀ / denom, div_pos hsmin hden, fun s t hs ht => ?_⟩
  have hcore_eq : td.core + s • g₁.dCore + t • g₂.dCore = td.core + (s • g₁.dCore + t • g₂.dCore) := by
    ext α; simp; ring
  have hfac_eq : (fun j => td.factor j + s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j) =
      (fun j => td.factor j + (s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j)) := by
    funext j; ext a α; simp; ring
  rw [corrPolySurface, hcore_eq, hfac_eq]
  refine tuckerProd_perturb_mem_tuckerManifold hm td (s • g₁.dCore + t • g₂.dCore)
    (fun j => s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j) ?_ ?_
  · have hnorm_smul : ∀ (c : ℝ) (X : Tensor r), frobNorm (c • X) = |c| * frobNorm X := fun c X => by
      rw [frobNorm, frobNormSq, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]; rfl
    have htri := frobNorm_add_le (s • g₁.dCore) (t • g₂.dCore)
    rw [hnorm_smul, hnorm_smul] at htri
    have hlt : |s| * frobNorm g₁.dCore + |t| * frobNorm g₂.dCore < (sigmaMin hm T₀ / denom) * denom := by
      have h1 : |s| * frobNorm g₁.dCore ≤ (sigmaMin hm T₀ / denom) * frobNorm g₁.dCore :=
        mul_le_mul_of_nonneg_right hs.le (frobNorm_nonneg _)
      have h2 : |t| * frobNorm g₂.dCore ≤ (sigmaMin hm T₀ / denom) * frobNorm g₂.dCore :=
        mul_le_mul_of_nonneg_right ht.le (frobNorm_nonneg _)
      have h3 : 0 < sigmaMin hm T₀ / denom := div_pos hsmin hden
      dsimp only [denom] at h1 h2 h3 ⊢
      nlinarith
    rw [div_mul_cancel₀ _ hden.ne'] at hlt
    exact lt_of_le_of_lt htri hlt
  · intro j
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      g₁.orth j, g₂.orth j, hddU_orth j, smul_zero, smul_zero, smul_zero, add_zero, sub_self]

lemma corrPolySurface_hasParityJet {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hddU_eq : ∀ j, ddU j * modeUnfold j td.core =
      (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
      projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore))
    (idx : TensorIdx d) :
    HasParityJet (fun s t => corrPolySurface td g₁ g₂ ddU s t idx)
      (T₀ idx) (gaugeToTangent td g₁ idx) (gaugeToTangent td g₂ idx)
      (secondFundFormGauge td g₁ g₂ idx) := by
  have hterm : ∀ α : TensorIdx r,
      HasParityJet
        (fun s t => (td.core α + s * g₁.dCore α + t * g₂.dCore α) *
          ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
            t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j)))
        (td.core α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α * (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₁.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α * (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₂.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α * ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
            ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
          0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
          g₁.dCore α * (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₂.dCore α * (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) := by
    intro α
    have hc : HasParityJet (fun s t => td.core α + s * g₁.dCore α + t * g₂.dCore α)
        (td.core α) (g₁.dCore α) (g₂.dCore α) 0 := by
      simpa using hasParityJet_affine_bilinear (td.core α) (g₁.dCore α) (g₂.dCore α) 0
    have hfac : HasParityJet
        (fun s t => ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
          t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j)))
        (∏ j : Fin m, td.factor j (idx j) (α j))
        (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))
        (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))
        ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) := by
      refine hasParityJet_finset_prod Finset.univ _ _ _ _ _ fun j _ => ?_
      have hj := hasParityJet_affine_bilinear (td.factor j (idx j) (α j))
        (g₁.dFactor j (idx j) (α j)) (g₂.dFactor j (idx j) (α j)) (-ddU j (idx j) (α j))
      convert hj using 1; ext s t; ring
    exact hasParityJet_mul hc hfac
  have hsum := hasParityJet_finset_sum Finset.univ _ _ _ _ _ fun α _ => hterm α
  -- Match the function and each of the 4 jet coefficients
  have hf_eq : (fun s t => ∑ α : TensorIdx r, (td.core α + s * g₁.dCore α + t * g₂.dCore α) *
      ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
        t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j))) =
      (fun s t => corrPolySurface td g₁ g₂ ddU s t idx) := by
    ext s t; simp [corrPolySurface, tuckerProd]
  have h0_eq : ∑ α : TensorIdx r, td.core α * ∏ j : Fin m, td.factor j (idx j) (α j) = T₀ idx := by
    simpa [tuckerProd] using congrFun td.reconstruct idx
  have hprod_upd1 : ∀ (j : Fin m) (M : Matrix (Fin (d j)) (Fin (r j)) ℝ) (α : TensorIdx r),
      M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) =
      ∏ k : Fin m, Function.update td.factor j M k (idx k) (α k) := fun j M α => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; refine Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hprod_upd2 : ∀ (j : Fin m) (ℓ : Fin m), ℓ ≠ j → ∀ (α : TensorIdx r),
      g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
        ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) =
      ∏ k : Fin m, Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k (idx k) (α k) := by
    intro j ℓ hℓj α
    have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
      Function.update_of_ne hℓj.symm, Function.update_self, Function.update_self, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkℓ := (Finset.mem_erase.mp hk).1
    have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj]
  have htan_eq : ∀ g : TangentGauge td,
      ∑ α : TensorIdx r, (td.core α * (∑ j : Fin m, g.dFactor j (idx j) (α j) *
          ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
        g.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j)) = gaugeToTangent td g idx := by
    intro g
    rw [Finset.sum_add_distrib, add_comm]
    simp only [gaugeToTangent, Pi.add_apply, Finset.sum_apply, tuckerProd]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hprod_upd1 j (g.dFactor j) α]
  have h11_eq :
      ∑ α : TensorIdx r,
        (td.core α * ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
            ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
          0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
          g₁.dCore α * (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₂.dCore α * (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) =
      secondFundFormGauge td g₁ g₂ idx := by
    -- Split into core-factor part + factor-factor part
    have hcore_j : ∀ j : Fin m,
        tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) idx +
        tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) idx -
        tuckerProd td.core (Function.update td.factor j (ddU j)) idx =
        secondFundFormCorePart td g₁ g₂ j idx := by
      intro j
      have hT : tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
          tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
          tuckerProd td.core (Function.update td.factor j (ddU j)) =
          secondFundFormCorePart td g₁ g₂ j := by
        rw [← modeFold_modeUnfold j (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
            tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
            tuckerProd td.core (Function.update td.factor j (ddU j))), secondFundFormCorePart]
        congr 1
        have hu : modeUnfold j (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
            tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
            tuckerProd td.core (Function.update td.factor j (ddU j))) =
            modeUnfold j (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j))) +
            modeUnfold j (tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j))) -
            modeUnfold j (tuckerProd td.core (Function.update td.factor j (ddU j))) := rfl
        rw [hu, modeUnfold_tuckerProd, modeUnfold_tuckerProd, modeUnfold_tuckerProd,
          Function.update_self, Function.update_self, Function.update_self]
        have hk : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
            kronCompl j (Function.update td.factor j M) = kronCompl j td.factor := fun M => by
          ext b β; simp only [kronCompl]
          exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.2]
        rw [hk, hk, hk, ← Matrix.add_mul, ← Matrix.sub_mul, hddU_eq j, sub_sub_cancel]
      simpa using congrFun hT idx
    -- Rewrite the α-sum into sums over j and (j, ℓ)
    have hsplit_α : ∀ α : TensorIdx r,
        td.core α * ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
        0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
        g₁.dCore α * (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
        g₂.dCore α * (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) =
        (∑ j : Fin m, (g₁.dCore α * (∏ k : Fin m, Function.update td.factor j (g₂.dFactor j) k (idx k) (α k)) +
          g₂.dCore α * (∏ k : Fin m, Function.update td.factor j (g₁.dFactor j) k (idx k) (α k)) -
          td.core α * (∏ k : Fin m, Function.update td.factor j (ddU j) k (idx k) (α k)))) +
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
          td.core α * ∏ k : Fin m, Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k (idx k) (α k) := by
      intro α
      rw [zero_mul, add_zero, mul_add]
      simp_rw [Finset.mul_sum, ← hprod_upd1]
      have hneg : ∑ j : Fin m, td.core α * ((-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) =
          -(∑ j : Fin m, td.core α * (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      have hcomb : ∑ j : Fin m, (g₁.dCore α * (g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₂.dCore α * (g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) -
          td.core α * (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) =
          (∑ j : Fin m, g₁.dCore α * (g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) +
          (∑ j : Fin m, g₂.dCore α * (g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) -
          (∑ j : Fin m, td.core α * (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfac2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            td.core α * (g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) =
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            td.core α * ∏ k : Fin m, Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k (idx k) (α k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ => by
          rw [hprod_upd2 j ℓ (Finset.mem_erase.mp hℓ).1 α]
      rw [hneg, hcomb, hfac2]; ring
    simp_rw [hsplit_α, Finset.sum_add_distrib]
    simp only [secondFundFormGauge, Pi.add_apply, Finset.sum_apply]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact hcore_j j
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      rfl
  rw [← hf_eq, ← h0_eq, ← htan_eq g₁, ← htan_eq g₂, ← h11_eq]
  exact hsum

lemma polyCurve_hasParityJet {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g : TangentGauge td) (idx : TensorIdx d) :
    HasParityJet (fun s _ => polyCurve td g s idx) (T₀ idx) (gaugeToTangent td g idx) 0 0 := by
  let g0 : TangentGauge td := ⟨0, fun _ => 0, fun _ => by simp⟩
  have hdd0 : ∀ j : Fin m, (0 : Matrix (Fin (d j)) (Fin (r j)) ℝ) * modeUnfold j td.core =
      (g0.dFactor j * modeUnfold j g.dCore + g.dFactor j * modeUnfold j g0.dCore) -
      projRowsKer td j (g0.dFactor j * modeUnfold j g.dCore + g.dFactor j * modeUnfold j g0.dCore) := by
    intro j
    have hm0 : modeUnfold j (0 : Tensor r) = 0 := rfl
    simp [g0, hm0, projRowsKer_zero]
  have hj := corrPolySurface_hasParityJet td g g0 (fun _ => 0) hdd0 idx
  have hf : (fun s t => corrPolySurface td g g0 (fun _ => 0) s t idx) = (fun s _ => polyCurve td g s idx) := by
    ext s t; simp [corrPolySurface, polyCurve, g0]
  have h01 : gaugeToTangent td g0 idx = 0 := by
    simp [gaugeToTangent, g0, tuckerProd_zero_core, tuckerProd_update_zero]
  have h11 : secondFundFormGauge td g g0 idx = 0 := by
    have hm0 : ∀ j : Fin m, modeUnfold j (0 : Tensor r) = 0 := fun _ => rfl
    have hcp : ∀ j, secondFundFormCorePart td g g0 j = 0 := fun j => by
      ext idx'; simp [secondFundFormCorePart, g0, hm0, projRowsKer_zero, modeFold]
    have hfp : ∀ j ℓ, ℓ ≠ j → secondFundFormFactorPart td g g0 j ℓ = 0 := fun j ℓ _ => by
      simp [secondFundFormFactorPart, g0, tuckerProd_update_zero]
    simp only [secondFundFormGauge, Finset.sum_eq_zero fun j _ => hcp j, zero_add]
    have h2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g g0 j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ => hfp j ℓ (Finset.mem_erase.mp hℓ).1
    rw [h2]; rfl
  rwa [hf, h01, h11] at hj

/-- Second-order Taylor remainder bound for `(1 + u)^n`: valid for all `n : ℕ` and `|u| ≤ 1`. -/
lemma one_add_pow_taylor2 (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| ≤
      (3 : ℝ) ^ n * |u| ^ 3 := by
  have hsq_le_pow3 : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤ (3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k' =>
            have hk_le : ((k' + 1 : ℕ) : ℝ) ^ 2 ≤ (3 : ℝ) ^ (k' + 1) := by
              clear ih
              induction k' with
              | zero => norm_num
              | succ j ihj =>
                  cases j with
                  | zero => norm_num
                  | succ j' =>
                      rw [pow_succ (3 : ℝ)]
                      have hj2 : (2 : ℝ) ≤ ((j' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j' + 2)
                      have hcast : ((j' + 3 : ℕ) : ℝ) = ((j' + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
                      rw [hcast]
                      nlinarith only [ihj, hj2]
            have hcast : (((k' + 1 + 1 : ℕ) : ℝ) * (((k' + 1 + 1 : ℕ) : ℝ) - 1) / 2) ≤
                3 * ((k' + 1 : ℕ) : ℝ) ^ 2 := by
              have hc : ((k' + 1 + 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              have hge1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
              rw [hc]; nlinarith
            rw [pow_succ]; nlinarith
  induction n with
  | zero => simp
  | succ k ih =>
      let Pk : ℝ := 1 + (k : ℝ) * u + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 2
      let Pk1 : ℝ := 1 + ((k + 1 : ℕ) : ℝ) * u + (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * u ^ 2
      have hsplit : (1 + u) ^ (k + 1) - Pk1 =
          (1 + u) * ((1 + u) ^ k - Pk) + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by
        dsimp only [Pk, Pk1]; push_cast; ring
      rw [hsplit]
      have h1u : |1 + u| ≤ 2 := by
        have htri := abs_add_le (1 : ℝ) u
        rw [abs_one] at htri; linarith
      have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        cases k with
        | zero => norm_num
        | succ k' =>
            have : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
            nlinarith
      calc |(1 + u) * ((1 + u) ^ k - Pk) + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3|
          ≤ |(1 + u) * ((1 + u) ^ k - Pk)| + |((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3| := abs_add_le _ _
        _ = |1 + u| * |(1 + u) ^ k - Pk| + ((k : ℝ) * ((k : ℝ) - 1) / 2) * |u| ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk_nn, abs_pow]
        _ ≤ 2 * ((3 : ℝ) ^ k * |u| ^ 3) + (3 : ℝ) ^ k * |u| ^ 3 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hsq_le_pow3 k) (pow_nonneg (abs_nonneg u) 3))
            exact mul_le_mul h1u ih (abs_nonneg _) (by norm_num)
        _ = (3 : ℝ) ^ (k + 1) * |u| ^ 3 := by rw [pow_succ]; ring

/-- Shorthand for the exact Gaussian likelihood-ratio Gram kernel `E_{T₀}[L_{T₁} L_{T₂}]`. -/
noncomputable def gramKernel {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ) (T₁ T₂ : Tensor d) : ℝ :=
  expect T₀ σ (fun z : Sample d n => likelihoodRatio T₁ T₀ σ z * likelihoodRatio T₂ T₀ σ z)

/-- Unified `O(|h|^6)` second-order expansion of the Gaussian likelihood-ratio Gram kernel
`E_{T₀}[L_{T₁} L_{T₂}]` whenever `‖T₁ - T₀‖_∞, ‖T₂ - T₀‖_∞ ≤ C |h|`. -/
lemma gramKernel_taylor2 {m : ℕ} {d : Fin m → ℕ} (hd : ∀ j, 0 < d j)
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (h₀ K_err : ℝ), 0 < h₀ ∧ 0 ≤ K_err ∧
      ∀ (T₁ T₂ : Tensor d) (h : ℝ), |h| ≤ h₀ →
        (∀ idx, |T₁ idx - T₀ idx| ≤ C * |h|) →
        (∀ idx, |T₂ idx - T₀ idx| ≤ C * |h|) →
        |gramKernel T₀ σ n T₁ T₂ -
          (1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
             + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d, (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
             + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) * (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2)|
          ≤ K_err * |h| ^ 6 := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  let B : ℝ := C ^ 2 / σ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  let h₀ : ℝ := (2 * Real.sqrt (B + 1))⁻¹
  have hh₀_pos : 0 < h₀ := inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
  let K_err : ℝ := (27 * (3 : ℝ) ^ n + (n : ℝ) + 2 * (n : ℝ) ^ 2) * B ^ 3
  have hK_nn : 0 ≤ K_err := by positivity
  refine ⟨h₀, K_err, hh₀_pos, hK_nn, fun T₁ T₂ h hh hT₁ hT₂ => ?_⟩
  have hBh2_le : B * h ^ 2 ≤ 1 / 4 := by
    have hsq : h ^ 2 ≤ h₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg h) hh 2
      simpa [sq_abs] using this
    have hh₀_sq : h₀ ^ 2 = (4 * (B + 1))⁻¹ := by
      dsimp only [h₀]
      rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ B + 1)]; norm_num
    rw [hh₀_sq] at hsq
    have hB1 : 0 < 4 * (B + 1) := by linarith
    calc B * h ^ 2 ≤ B * (4 * (B + 1))⁻¹ := mul_le_mul_of_nonneg_left hsq hB_nn
      _ = B / (4 * (B + 1)) := by rw [div_eq_mul_inv]
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hB1 (by norm_num)]; linarith
  let x : TensorIdx d → ℝ := fun idx => (T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2
  have hx_bound : ∀ idx : TensorIdx d, |x idx| ≤ B * h ^ 2 := fun idx => by
    dsimp only [x, B]
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
    have hmul : |T₁ idx - T₀ idx| * |T₂ idx - T₀ idx| ≤ (C * |h|) * (C * |h|) :=
      mul_le_mul (hT₁ idx) (hT₂ idx) (abs_nonneg _) (mul_nonneg hC (abs_nonneg h))
    have hsq : (C * |h|) * (C * |h|) = C ^ 2 * h ^ 2 := by rw [← sq_abs h]; ring
    rw [hsq] at hmul
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmul (sq_nonneg σ)
  let u : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (realExp (x idx) - 1)
  let u₁ : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, x idx
  let u₂ : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, x idx ^ 2 / 2
  have hgram_eq : gramKernel T₀ σ n T₁ T₂ = (1 + u) ^ n := by
    rw [gramKernel, expect_likelihoodRatio_mul n hσ T₀ T₁ T₂]
    congr 1
    simp only [u, x]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hdStar_pos.ne']
    ring
  have havg_bound : ∀ (φ : TensorIdx d → ℝ) (M : ℝ), (∀ idx, |φ idx| ≤ M) →
      |(dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, φ idx| ≤ M := fun φ M hM => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdStar_pos)]
    calc (dStar d : ℝ)⁻¹ * |∑ idx : TensorIdx d, φ idx|
        ≤ (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, |φ idx| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hdStar_pos.le)
      _ ≤ (dStar d : ℝ)⁻¹ * ∑ _idx : TensorIdx d, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => hM idx) (inv_nonneg.mpr hdStar_pos.le)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hdStar_pos.ne', one_mul]
  have hu₁_b : |u₁| ≤ B * h ^ 2 := havg_bound x (B * h ^ 2) hx_bound
  have hu₂_b : |u₂| ≤ B ^ 2 * h ^ 4 / 2 := by
    refine havg_bound (fun idx => x idx ^ 2 / 2) (B ^ 2 * h ^ 4 / 2) fun idx => ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x idx ^ 2 / 2)]
    have hsq : x idx ^ 2 ≤ (B * h ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (x idx)) (hx_bound idx) 2
      simpa [sq_abs] using this
    nlinarith only [hsq]
  have hru_b : |u - (u₁ + u₂)| ≤ B ^ 3 * |h| ^ 6 := by
    have hdiff : u - (u₁ + u₂) = (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d,
        (realExp (x idx) - (1 + x idx + x idx ^ 2 / 2)) := by
      simp only [u, u₁, u₂, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hdiff]
    refine havg_bound _ (B ^ 3 * |h| ^ 6) fun idx => ?_
    have h1 : |x idx| ≤ 1 := le_trans (hx_bound idx) (by linarith)
    calc |realExp (x idx) - (1 + x idx + x idx ^ 2 / 2)|
        ≤ |x idx| ^ 3 := realExp_taylor2_bound h1
      _ ≤ (B * h ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hx_bound idx) 3
      _ = B ^ 3 * |h| ^ 6 := by rw [← sq_abs h]; ring
  have hu_b : |u| ≤ 3 * B * h ^ 2 := by
    have htri := abs_add_le (u - (u₁ + u₂)) (u₁ + u₂)
    rw [sub_add_cancel] at htri
    have h12 := abs_add_le u₁ u₂
    have hh6_eq : |h| ^ 6 = (h ^ 2) ^ 3 := by rw [← sq_abs h]; ring
    have hBh_nn : 0 ≤ B * h ^ 2 := by positivity
    have hB2 : B ^ 2 * h ^ 4 ≤ B * h ^ 2 := by nlinarith only [hBh2_le, hBh_nn]
    have hB3 : B ^ 3 * |h| ^ 6 ≤ B * h ^ 2 := by
      rw [hh6_eq]
      have : B ^ 3 * (h ^ 2) ^ 3 = (B * h ^ 2) * (B * h ^ 2) * (B * h ^ 2) := by ring
      rw [this]; nlinarith only [hBh2_le, hBh_nn]
    linarith
  have hu_le1 : |u| ≤ 1 := by linarith
  have hu2_diff : |u ^ 2 - u₁ ^ 2| ≤ 4 * B ^ 3 * |h| ^ 6 := by
    have hfac : u ^ 2 - u₁ ^ 2 = (u - u₁) * (u + u₁) := by ring
    rw [hfac, abs_mul]
    have hsum_b : |u + u₁| ≤ 4 * B * h ^ 2 := le_trans (abs_add_le u u₁) (by linarith)
    have hsub_b : |u - u₁| ≤ B ^ 2 * h ^ 4 := by
      have hs : u - u₁ = (u - (u₁ + u₂)) + u₂ := by ring
      rw [hs]
      have htri := abs_add_le (u - (u₁ + u₂)) u₂
      have hh6_eq : |h| ^ 6 = (h ^ 2) ^ 3 := by rw [← sq_abs h]; ring
      have hBh_nn : 0 ≤ B * h ^ 2 := by positivity
      have hB3_le : B ^ 3 * |h| ^ 6 ≤ B ^ 2 * h ^ 4 / 2 := by
        rw [hh6_eq]
        have hfac3 : B ^ 3 * (h ^ 2) ^ 3 = (B * h ^ 2) * (B ^ 2 * h ^ 4) := by ring
        have hB2_nn : 0 ≤ B ^ 2 * h ^ 4 := by positivity
        rw [hfac3]; nlinarith only [hBh2_le, hBh_nn, hB2_nn]
      linarith
    have hmul := mul_le_mul hsub_b hsum_b (abs_nonneg _) (by positivity)
    have hrhs : B ^ 2 * h ^ 4 * (4 * B * h ^ 2) = 4 * B ^ 3 * |h| ^ 6 := by
      have h4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
      rw [h4, ← sq_abs h]; ring
    linarith
  -- Compare algebraic target with 1 + n u₁ + n u₂ + (n(n-1)/2) u₁^2
  have htarget_eq :
      1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
        + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d, (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
        + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) * (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2 =
      1 + (n : ℝ) * u₁ + (n : ℝ) * u₂ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u₁ ^ 2 := by
    have hu1_eq : u₁ = (σ ^ 2 * (dStar d : ℝ))⁻¹ * frobInner (T₁ - T₀) (T₂ - T₀) := by
      simp only [u₁, x, frobInner, Pi.sub_apply, div_eq_mul_inv, ← Finset.sum_mul]
      field_simp [hσ.ne', hdStar_pos.ne']
    have hu2_eq : u₂ = (2 * σ ^ 4 * (dStar d : ℝ))⁻¹ *
        ∑ idx : TensorIdx d, (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2 := by
      simp only [u₂, x]
      have hsq : ∀ idx : TensorIdx d, ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2) ^ 2 / 2 =
          ((T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2) * (2 * σ ^ 4)⁻¹ := fun idx => by
        field_simp [hσ.ne']
      simp_rw [hsq, ← Finset.sum_mul]
      field_simp [hσ.ne', hdStar_pos.ne']
    rw [hu1_eq, hu2_eq]
    field_simp [hσ.ne', hdStar_pos.ne']
  rw [hgram_eq, htarget_eq]
  have hpow_b := one_add_pow_taylor2 n hu_le1
  have hsplit : (1 + u) ^ n - (1 + (n : ℝ) * u₁ + (n : ℝ) * u₂ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u₁ ^ 2) =
      ((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
      (n : ℝ) * (u - (u₁ + u₂)) + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2) := by ring
  rw [hsplit]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    cases n with
    | zero => norm_num
    | succ k =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith only [hk1]
  have htri : |((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
      (n : ℝ) * (u - (u₁ + u₂)) + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| ≤
      |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| +
      (n : ℝ) * |u - (u₁ + u₂)| + ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2| := by
    calc _ ≤ |((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
            (n : ℝ) * (u - (u₁ + u₂))| + |((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| := abs_add_le _ _
      _ ≤ |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| +
            |(n : ℝ) * (u - (u₁ + u₂))| + |((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| := by
          linarith [abs_add_le ((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) ((n : ℝ) * (u - (u₁ + u₂)))]
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hn_nn, abs_of_nonneg hn2_nn]
  have hu3_le : |u| ^ 3 ≤ 27 * B ^ 3 * |h| ^ 6 := by
    calc |u| ^ 3 ≤ (3 * B * h ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_b 3
      _ = 27 * B ^ 3 * |h| ^ 6 := by rw [← sq_abs h]; ring
  have h1 : (3 : ℝ) ^ n * |u| ^ 3 ≤ (27 * (3 : ℝ) ^ n) * B ^ 3 * |h| ^ 6 := by
    have := mul_le_mul_of_nonneg_left hu3_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)
    linarith
  have h2 : (n : ℝ) * |u - (u₁ + u₂)| ≤ (n : ℝ) * B ^ 3 * |h| ^ 6 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hru_b hn_nn
  have h3 : ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2| ≤ (2 * (n : ℝ) ^ 2) * B ^ 3 * |h| ^ 6 := by
    have hle1 := mul_le_mul_of_nonneg_left hu2_diff hn2_nn
    have hcoef : ((n : ℝ) * ((n : ℝ) - 1) / 2) * 4 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn_nn]
    have hB6_nn : 0 ≤ B ^ 3 * |h| ^ 6 := by positivity
    calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2|
        ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * (4 * B ^ 3 * |h| ^ 6) := hle1
      _ = (((n : ℝ) * ((n : ℝ) - 1) / 2) * 4) * (B ^ 3 * |h| ^ 6) := by ring
      _ ≤ (2 * (n : ℝ) ^ 2) * (B ^ 3 * |h| ^ 6) := mul_le_mul_of_nonneg_right hcoef hB6_nn
      _ = (2 * (n : ℝ) ^ 2) * B ^ 3 * |h| ^ 6 := by ring
  dsimp only [K_err]
  linarith

/-- Generic zero-sum weighted combination of likelihood ratios `∑ i, w i * L_{P i}`. -/
noncomputable def weightedLik {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (T₀ : Tensor d) (σ : ℝ) (w : ι → ℝ) (P : ι → Tensor d) (z : Sample d n) : ℝ :=
  ∑ i : ι, w i * likelihoodRatio (P i) T₀ σ z

lemma weightedLik_isL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (w : ι → ℝ) (P : ι → Tensor d) :
    IsL2 T₀ σ (weightedLik (n := n) T₀ σ w P) := by
  unfold weightedLik
  exact isL2_finset_sum hσ Finset.univ _ fun i _ => isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ)

lemma expect_weightedLik_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (w : ι → ℝ) (P : ι → Tensor d)
    (hw : ∑ i : ι, w i = 0) :
    expect T₀ σ (weightedLik (n := n) T₀ σ w P) = 0 := by
  unfold weightedLik
  have hi := fun i : ι => isL2_isLebInt hσ (isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ))
  rw [expect_finset_sum T₀ σ Finset.univ (fun i z => w i * likelihoodRatio (P i) T₀ σ z) fun i _ => hi i]
  have hterm : ∀ i : ι, expect T₀ σ (fun z : Sample d n => w i * likelihoodRatio (P i) T₀ σ z) = w i := fun i => by
    rw [expect_smul T₀ σ (w i) (f := likelihoodRatio (n := n) (P i) T₀ σ)
        (isL2_isLebInt hσ (likelihoodRatio_isL2 n (P i) T₀ hσ)),
      expect_likelihoodRatio_eq_one n hd (P i) T₀ hσ, mul_one]
  simp_rw [hterm, hw]

lemma cov_weightedLik_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) (w : ι → ℝ) (P : ι → Tensor d)
    (hw : ∑ i : ι, w i = 0) :
    cov T₀ σ g (weightedLik (n := n) T₀ σ w P) = ∑ i : ι, w i * expect (P i) σ g := by
  rw [cov_eq_expect_mul_of_mean_zero T₀ hσ hg (weightedLik_isL2 T₀ hσ w P)
    (expect_weightedLik_zero hd T₀ hσ w P hw)]
  have hterm_int := fun i : ι =>
    isL2_isLebInt_mul hσ hg (isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ))
  have hterm_int2 := fun i : ι =>
    isL2_isLebInt_mul hσ hg (likelihoodRatio_isL2 n (P i) T₀ hσ)
  calc expect T₀ σ (fun z => g z * weightedLik T₀ σ w P z)
      = expect T₀ σ (fun z => ∑ i : ι, g z * (w i * likelihoodRatio (P i) T₀ σ z)) :=
        expect_congr T₀ σ fun z => by unfold weightedLik; rw [Finset.mul_sum]
    _ = ∑ i : ι, expect T₀ σ (fun z => g z * (w i * likelihoodRatio (P i) T₀ σ z)) :=
        expect_finset_sum T₀ σ Finset.univ
          (fun i z => g z * (w i * likelihoodRatio (P i) T₀ σ z)) fun i _ => hterm_int i
    _ = ∑ i : ι, w i * expect (P i) σ g := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc expect T₀ σ (fun z => g z * (w i * likelihoodRatio (P i) T₀ σ z))
            = expect T₀ σ (fun z => w i * (g z * likelihoodRatio (P i) T₀ σ z)) :=
              expect_congr T₀ σ fun z => by ring
          _ = w i * expect T₀ σ (fun z => g z * likelihoodRatio (P i) T₀ σ z) :=
              expect_smul T₀ σ (w i) (f := fun z => g z * likelihoodRatio (P i) T₀ σ z) (hterm_int2 i)
          _ = w i * expect (P i) σ g := by rw [← expect_eq_expect_mul_likelihoodRatio (P i) T₀ hσ g]

lemma cov_weightedLik_weightedLik {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    (w₁ : ι₁ → ℝ) (P₁ : ι₁ → Tensor d) (_hw₁ : ∑ i : ι₁, w₁ i = 0)
    (w₂ : ι₂ → ℝ) (P₂ : ι₂ → Tensor d) (hw₂ : ∑ j : ι₂, w₂ j = 0) :
    cov T₀ σ (weightedLik (n := n) T₀ σ w₁ P₁) (weightedLik (n := n) T₀ σ w₂ P₂) =
      ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
  rw [cov_weightedLik_right hd T₀ hσ (weightedLik_isL2 T₀ hσ w₁ P₁) w₂ P₂ hw₂]
  have hinner : ∀ j : ι₂,
      expect (P₂ j) σ (weightedLik (n := n) T₀ σ w₁ P₁) =
        ∑ i : ι₁, w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
    intro j
    rw [expect_eq_expect_mul_likelihoodRatio (P₂ j) T₀ hσ (weightedLik (n := n) T₀ σ w₁ P₁)]
    have hL2 := likelihoodRatio_isL2 n (P₂ j) T₀ hσ
    have hti := fun i : ι₁ =>
      isL2_isLebInt_mul hσ (isL2_smul hσ (w₁ i) (likelihoodRatio_isL2 n (P₁ i) T₀ hσ)) hL2
    have hti2 := fun i : ι₁ => isL2_isLebInt_mul hσ (likelihoodRatio_isL2 n (P₁ i) T₀ hσ) hL2
    calc expect T₀ σ (fun z => weightedLik T₀ σ w₁ P₁ z * likelihoodRatio (P₂ j) T₀ σ z)
        = expect T₀ σ (fun z => ∑ i : ι₁, (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) :=
          expect_congr T₀ σ fun z => by unfold weightedLik; rw [Finset.sum_mul]
      _ = ∑ i : ι₁, expect T₀ σ (fun z => (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) :=
          expect_finset_sum T₀ σ Finset.univ
            (fun i z => (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) fun i _ => hti i
      _ = ∑ i : ι₁, w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc expect T₀ σ (fun z => (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z)
              = expect T₀ σ (fun z => w₁ i * (likelihoodRatio (P₁ i) T₀ σ z * likelihoodRatio (P₂ j) T₀ σ z)) :=
                expect_congr T₀ σ fun z => by ring
            _ = w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) :=
                expect_smul T₀ σ (w₁ i)
                  (f := fun z => likelihoodRatio (P₁ i) T₀ σ z * likelihoodRatio (P₂ j) T₀ σ z) (hti2 i)
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Leading polynomial approximation `Q₀(T₁, T₂)` of `gramKernel T₀ σ n T₁ T₂` up to `O(|h|^6)`. -/
noncomputable def gramPoly0 {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ) (T₁ T₂ : Tensor d) : ℝ :=
  1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
    + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d, (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
    + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) * (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2

/-- Factorization of any zero-sum weighted double sum of `gramPoly0`. -/
lemma gramPoly0_double_sum_factor {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℝ) (P₁ : ι₁ → Tensor d)
    (w₂ : ι₂ → ℝ) (P₂ : ι₂ → Tensor d) (hw₂ : ∑ j : ι₂, w₂ j = 0) :
    ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * gramPoly0 T₀ σ n (P₁ i) (P₂ j) =
      ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) *
        ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) +
      ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) *
        ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) +
      ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
          (∑ i, w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
          (∑ j, w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
  have h0 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * (1 : ℝ) = 0 := by
    simp_rw [mul_one, ← Finset.mul_sum, hw₂, mul_zero, Finset.sum_const_zero]
  have h1 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * frobInner (P₁ i - T₀) (P₂ j - T₀) =
      ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) := by
    simp only [frobInner, Pi.sub_apply]
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx, (P₁ i idx - T₀ idx) * (P₂ j idx - T₀ idx)
        = ∑ i, ∑ j, ∑ idx, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      _ = ∑ i, ∑ idx, ∑ j, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx, ∑ i, ∑ j, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) := Finset.sum_comm
      _ = ∑ idx, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j *
        ∑ idx : TensorIdx d, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2 =
      ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2
        = ∑ i, ∑ j, ∑ idx, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      _ = ∑ i, ∑ idx, ∑ j, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx, ∑ i, ∑ j, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) := Finset.sum_comm
      _ = ∑ idx, (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2 =
      ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ i, w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
        (∑ j, w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
    have hsq : ∀ (i : ι₁) (j : ι₂), (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2 =
        ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
          ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂)) *
          ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂)) := fun i j => by
      rw [sq, frobInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => by simp only [Pi.sub_apply]; ring
    simp_rw [hsq]
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx₁, ∑ idx₂,
            ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂)) * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))
        = ∑ i, ∑ j, ∑ idx₁, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by ring
      _ = ∑ i, ∑ idx₁, ∑ j, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx₁, ∑ i, ∑ j, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := Finset.sum_comm
      _ = ∑ idx₁, ∑ i, ∑ idx₂, ∑ j,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx₁, ∑ idx₂, ∑ i, ∑ j,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hexp : ∀ i j, w₁ i * w₂ j * gramPoly0 T₀ σ n (P₁ i) (P₂ j) =
      w₁ i * w₂ j * 1 +
      ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * (w₁ i * w₂ j * frobInner (P₁ i - T₀) (P₂ j - T₀)) +
      ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) *
        (w₁ i * w₂ j * ∑ idx : TensorIdx d, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2) +
      ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        (w₁ i * w₂ j * (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2) := fun i j => by
    unfold gramPoly0; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h0, zero_add, h1, h2, h3]

/-- Unified displacement bound and parity-component limits from a tensor-valued `HasParityJet`. -/
lemma parityJet_disp_and_limits {m : ℕ} {d : Fin m → ℕ}
    (T₀ V W II : Tensor d) (S : ℝ → ℝ → Tensor d)
    (hS : ∀ idx : TensorIdx d, HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    (∃ C ≥ 0, ∀ (h : ℝ), |h| ≤ 1 → ∀ (b₁ b₂ : Bool) (idx : TensorIdx d),
      |S (bSgn b₁ * h) (bSgn b₂ * h) idx - T₀ idx| ≤ C * |h|) ∧
    (∀ idx : TensorIdx d, Tendsto (fun h : ℝ => p00 (fun s t => S s t idx) h - T₀ idx) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ idx : TensorIdx d, Tendsto (fun h : ℝ => (p00 (fun s t => S s t idx) h - T₀ idx) / h) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ idx : TensorIdx d, Tendsto (fun h : ℝ => p10 (fun s t => S s t idx) h / h) (𝓝[>] 0) (𝓝 (V idx))) ∧
    (∀ idx : TensorIdx d, Tendsto (fun h : ℝ => p01 (fun s t => S s t idx) h / h) (𝓝[>] 0) (𝓝 (W idx))) ∧
    (∀ idx : TensorIdx d, Tendsto (fun h : ℝ => p11 (fun s t => S s t idx) h / h ^ 2) (𝓝[>] 0) (𝓝 (II idx))) := by
  choose M hM_nn hM_b using hS
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let Mmax : ℝ := ∑ idx : TensorIdx d, (M idx + |V idx| + |W idx| + |II idx|)
  have hMmax_nn : 0 ≤ Mmax := Finset.sum_nonneg fun idx _ => by
    have := hM_nn idx; positivity
  have hM_le : ∀ idx, M idx ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by linarith [abs_nonneg (V idx), abs_nonneg (W idx), abs_nonneg (II idx)]
  have hV_le : ∀ idx, |V idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (W idx), abs_nonneg (II idx)]
  have hW_le : ∀ idx, |W idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (V idx), abs_nonneg (II idx)]
  have hII_le : ∀ idx, |II idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (V idx), abs_nonneg (W idx)]
  refine ⟨⟨7 * Mmax, by linarith, fun h hh b₁ b₂ idx => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hr := parity_reconstruct (fun s t => S s t idx) h b₁ b₂
    rcases hM_b idx h hh with ⟨h00, h10, h01, h11⟩
    have hsplit : S (bSgn b₁ * h) (bSgn b₂ * h) idx - T₀ idx =
        (p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h +
        bSgn b₂ * p01 (fun s t => S s t idx) h + (bSgn b₁ * bSgn b₂) * p11 (fun s t => S s t idx) h := by
      linarith
    rw [hsplit]
    have hs1 : |bSgn b₁| = 1 := by cases b₁ <;> simp [bSgn]
    have hs2 : |bSgn b₂| = 1 := by cases b₂ <;> simp [bSgn]
    have hh_nn : 0 ≤ |h| := abs_nonneg h
    have hh2_le : h ^ 2 ≤ |h| := by rw [← sq_abs h]; nlinarith only [hh, hh_nn]
    have hh3_le : |h| ^ 3 ≤ |h| := by nlinarith only [hh, hh_nn, sq_nonneg |h|]
    have hh4_le : h ^ 4 ≤ |h| := by
      have h4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
      have hsq_le : |h| ^ 2 ≤ |h| := by nlinarith only [hh, hh_nn]
      rw [h4, ← sq_abs h]
      calc (|h| ^ 2) ^ 2 ≤ |h| ^ 2 := by nlinarith only [hsq_le, hh, hh_nn, sq_nonneg |h|]
        _ ≤ |h| := hsq_le
    have hb00 : |p00 (fun s t => S s t idx) h - T₀ idx| ≤ Mmax * |h| :=
      le_trans h00 (mul_le_mul (hM_le idx) hh2_le (sq_nonneg h) hMmax_nn)
    have hb10 : |p10 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p10 (fun s t => S s t idx) h - h * V idx) (h * V idx)
      rw [sub_add_cancel, abs_mul] at ht
      have h1 : M idx * |h| ^ 3 ≤ Mmax * |h| := mul_le_mul (hM_le idx) hh3_le (pow_nonneg hh_nn 3) hMmax_nn
      have h2 : |h| * |V idx| ≤ Mmax * |h| := by nlinarith only [hV_le idx, hh_nn]
      linarith
    have hb01 : |p01 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p01 (fun s t => S s t idx) h - h * W idx) (h * W idx)
      rw [sub_add_cancel, abs_mul] at ht
      have h1 : M idx * |h| ^ 3 ≤ Mmax * |h| := mul_le_mul (hM_le idx) hh3_le (pow_nonneg hh_nn 3) hMmax_nn
      have h2 : |h| * |W idx| ≤ Mmax * |h| := by nlinarith only [hW_le idx, hh_nn]
      linarith
    have hb11 : |p11 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p11 (fun s t => S s t idx) h - h ^ 2 * II idx) (h ^ 2 * II idx)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at ht
      have h1 : M idx * h ^ 4 ≤ Mmax * |h| := mul_le_mul (hM_le idx) hh4_le (by positivity) hMmax_nn
      have h2 : h ^ 2 * |II idx| ≤ Mmax * |h| :=
        mul_le_mul hh2_le (hII_le idx) (abs_nonneg _) hh_nn |> fun hx => by linarith
      linarith
    have htri := abs_add_le ((p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h +
        bSgn b₂ * p01 (fun s t => S s t idx) h) ((bSgn b₁ * bSgn b₂) * p11 (fun s t => S s t idx) h)
    have htri2 := abs_add_le ((p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h)
        (bSgn b₂ * p01 (fun s t => S s t idx) h)
    have htri3 := abs_add_le (p00 (fun s t => S s t idx) h - T₀ idx) (bSgn b₁ * p10 (fun s t => S s t idx) h)
    rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul] at htri
    rw [abs_mul, hs2, one_mul] at htri2
    rw [abs_mul, hs1, one_mul] at htri3
    linarith
  · intro idx
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖p00 (fun s t => S s t idx) h - T₀ idx‖ ≤ M idx * h ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      rw [Real.norm_eq_abs]
      exact (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).1
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
  · intro idx
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖(p00 (fun s t => S s t idx) h - T₀ idx) / h‖ ≤ M idx * h := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
      have h00 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).1
      linarith [show M idx * h * h = M idx * h ^ 2 by ring]
    exact squeeze_zero_norm' hev (by simpa using hid_lim.const_mul (M idx))
  · intro idx
    have hrem : Tendsto (fun h : ℝ => (p10 (fun s t => S s t idx) h - h * V idx) / h) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖(p10 (fun s t => S s t idx) h - h * V idx) / h‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        have h10 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.1
        rw [abs_of_pos hh.1] at h10
        linarith [show M idx * h ^ 2 * h = M idx * h ^ 3 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := V idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring
  · intro idx
    have hrem : Tendsto (fun h : ℝ => (p01 (fun s t => S s t idx) h - h * W idx) / h) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖(p01 (fun s t => S s t idx) h - h * W idx) / h‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        have h01 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.2.1
        rw [abs_of_pos hh.1] at h01
        linarith [show M idx * h ^ 2 * h = M idx * h ^ 3 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := W idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring
  · intro idx
    have hrem : Tendsto (fun h : ℝ => (p11 (fun s t => S s t idx) h - h ^ 2 * II idx) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖(p11 (fun s t => S s t idx) h - h ^ 2 * II idx) / h ^ 2‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hh.1), div_le_iff₀ (sq_pos_of_pos hh.1)]
        have h11 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.2.2
        linarith [show M idx * h ^ 2 * h ^ 2 = M idx * h ^ 4 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := II idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring

/-- Exact `var(A_h)` limit along the symmetric curve perturbation `η(±h)`. -/
lemma bhattacharyya_varA_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ Z : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (η : ℝ → Tensor d)
    (hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0) :
    Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (fun a : Bool => bSgn a / (2 * h))
      (fun a : Bool => η (bSgn a * h)))) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) := by
  obtain ⟨⟨C, hC_nn, hdisp⟩, _, hη_p00_lim, hη_p10_lim, _, _⟩ :=
    parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have havgA_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ a : Bool, wA h a * (PA h a idx - T₀ idx) = p10 (fun s _ => η s idx) h / h := fun h idx => by
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have havgA_prod : ∀ (h : ℝ) (idx₁ idx₂ : TensorIdx d),
      ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)) =
        ((p00 (fun s _ => η s idx₁) h - T₀ idx₁) * (p10 (fun s _ => η s idx₂) h) +
         (p10 (fun s _ => η s idx₁) h) * (p00 (fun s _ => η s idx₂) h - T₀ idx₂)) / h := fun h idx₁ idx₂ => by
    simp only [wA, PA, bSgn, p00, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have havgA_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ => ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 0) := fun idx₁ idx₂ => by
    have h1 := (hη_p00_lim idx₁).mul (hid_lim.mul (hη_p10_lim idx₂))
    have h2 := (hid_lim.mul (hη_p10_lim idx₁)).mul (hη_p00_lim idx₂)
    have hsum := h1.add h2
    simp only [zero_mul, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [havgA_prod h idx₁ idx₂]; field_simp [hh.ne']
  have hQ_lim : Tendsto (fun h : ℝ => ∑ a₁ : Bool, ∑ a₂ : Bool,
      wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂))
      (𝓝[>] 0) (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx)) * (∑ a, wA h a * (PA h a idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 (frobNormSq Z)) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (hη_p10_lim idx).mul (hη_p10_lim idx)
      rw [frobNormSq, frobInner]
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by rw [havgA_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2) * (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (havgA_prod_lim idx idx).mul (havgA_prod_lim idx idx)
      simp only [mul_zero, Finset.sum_const_zero] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))) *
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finset_sum Finset.univ fun idx₁ _ =>
        tendsto_finset_sum Finset.univ fun idx₂ _ => (havgA_prod_lim idx₁ idx₂).mul (havgA_prod_lim idx₁ idx₂)
      simp only [mul_zero, Finset.sum_const_zero] at hs
      exact hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun h => (gramPoly0_double_sum_factor T₀ σ n (wA h) (PA h) (wA h) (PA h) (hwA_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) -
      ∑ a₁ : Bool, ∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)) (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) -
          ∑ a₁ : Bool, ∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)‖ ≤ K_err * h ^ 4 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      have hvar_eq : var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) =
          cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) (weightedLik (n := n) T₀ σ (wA h) (PA h)) := by
        unfold var cov; refine expect_congr T₀ σ fun z => sq _
      rw [hvar_eq, cov_weightedLik_weightedLik hd T₀ hσ (wA h) (PA h) (hwA_sum h) (wA h) (PA h) (hwA_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ a₁ : Bool, (∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramKernel T₀ σ n (PA h a₁) (PA h a₂) -
              ∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂))|
          ≤ ∑ a₁ : Bool, ∑ a₂ : Bool, |wA h a₁| * |wA h a₂| *
              |gramKernel T₀ σ n (PA h a₁) (PA h a₂) - gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₁ _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₂ _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ a₁ : Bool, ∑ a₂ : Bool, (1 / (2 * h)) * (1 / (2 * h)) * (K_err * |h| ^ 6) := by
            refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
            have hw1 : |wA h a₁| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a₁| = 1 by cases a₁ <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            have hw2 : |wA h a₂| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a₂| = 1 by cases a₂ <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            rw [hw1, hw2]
            have hh_pos : 0 < h := hh.1
            exact mul_le_mul_of_nonneg_left
              (hgram_err (PA h a₁) (PA h a₂) h hh0 (hdisp h hh1 a₁ true) (hdisp h hh1 a₂ true)) (by positivity)
        _ = K_err * h ^ 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 4).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _

/-- Exact `cov(A_h, D_h) → 0` orthogonality limit when `Z ⊥ II`. -/
lemma bhattacharyya_covAD_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ Z V W II : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hZ_orth_II : frobInner Z II = 0)
    (η : ℝ → Tensor d) (S : ℝ → ℝ → Tensor d)
    (hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0)
    (hS_jet : ∀ idx : TensorIdx d, HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    Tendsto (fun h : ℝ => cov T₀ σ
      (weightedLik (n := n) T₀ σ (fun a : Bool => bSgn a / (2 * h)) (fun a : Bool => η (bSgn a * h)))
      (weightedLik (n := n) T₀ σ (fun p : Bool × Bool => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2))
        (fun p : Bool × Bool => S (bSgn p.1 * h) (bSgn p.2 * h)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨Cη, hCη_nn, hdisp_η⟩, _, hη_p00_lim, hη_p10_lim, _, _⟩ :=
    parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨⟨CS, hCS_nn, hdisp_S⟩, hS_p00_lim, _, hS_p10_lim, hS_p01_lim, hS_p11_lim⟩ :=
    parityJet_disp_and_limits T₀ V W II S hS_jet
  let C : ℝ := max Cη CS
  have hC_nn : 0 ≤ C := le_trans hCη_nn (le_max_left _ _)
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  have havgA_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ a : Bool, wA h a * (PA h a idx - T₀ idx) = p10 (fun s _ => η s idx) h / h := fun h idx => by
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have havgD_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ p : Bool × Bool, wD h p * (PD h p idx - T₀ idx) = p11 (fun s t => S s t idx) h / h ^ 2 := fun h idx => by
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have havgA_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ => ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 0) := fun idx₁ idx₂ => by
    have h1 := (hη_p00_lim idx₁).mul (hid_lim.mul (hη_p10_lim idx₂))
    have h2 := (hid_lim.mul (hη_p10_lim idx₁)).mul (hη_p00_lim idx₂)
    have hsum := h1.add h2
    simp only [zero_mul, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)) =
        ((p00 (fun s _ => η s idx₁) h - T₀ idx₁) * (p10 (fun s _ => η s idx₂) h) +
         (p10 (fun s _ => η s idx₁) h) * (p00 (fun s _ => η s idx₂) h - T₀ idx₂)) / h := by
      simp only [wA, PA, bSgn, p00, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  have havgD_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ => ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 (V idx₁ * W idx₂ + W idx₁ * V idx₂)) := fun idx₁ idx₂ => by
    have ht1 : Tendsto (fun h => (p00 (fun s t => S s t idx₁) h - T₀ idx₁) * (p11 (fun s t => S s t idx₂) h / h ^ 2))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p00_lim idx₁).mul (hS_p11_lim idx₂)
    have ht2 : Tendsto (fun h => (p11 (fun s t => S s t idx₁) h / h ^ 2) * (p00 (fun s t => S s t idx₂) h - T₀ idx₂))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p11_lim idx₁).mul (hS_p00_lim idx₂)
    have ht3 := (hS_p10_lim idx₁).mul (hS_p01_lim idx₂)
    have ht4 := (hS_p01_lim idx₁).mul (hS_p10_lim idx₂)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)) =
        ((p00 (fun s t => S s t idx₁) h - T₀ idx₁) * p11 (fun s t => S s t idx₂) h +
         p11 (fun s t => S s t idx₁) h * (p00 (fun s t => S s t idx₂) h - T₀ idx₂) +
         p10 (fun s t => S s t idx₁) h * p01 (fun s t => S s t idx₂) h +
         p01 (fun s t => S s t idx₁) h * p10 (fun s t => S s t idx₂) h) / h ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [wD, PD, bSgn, p00, p10, p01, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  have hQ_lim : Tendsto (fun h : ℝ => ∑ a : Bool, ∑ p : Bool × Bool,
      wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx)) * (∑ p, wD h p * (PD h p idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (hη_p10_lim idx).mul (hS_p11_lim idx)
      rw [← frobInner, hZ_orth_II] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by rw [havgA_lin h idx, havgD_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2) * (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (havgA_prod_lim idx idx).mul (havgD_prod_lim idx idx)
      simp only [zero_mul, Finset.sum_const_zero] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))) *
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finset_sum Finset.univ fun idx₁ _ =>
        tendsto_finset_sum Finset.univ fun idx₂ _ => (havgA_prod_lim idx₁ idx₂).mul (havgD_prod_lim idx₁ idx₂)
      simp only [zero_mul, Finset.sum_const_zero] at hs
      exact hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun h => (gramPoly0_double_sum_factor T₀ σ n (wA h) (PA h) (wD h) (PD h) (hwD_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h))
      (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
      ∑ a : Bool, ∑ p : Bool × Bool, wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)) (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
          ∑ a : Bool, ∑ p : Bool × Bool, wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)‖ ≤ K_err * h ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      rw [cov_weightedLik_weightedLik hd T₀ hσ (wA h) (PA h) (hwA_sum h) (wD h) (PD h) (hwD_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ a : Bool, (∑ p : Bool × Bool, wA h a * wD h p * gramKernel T₀ σ n (PA h a) (PD h p) -
              ∑ p : Bool × Bool, wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p))|
          ≤ ∑ a : Bool, ∑ p : Bool × Bool, |wA h a| * |wD h p| *
              |gramKernel T₀ σ n (PA h a) (PD h p) - gramPoly0 T₀ σ n (PA h a) (PD h p)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ a : Bool, ∑ p : Bool × Bool, (1 / (2 * h)) * (1 / (4 * h ^ 2)) * (K_err * |h| ^ 6) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p _ => ?_
            have hw1 : |wA h a| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a| = 1 by cases a <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            have hw2 : |wD h p| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p.1| = 1 by cases p.1 <;> simp [bSgn],
                show |bSgn p.2| = 1 by cases p.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            rw [hw1, hw2]
            have h1 : ∀ idx, |PA h a idx - T₀ idx| ≤ C * |h| := fun idx =>
              le_trans (hdisp_η h hh1 a true idx) (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
            have h2 : ∀ idx, |PD h p idx - T₀ idx| ≤ C * |h| := fun idx =>
              le_trans (hdisp_S h hh1 p.1 p.2 idx) (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))
            have hh_pos : 0 < h := hh.1
            exact mul_le_mul_of_nonneg_left (hgram_err (PA h a) (PD h p) h hh0 h1 h2) (by positivity)
        _ = K_err * h ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul, abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 3).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _

/-- Exact `var(D_h)` limit along the corrected 2-parameter surface `S(±h, ±h)`. -/
lemma bhattacharyya_varD_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ V W II : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (S : ℝ → ℝ → Tensor d)
    (hS_jet : ∀ idx : TensorIdx d, HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ
      (fun p : Bool × Bool => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2))
      (fun p : Bool × Bool => S (bSgn p.1 * h) (bSgn p.2 * h)))) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
        (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
        ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2))) := by
  obtain ⟨⟨C, hC_nn, hdisp_S⟩, hS_p00_lim, _, hS_p10_lim, hS_p01_lim, hS_p11_lim⟩ :=
    parityJet_disp_and_limits T₀ V W II S hS_jet
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  have havgD_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ p : Bool × Bool, wD h p * (PD h p idx - T₀ idx) = p11 (fun s t => S s t idx) h / h ^ 2 := fun h idx => by
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
  have havgD_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ => ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 (V idx₁ * W idx₂ + W idx₁ * V idx₂)) := fun idx₁ idx₂ => by
    have ht1 : Tendsto (fun h => (p00 (fun s t => S s t idx₁) h - T₀ idx₁) * (p11 (fun s t => S s t idx₂) h / h ^ 2))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p00_lim idx₁).mul (hS_p11_lim idx₂)
    have ht2 : Tendsto (fun h => (p11 (fun s t => S s t idx₁) h / h ^ 2) * (p00 (fun s t => S s t idx₂) h - T₀ idx₂))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p11_lim idx₁).mul (hS_p00_lim idx₂)
    have ht3 := (hS_p10_lim idx₁).mul (hS_p01_lim idx₂)
    have ht4 := (hS_p01_lim idx₁).mul (hS_p10_lim idx₂)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)) =
        ((p00 (fun s t => S s t idx₁) h - T₀ idx₁) * p11 (fun s t => S s t idx₂) h +
         p11 (fun s t => S s t idx₁) h * (p00 (fun s t => S s t idx₂) h - T₀ idx₂) +
         p10 (fun s t => S s t idx₁) h * p01 (fun s t => S s t idx₂) h +
         p01 (fun s t => S s t idx₁) h * p10 (fun s t => S s t idx₂) h) / h ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [wD, PD, bSgn, p00, p10, p01, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  set denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)
  have hQ_lim : Tendsto (fun h : ℝ => ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
      wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)) (𝓝[>] 0) (𝓝 denom) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ p, wD h p * (PD h p idx - T₀ idx)) * (∑ p, wD h p * (PD h p idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 (frobNormSq II)) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (hS_p11_lim idx).mul (hS_p11_lim idx)
      rw [frobNormSq, frobInner]
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by rw [havgD_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2) * (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 (4 * frobNormSq (hadamard V W))) := by
      have hs := tendsto_finset_sum Finset.univ fun idx _ => (havgD_prod_lim idx idx).mul (havgD_prod_lim idx idx)
      have hval : ∑ idx : TensorIdx d, (V idx * W idx + W idx * V idx) * (V idx * W idx + W idx * V idx) =
          4 * frobNormSq (hadamard V W) := by
        simp only [frobNormSq, frobInner, hadamard, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rw [hval] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))) *
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 (2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2))) := by
      have hs := tendsto_finset_sum Finset.univ fun idx₁ _ =>
        tendsto_finset_sum Finset.univ fun idx₂ _ => (havgD_prod_lim idx₁ idx₂).mul (havgD_prod_lim idx₁ idx₂)
      have hval : ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
            (V idx₁ * W idx₂ + W idx₁ * V idx₂) * (V idx₁ * W idx₂ + W idx₁ * V idx₂) =
          2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) := by
        have hexp : ∀ idx₁ idx₂ : TensorIdx d,
            (V idx₁ * W idx₂ + W idx₁ * V idx₂) * (V idx₁ * W idx₂ + W idx₁ * V idx₂) =
            (V idx₁ * V idx₁) * (W idx₂ * W idx₂) + (W idx₁ * W idx₁) * (V idx₂ * V idx₂) +
            2 * ((V idx₁ * W idx₁) * (V idx₂ * W idx₂)) := fun idx₁ idx₂ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        simp only [frobNormSq, frobInner]; ring
      rwa [hval] at hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    have hden_eq : ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
        ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * (4 * frobNormSq (hadamard V W)) +
        ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) = denom := by
      dsimp only [denom]; ring
    rw [hden_eq] at hcomb
    exact hcomb.congr fun h => (gramPoly0_double_sum_factor T₀ σ n (wD h) (PD h) (wD h) (PD h) (hwD_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
      ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂))
      (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
          ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)‖ ≤
          K_err * h ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      have hvar_eq : var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) =
          cov T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) (weightedLik (n := n) T₀ σ (wD h) (PD h)) := by
        unfold var cov; refine expect_congr T₀ σ fun z => sq _
      rw [hvar_eq, cov_weightedLik_weightedLik hd T₀ hσ (wD h) (PD h) (hwD_sum h) (wD h) (PD h) (hwD_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ p₁ : Bool × Bool, (∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramKernel T₀ σ n (PD h p₁) (PD h p₂) -
              ∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂))|
          ≤ ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool, |wD h p₁| * |wD h p₂| *
              |gramKernel T₀ σ n (PD h p₁) (PD h p₂) - gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p₁ _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p₂ _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool, (1 / (4 * h ^ 2)) * (1 / (4 * h ^ 2)) * (K_err * |h| ^ 6) := by
            refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
            have hw1 : |wD h p₁| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p₁.1| = 1 by cases p₁.1 <;> simp [bSgn],
                show |bSgn p₁.2| = 1 by cases p₁.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            have hw2 : |wD h p₂| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p₂.1| = 1 by cases p₂.1 <;> simp [bSgn],
                show |bSgn p₂.2| = 1 by cases p₂.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            rw [hw1, hw2]
            exact mul_le_mul_of_nonneg_left
              (hgram_err (PD h p₁) (PD h p₂) h hh0 (hdisp_S h hh1 p₁.1 p₁.2) (hdisp_S h hh1 p₂.1 p₂.2)) (by positivity)
        _ = K_err * h ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul, abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _

/-- **Part II — Exact Nonasymptotic Curvature-Tightened Second-Order Bhattacharyya CRLB on `M_r`:**
For every `m ≥ 2`, arbitrary ambient dimensions `d`, arbitrary feasible multilinear rank
`1 ≤ r_j ≤ d_j`, every `T₀ ∈ M_r`, every linear functional query `I`, every sample size `n ≥ 1`,
every noise level `σ > 0`, every globally unbiased `L²(P_{T₀})` estimator `g`, and every pair of
tangent vectors `V, W ∈ T_{T₀} M_r`:
`Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F² + ⟨II_{T₀}(V, W), I⟩² / ( (n / (σ² d*)) ‖II_{T₀}(V, W)‖_F² + (2n / (σ⁴ d*)) ‖V ⊙ W‖_F² + (n(n-1) / (σ⁴ (d*)²)) (‖V‖_F² ‖W‖_F² + ⟨V, W⟩²) )`. -/
theorem secondOrder_bhattacharyya_crlb {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hgL2 : IsL2 T₀ σ g)
    (hunb : IsUnbiased r I n σ g)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) +
      (frobInner (secondFundForm r T₀ V W) I) ^ 2 /
        (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq (secondFundForm r T₀ V W) +
         (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
         ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
           (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) ≤
      var T₀ σ g := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set Z : Tensor d := projTangent r T₀ I
  set II : Tensor d := secondFundForm r T₀ V W
  set denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)
  have hdenom_nn : 0 ≤ denom := by
    dsimp only [denom]
    have h1 : 0 ≤ ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II :=
      mul_nonneg (by positivity) (frobNormSq_nonneg II)
    have h2 : 0 ≤ (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) :=
      mul_nonneg (by positivity) (frobNormSq_nonneg _)
    have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg W)) (sq_nonneg _))
    linarith
  by_cases hden0 : denom = 0
  · have hII_sq0 : frobNormSq II = 0 := by
      have h1 : 0 ≤ ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II :=
        mul_nonneg (by positivity) (frobNormSq_nonneg II)
      have h2 : 0 ≤ (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) :=
        mul_nonneg (by positivity) (frobNormSq_nonneg _)
      have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) :=
        mul_nonneg (by positivity) (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg W)) (sq_nonneg _))
      have h0 : ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II = 0 := by linarith
      have hc_pos : 0 < (n : ℝ) / (σ ^ 2 * (dStar d : ℝ)) := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    have hII0 : II = 0 := (frobNormSq_eq_zero_iff II).mp hII_sq0
    rw [hden0, hII0, frobInner_zero_left, zero_pow (by norm_num), div_zero, add_zero]
    exact firstOrder_crlb_locallyUnbiased hm hr1 hr2 hT₀ I hn hσ hgL2
      (isUnbiased_imp_locallyUnbiased hT₀ hunb)
  have hdenom_pos : 0 < denom := lt_of_le_of_ne hdenom_nn (Ne.symm hden0)
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hZ_mem : Z ∈ tangentSpace r T₀ := projSubspace_mem (tangentSpace r T₀) I
  have hZI : frobInner Z I = frobNormSq Z := by
    have horth := projSubspace_orth (tangentSpace r T₀) I hZ_mem
    rw [frobInner_sub_left] at horth
    change frobInner I Z - frobInner Z Z = 0 at horth
    rw [frobInner_comm, frobNormSq]; linarith
  have hZ_orth_II : frobInner Z II = 0 := by
    rw [frobInner_comm]; exact secondFundForm_orth_tangent hm0 hr1 hT₀ V W hZ_mem
  have hV_g : V ∈ tuckerTangentSubspace td := by rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  have hW_g : W ∈ tuckerTangentSubspace td := by rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  have hZ_g : Z ∈ tuckerTangentSubspace td := by rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  rcases hV_g with ⟨gV, hgV⟩
  rcases hW_g with ⟨gW, hgW⟩
  rcases hZ_g with ⟨gZ, hgZ⟩
  obtain ⟨ddU, hddU_orth, hddU_eq⟩ := exists_tangential_correction hm0 hr1 hT₀ td gV gW
  have hII_eq : secondFundFormGauge td gV gW = II := by
    dsimp only [II]; rw [← hgV, ← hgW, secondFundForm_eq_gauge hm0 hr1 hT₀ td gV gW]
  let S : ℝ → ℝ → Tensor d := corrPolySurface td gV gW ddU
  let η : ℝ → Tensor d := polyCurve td gZ
  have hS_jet : ∀ idx : TensorIdx d, HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx) := fun idx => by
    simpa [S, hgV, hgW, hII_eq] using corrPolySurface_hasParityJet td gV gW ddU hddU_eq idx
  have hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0 := fun idx => by
    simpa [η, hgZ] using polyCurve_hasParityJet td gZ idx
  obtain ⟨_, _, _, hη_p10_lim, _, _⟩ := parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨_, _, _, _, _, hS_p11_lim⟩ := parityJet_disp_and_limits T₀ V W II S hS_jet
  obtain ⟨δS, hδS_pos, hS_mem⟩ := corrPolySurface_mem_tuckerManifold hm0 hr1 hT₀ td gV gW ddU hddU_orth
  have hη_mem_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a : Bool, η (bSgn a * h) ∈ tuckerManifold r := by
    have hcur := (polyCurve_isSmoothCurveIn hm0 hr1 hT₀ td gZ).2.2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hcur
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh a
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      show |bSgn a| = 1 by cases a <;> simp [bSgn], one_mul, abs_of_pos hh.1]
    exact hh.2
  have hS_mem_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b₁ b₂ : Bool, S (bSgn b₁ * h) (bSgn b₂ * h) ∈ tuckerManifold r := by
    filter_upwards [Ioo_mem_nhdsGT hδS_pos] with h hh b₁ b₂
    have hs1 : |bSgn b₁ * h| < δS := by
      rw [abs_mul, show |bSgn b₁| = 1 by cases b₁ <;> simp [bSgn], one_mul, abs_of_pos hh.1]; exact hh.2
    have hs2 : |bSgn b₂ * h| < δS := by
      rw [abs_mul, show |bSgn b₂| = 1 by cases b₂ <;> simp [bSgn], one_mul, abs_of_pos hh.1]; exact hh.2
    exact hS_mem _ _ hs1 hs2
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  let Ah : ℝ → Sample d n → ℝ := fun h => weightedLik T₀ σ (wA h) (PA h)
  let Dh : ℝ → Sample d n → ℝ := fun h => weightedLik T₀ σ (wD h) (PD h)
  have hcovA_lim : Tendsto (fun h : ℝ => cov T₀ σ g (Ah h)) (𝓝[>] 0) (𝓝 (frobNormSq Z)) := by
    have hsum := tendsto_finset_sum Finset.univ fun idx _ => (hη_p10_lim idx).mul_const (I idx)
    rw [← frobInner, hZI] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hη_mem_ev] with h (hh : 0 < h) hmem
    rw [cov_weightedLik_right hd T₀ hσ hgL2 (wA h) (PA h) (hwA_sum h)]
    have hunb_a : ∀ a : Bool, expect (PA h a) σ g = frobInner (PA h a) I := fun a => hunb _ (hmem a)
    simp_rw [hunb_a, frobInner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    field_simp [hh.ne']; ring
  have hcovD_lim : Tendsto (fun h : ℝ => cov T₀ σ g (Dh h)) (𝓝[>] 0) (𝓝 (frobInner II I)) := by
    have hsum := tendsto_finset_sum Finset.univ fun idx _ => (hS_p11_lim idx).mul_const (I idx)
    rw [← frobInner] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hS_mem_ev] with h (hh : 0 < h) hmem
    rw [cov_weightedLik_right hd T₀ hσ hgL2 (wD h) (PD h) (hwD_sum h)]
    have hunb_p : ∀ p : Bool × Bool, expect (PD h p) σ g = frobInner (PD h p) I := fun p => hunb _ (hmem p.1 p.2)
    simp_rw [hunb_p, frobInner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    field_simp [hh.ne']; ring
  have hvarA_lim : Tendsto (fun h : ℝ => var T₀ σ (Ah h)) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) :=
    bhattacharyya_varA_limit hd T₀ Z n hσ η hη_jet
  have hcovAD_lim : Tendsto (fun h : ℝ => cov T₀ σ (Ah h) (Dh h)) (𝓝[>] 0) (𝓝 0) :=
    bhattacharyya_covAD_limit hd T₀ Z V W II n hσ hZ_orth_II η S hη_jet hS_jet
  have hvarD_lim : Tendsto (fun h : ℝ => var T₀ σ (Dh h)) (𝓝[>] 0) (𝓝 denom) :=
    bhattacharyya_varD_limit hd T₀ V W II n hσ S hS_jet
  let α : ℝ := σ ^ 2 * (dStar d : ℝ) / (n : ℝ)
  let β : ℝ := frobInner II I / denom
  let B : ℝ := α * frobNormSq Z + (frobInner II I) ^ 2 / denom
  by_cases hB0 : B = 0
  · change B ≤ var T₀ σ g; rw [hB0]; exact var_nonneg hσ hgL2
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (frobNormSq_nonneg Z)) (div_nonneg (sq_nonneg _) hdenom_pos.le)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  have hLHS : Tendsto (fun h : ℝ => (cov T₀ σ g (fun z => α * Ah h z + β * Dh h z)) ^ 2) (𝓝[>] 0) (𝓝 (B ^ 2)) := by
    have hcov_comb : Tendsto (fun h : ℝ => α * cov T₀ σ g (Ah h) + β * cov T₀ σ g (Dh h))
        (𝓝[>] 0) (𝓝 (α * frobNormSq Z + β * frobInner II I)) :=
      (hcovA_lim.const_mul α).add (hcovD_lim.const_mul β)
    have hval : α * frobNormSq Z + β * frobInner II I = B := by dsimp only [B, β]; ring
    rw [hval] at hcov_comb
    refine (hcov_comb.pow 2).congr fun h => ?_
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    rw [cov_add_right T₀ hσ hgL2 (isL2_smul hσ α hAh) (isL2_smul hσ β hDh),
      cov_smul_right T₀ hσ α hgL2 hAh, cov_smul_right T₀ hσ β hgL2 hDh]
  have hRHS : Tendsto (fun h : ℝ => var T₀ σ g * var T₀ σ (fun z => α * Ah h z + β * Dh h z))
      (𝓝[>] 0) (𝓝 (var T₀ σ g * B)) := by
    have hvar_comb : Tendsto (fun h : ℝ =>
        α ^ 2 * var T₀ σ (Ah h) + 2 * α * β * cov T₀ σ (Ah h) (Dh h) + β ^ 2 * var T₀ σ (Dh h))
        (𝓝[>] 0) (𝓝 (α ^ 2 * (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z) +
          2 * α * β * 0 + β ^ 2 * denom)) :=
      ((hvarA_lim.const_mul (α ^ 2)).add (hcovAD_lim.const_mul (2 * α * β))).add (hvarD_lim.const_mul (β ^ 2))
    have hval : α ^ 2 * (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z) +
        2 * α * β * 0 + β ^ 2 * denom = B := by
      dsimp only [B, α, β]
      field_simp [hσ.ne', hdStar_pos.ne', hn_pos.ne', hdenom_pos.ne']; ring
    rw [hval] at hvar_comb
    refine (hvar_comb.const_mul (var T₀ σ g)).congr fun h => ?_
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    rw [var_linear_comb T₀ hσ α β hAh hDh]
  have hpt : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (cov T₀ σ g (fun z => α * Ah h z + β * Dh h z)) ^ 2 ≤
        var T₀ σ g * var T₀ σ (fun z => α * Ah h z + β * Dh h z) := by
    filter_upwards [self_mem_nhdsWithin] with h _
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    exact cov_sq_le_var_mul_var T₀ hσ hgL2 (isL2_add hσ (isL2_smul hσ α hAh) (isL2_smul hσ β hDh))
  have hlim := le_of_tendsto_of_tendsto hLHS hRHS hpt
  have hsq : B * B ≤ B * var T₀ σ g := by linarith [sq B]
  exact le_of_mul_le_mul_left hsq hB_pos

end IntrinsicCRLB

/-! ## Section 4: Rank-1 Recovery (Swijsen Cor. 6.2.4), Explicit General-Rank Witnesses, and Master Theorem -/

section ComplementaryTheorems

/-! ### Exact Recovery of Swijsen (2022) Cor. 6.2.4 at Rank 1 (`r = (1, ..., 1)`) -/

/-- **Exact Recovery of Rank-1 (Segre) Sectional Curvature Bounds (Swijsen 2022, Cor. 6.2.4):**
When `r_j = 1` for every mode `j`, the purely general-rank core-factor blocks `H_j` vanish
identically and every pair of unit tangent vectors `V, W ∈ T_{T₀} M_{(1,...,1)}` satisfies
`-1 / ‖T₀‖_F² ≤ K_{T₀}(V, W) ≤ 0`. -/
theorem rankOne_sectionalCurvature_bounds {m : ℕ} {d r : Fin m → ℕ}
    (hm : 1 ≤ m) (hr1 : ∀ j, r j = 1)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀)
    (hV1 : frobNormSq V = 1) (hW1 : frobNormSq W = 1) :
    -(1 / frobNormSq T₀) ≤ sectionalCurvature r T₀ V W ∧
    sectionalCurvature r T₀ V W ≤ 0 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hr_ge1 : ∀ j, 1 ≤ r j := fun j => by rw [hr1 j]
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr_ge1 hT₀ td] at hV hW
  rcases hV with ⟨g₁, rfl⟩
  rcases hW with ⟨g₂, rfl⟩
  -- Unique index α₀ : TensorIdx r and unique mode-j index z j : Fin (r j)
  let z : ∀ j : Fin m, Fin (r j) := fun j => ⟨0, by rw [hr1 j]; exact Nat.zero_lt_one⟩
  have hz_uniq : ∀ (j : Fin m) (a : Fin (r j)), a = z j := fun j a => by
    ext; exact Nat.lt_one_iff.mp (lt_of_lt_of_eq a.isLt (hr1 j))
  let α₀ : TensorIdx r := fun j => z j
  have hα_uniq : ∀ α : TensorIdx r, α = α₀ := fun α => funext fun j => hz_uniq j (α j)
  set c : ℝ := td.core α₀
  -- Show frobNormSq T₀ = c ^ 2 and c ≠ 0
  have hT₀_norm : frobNormSq T₀ = c ^ 2 := by
    rw [← td.reconstruct, frobNormSq, frobInner_tuckerProd_orthonormal td.core td.core td.factor td.orthonormal,
      frobInner, Finset.sum_eq_single α₀]
    · simp only [c, sq]
    · intro α _ hne; exact absurd (hα_uniq α) hne
    · intro h; exact absurd (Finset.mem_univ α₀) h
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hcore0 : td.core = 0 := funext fun α => by rw [hα_uniq α]; exact hc0
    have hj0 : Fin m := ⟨0, hm0⟩
    have hrk := td.core_rank hj0
    rw [hr1 hj0] at hrk
    have hM0 : modeUnfold hj0 td.core = 0 := by ext a b; simp [modeUnfold, hcore0]
    have hrk0 : modeRank hj0 td.core = 0 := by
      simp [modeRank, matRank, hM0]
    omega
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  -- Show ker(modeUnfold j td.core) = ⊥, hence projRowsKer = 0 and secondFundFormCorePart = 0
  have hcore_part_zero : ∀ (ga gb : TangentGauge td) (j : Fin m),
      secondFundFormCorePart td ga gb j = 0 := by
    intro ga gb j
    let β₀ : ModeComplIdx r j := fun k => z k.1
    have hβ_uniq : ∀ β : ModeComplIdx r j, β = β₀ := fun β => funext fun k => hz_uniq k.1 (β k)
    have hker_zero : ∀ (q : ModeComplIdx r j → ℝ), (modeUnfold j td.core).mulVec q = 0 → q = 0 := by
      intro q hq
      have h0 := congrFun hq (z j)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single β₀] at h0
      · have hjoin : joinIdx j (z j) β₀ = α₀ := hα_uniq _
        simp only [modeUnfold, hjoin] at h0
        have hq0 : q β₀ = 0 := (mul_eq_zero.mp h0).resolve_left hc_ne
        ext β; rw [hβ_uniq β]; exact hq0
      · intro β _ hne; exact absurd (hβ_uniq β) hne
      · intro h; exact absurd (Finset.mem_univ β₀) h
    have hproj0 : ∀ M, projRowsKer td j M = 0 := fun M => by
      ext a β
      have hq0 := hker_zero (projRowsKer td j M a) (projRowsKer_mem_ker td j M a)
      exact congrFun hq0 β
    ext idx
    simp [secondFundFormCorePart, hproj0, modeFold]
  -- Simplify secondFundFormGauge to sum over unordered pairs j < ℓ
  let B : TangentGauge td → TangentGauge td → Fin m → Fin m → Tensor d := fun ga gb j ℓ =>
    secondFundFormFactorPart td ga gb j ℓ + secondFundFormFactorPart td ga gb ℓ j
  have hII_decomp : ∀ ga gb : TangentGauge td,
      secondFundFormGauge td ga gb =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B ga gb j ℓ := by
    intro ga gb
    rw [secondFundFormGauge, Finset.sum_eq_zero fun j _ => hcore_part_zero ga gb j, zero_add]
    have hsplit_er : ∀ j : Fin m,
        ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td ga gb j ℓ =
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), secondFundFormFactorPart td ga gb j ℓ) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td ga gb j ℓ) := by
      intro j
      have hdisj : Disjoint (Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ => ℓ < j)) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Finset.univ.filter (fun ℓ => j < ℓ) ∪ Finset.univ.filter (fun ℓ => ℓ < j) =
          Finset.univ.erase j := by
        ext ℓ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
        exact ⟨fun h => by rcases h with h | h <;> [exact ne_of_gt h; exact ne_of_lt h],
          fun h => lt_or_gt_of_ne h.symm⟩
      rw [← hunion, Finset.sum_union hdisj]
    simp_rw [hsplit_er, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td ga gb j ℓ =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), secondFundFormFactorPart td ga gb ℓ j := by
      calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td ga gb j ℓ
          = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ < j then secondFundFormFactorPart td ga gb j ℓ else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ < j then secondFundFormFactorPart td ga gb j ℓ else 0 :=
            Finset.sum_comm
        _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.filter (fun j => ℓ < j), secondFundFormFactorPart td ga gb j ℓ :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib).symm
  -- Pairwise orthogonality of B blocks across distinct pairs {j, ℓ} ≠ {j', ℓ'}
  have hB_orth : ∀ (ga gb gc gd : TangentGauge td) (j ℓ j' ℓ' : Fin m),
      j < ℓ → j' < ℓ' → (j ≠ j' ∨ ℓ ≠ ℓ') → frobInner (B ga gb j ℓ) (B gc gd j' ℓ') = 0 := by
    intro ga gb gc gd j ℓ j' ℓ' hjℓ hj'ℓ' hne
    have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
      by_cases h1 : j = j'
      · subst h1; exact Or.inr ⟨ne_of_gt hjℓ, hne.resolve_left (not_not.mpr rfl)⟩
      · by_cases h2 : j = ℓ'
        · subst h2; exact Or.inr ⟨ne_of_gt (lt_trans hj'ℓ' hjℓ), ne_of_gt hjℓ⟩
        · exact Or.inl ⟨h1, h2⟩
    have hFF : ∀ (gx gy gz gw : TangentGauge td) (a b p q : Fin m), a ≠ b → p ≠ q →
        ((a ≠ p ∧ a ≠ q) ∨ (b ≠ p ∧ b ≠ q)) →
        frobInner (secondFundFormFactorPart td gx gy a b) (secondFundFormFactorPart td gz gw p q) = 0 := by
      intro gx gy gz gw a b p q hab hpq hp
      rcases hp with ⟨hap, haq⟩ | ⟨hbp, hbq⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ a ?_
        rw [Function.update_of_ne hab, Function.update_self, Function.update_of_ne haq, Function.update_of_ne hap]
        have hT := congrArg Matrix.transpose (gx.orth a); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ b ?_
        rw [Function.update_self, Function.update_of_ne hbq, Function.update_of_ne hbp]
        have hT := congrArg Matrix.transpose (gy.orth b); simpa [Matrix.transpose_mul] using hT
    simp only [B, frobInner_add_left, frobInner_add_right]
    rw [hFF ga gb gc gd j ℓ j' ℓ' (ne_of_lt hjℓ) (ne_of_lt hj'ℓ') hex,
        hFF ga gb gc gd j ℓ ℓ' j' (ne_of_lt hjℓ) (ne_of_gt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩]),
        hFF ga gb gc gd ℓ j j' ℓ' (ne_of_gt hjℓ) (ne_of_lt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩]),
        hFF ga gb gc gd ℓ j ℓ' j' (ne_of_gt hjℓ) (ne_of_gt hj'ℓ') (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩])]
    ring
  -- Define vector norms and inner products in each mode j:
  let v : ∀ j : Fin m, Fin (d j) → ℝ := fun j a => g₁.dFactor j a (z j)
  let w : ∀ j : Fin m, Fin (d j) → ℝ := fun j a => g₂.dFactor j a (z j)
  let xv : Fin m → ℝ := fun j => ∑ a : Fin (d j), v j a ^ 2
  let yw : Fin m → ℝ := fun j => ∑ a : Fin (d j), w j a ^ 2
  let ip : Fin m → ℝ := fun j => ∑ a : Fin (d j), v j a * w j a
  have hxv_nn : ∀ j, 0 ≤ xv j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hyw_nn : ∀ j, 0 ≤ yw j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hip_cs : ∀ j, ip j ^ 2 ≤ xv j * yw j := fun j =>
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ (v j) (w j)
  -- Norm constraint from ‖V‖² = 1 and ‖W‖² = 1: c² ∑ xv ≤ 1 and c² ∑ yw ≤ 1
  have hmat_eq : ∀ (g : TangentGauge td) (j : Fin m),
      matFrobSq (g.dFactor j * modeUnfold j td.core) = c ^ 2 * ∑ a : Fin (d j), (g.dFactor j a (z j)) ^ 2 := by
    intro g j
    let β₀ : ModeComplIdx r j := fun k => z k.1
    have hβ_uniq : ∀ β : ModeComplIdx r j, β = β₀ := fun β => funext fun k => hz_uniq k.1 (β k)
    simp only [matFrobSq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single β₀, Finset.sum_eq_single (z j)]
    · have hjoin : joinIdx j (z j) β₀ = α₀ := hα_uniq _
      simp only [modeUnfold, hjoin]; ring
    · intro α _ hne; exact absurd (hz_uniq j α) hne
    · intro h; exact absurd (Finset.mem_univ (z j)) h
    · intro β _ hne; exact absurd (hβ_uniq β) hne
    · intro h; exact absurd (Finset.mem_univ β₀) h
  have hsum_xv : c ^ 2 * ∑ j : Fin m, xv j ≤ 1 := by
    have hV := frobNormSq_gaugeToTangent td g₁
    rw [hV1] at hV
    simp_rw [hmat_eq g₁, ← Finset.mul_sum] at hV
    linarith [frobNormSq_nonneg g₁.dCore]
  have hsum_yw : c ^ 2 * ∑ j : Fin m, yw j ≤ 1 := by
    have hW := frobNormSq_gaugeToTangent td g₂
    rw [hW1] at hW
    simp_rw [hmat_eq g₂, ← Finset.mul_sum] at hW
    linarith [frobNormSq_nonneg g₂.dCore]
  -- Exact inner product of two factor parts on the SAME pair {j, ℓ} (j < ℓ)
  have hF_inner : ∀ (ga gb gc gd : TangentGauge td) (j ℓ : Fin m), j ≠ ℓ →
      frobInner (secondFundFormFactorPart td ga gb j ℓ) (secondFundFormFactorPart td gc gd j ℓ) =
        c ^ 2 * (∑ a : Fin (d j), ga.dFactor j a (z j) * gc.dFactor j a (z j)) *
          (∑ b : Fin (d ℓ), gb.dFactor ℓ b (z ℓ) * gd.dFactor ℓ b (z ℓ)) := by
    intro ga gb gc gd j ℓ hjℓ
    rw [secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd,
      Finset.sum_eq_single α₀]
    · rw [Finset.sum_eq_single α₀]
      · have hprod_split :
            ∏ k : Fin m, ((Function.update (Function.update td.factor j (ga.dFactor j)) ℓ (gb.dFactor ℓ) k)ᵀ *
              Function.update (Function.update td.factor j (gc.dFactor j)) ℓ (gd.dFactor ℓ) k) (α₀ k) (α₀ k) =
            (((ga.dFactor j)ᵀ * gc.dFactor j) (z j) (z j)) *
            (((gb.dFactor ℓ)ᵀ * gd.dFactor ℓ) (z ℓ) (z ℓ)) := by
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjℓ.symm, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
            Function.update_of_ne hjℓ, Function.update_self, Function.update_self,
            Function.update_of_ne hjℓ, Function.update_self, Function.update_self, ← mul_assoc]
          have hrest : ∏ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update td.factor j (ga.dFactor j)) ℓ (gb.dFactor ℓ) k)ᵀ *
                Function.update (Function.update td.factor j (gc.dFactor j)) ℓ (gd.dFactor ℓ) k) (α₀ k) (α₀ k) = 1 :=
            Finset.prod_eq_one fun k hk => by
              have hkℓ := (Finset.mem_erase.mp hk).1
              have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj,
                Function.update_of_ne hkℓ, Function.update_of_ne hkj, td.orthonormal k, Matrix.one_apply_eq]
          rw [hrest, mul_one]
        rw [hprod_split]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, c]; ring
      · intro β _ hne; exact absurd (hα_uniq β) hne
      · intro h; exact absurd (Finset.mem_univ α₀) h
    · intro α _ hne; exact absurd (hα_uniq α) hne
    · intro h; exact absurd (Finset.mem_univ α₀) h
  -- Compute exact Gauss-equation block contribution for each j < ℓ
  have hB_same : ∀ (ga gb : TangentGauge td) (j ℓ : Fin m), j < ℓ →
      secondFundFormFactorPart td ga gb ℓ j = secondFundFormFactorPart td gb ga j ℓ := fun ga gb j ℓ hjℓ => by
    simp only [secondFundFormFactorPart]; congr 1; exact Function.update_comm (ne_of_gt hjℓ) _ _ _
  have hK_block : ∀ (j ℓ : Fin m), j < ℓ →
      frobInner (B g₁ g₁ j ℓ) (B g₂ g₂ j ℓ) - frobNormSq (B g₁ g₂ j ℓ) =
        c ^ 2 * (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) := by
    intro j ℓ hjℓ
    have h1 : frobInner (B g₁ g₁ j ℓ) (B g₂ g₂ j ℓ) = 4 * c ^ 2 * ip j * ip ℓ := by
      simp only [B, hB_same g₁ g₁ j ℓ hjℓ, hB_same g₂ g₂ j ℓ hjℓ, frobInner_add_left, frobInner_add_right,
        hF_inner g₁ g₁ g₂ g₂ j ℓ (ne_of_lt hjℓ)]
      dsimp only [ip, v, w]; ring
    have h2 : frobNormSq (B g₁ g₂ j ℓ) = c ^ 2 * (xv j * yw ℓ + yw j * xv ℓ + 2 * ip j * ip ℓ) := by
      simp only [frobNormSq, B, hB_same g₁ g₂ j ℓ hjℓ, frobInner_add_left, frobInner_add_right,
        hF_inner g₁ g₂ g₁ g₂ j ℓ (ne_of_lt hjℓ), hF_inner g₂ g₁ g₂ g₁ j ℓ (ne_of_lt hjℓ),
        hF_inner g₁ g₂ g₂ g₁ j ℓ (ne_of_lt hjℓ), hF_inner g₂ g₁ g₁ g₂ j ℓ (ne_of_lt hjℓ)]
      have hcomm_j : (∑ a : Fin (d j), g₂.dFactor j a (z j) * g₁.dFactor j a (z j)) = ip j :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hcomm_ℓ : (∑ b : Fin (d ℓ), g₂.dFactor ℓ b (z ℓ) * g₁.dFactor ℓ b (z ℓ)) = ip ℓ :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      have hsq_vj : (∑ a : Fin (d j), g₁.dFactor j a (z j) * g₁.dFactor j a (z j)) = xv j :=
        Finset.sum_congr rfl fun a _ => (sq _).symm
      have hsq_wj : (∑ a : Fin (d j), g₂.dFactor j a (z j) * g₂.dFactor j a (z j)) = yw j :=
        Finset.sum_congr rfl fun a _ => (sq _).symm
      have hsq_vℓ : (∑ b : Fin (d ℓ), g₁.dFactor ℓ b (z ℓ) * g₁.dFactor ℓ b (z ℓ)) = xv ℓ :=
        Finset.sum_congr rfl fun b _ => (sq _).symm
      have hsq_wℓ : (∑ b : Fin (d ℓ), g₂.dFactor ℓ b (z ℓ) * g₂.dFactor ℓ b (z ℓ)) = yw ℓ :=
        Finset.sum_congr rfl fun b _ => (sq _).symm
      rw [hcomm_j, hcomm_ℓ, hsq_vj, hsq_wj, hsq_vℓ, hsq_wℓ]
      dsimp only [ip, v, w]; ring
    rw [h1, h2]; ring
  -- Sum over all j < ℓ via block orthogonality
  have hinner_orth : ∀ (ga gb gc gd : TangentGauge td),
      frobInner (secondFundFormGauge td ga gb) (secondFundFormGauge td gc gd) =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobInner (B ga gb j ℓ) (B gc gd j ℓ) := by
    intro ga gb gc gd
    rw [hII_decomp ga gb, hII_decomp gc gd, frobInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hjℓ : j < ℓ := (Finset.mem_filter.mp hℓ).2
    rw [frobInner_sum_right, Finset.sum_eq_single j]
    · rw [frobInner_sum_right, Finset.sum_eq_single ℓ]
      · intro ℓ' hℓ' hne; exact hB_orth ga gb gc gd j ℓ j ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inr hne.symm)
      · intro h; exact absurd hℓ h
    · intro j' _ hj'j
      rw [frobInner_sum_right]
      exact Finset.sum_eq_zero fun ℓ' hℓ' =>
        hB_orth ga gb gc gd j ℓ j' ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inl hj'j.symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hK_eq : sectionalCurvature r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      c ^ 2 * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) := by
    rw [sectionalCurvature,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₁ g₁,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₂ g₂,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₁ g₂,
      hinner_orth g₁ g₁ g₂ g₂, frobNormSq, hinner_orth g₁ g₂ g₁ g₂,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    exact hK_block j ℓ (Finset.mem_filter.mp hℓ).2
  rw [hK_eq, hT₀_norm]
  constructor
  · -- Lower bound: -1 / c² ≤ K
    have hsum_id : 2 * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
        2 * ((∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) - (∑ j : Fin m, ip j) ^ 2 -
          ∑ j : Fin m, (xv j * yw j - ip j ^ 2)) := by
      have hfull : ∑ j : Fin m, ∑ ℓ : Fin m, (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          2 * (∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) - 2 * (∑ j : Fin m, ip j) ^ 2 := by
        have h1 : ∀ j ℓ : Fin m, xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ =
            xv j * yw ℓ + yw j * xv ℓ - 2 * (ip j * ip ℓ) := fun j ℓ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hpart : ∀ j : Fin m, ∑ ℓ : Fin m, (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          (2 * (xv j * yw j - ip j ^ 2)) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) := by
        intro j
        have hd1 : Disjoint ({j} : Finset (Fin m)) (Finset.univ.filter (fun ℓ => j < ℓ)) := by simp
        have hd2 : Disjoint ({j} ∪ Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ => ℓ < j)) := by
          rw [Finset.disjoint_left]; intro ℓ h1 h2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with rfl | hlt
          · exact lt_irrefl _ h2
          · exact lt_asymm hlt h2
        have hun : ({j} ∪ Finset.univ.filter (fun ℓ => j < ℓ)) ∪ Finset.univ.filter (fun ℓ => ℓ < j) = Finset.univ := by
          ext ℓ; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy ℓ j with h | rfl | h
          · exact Or.inr h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
        conv_lhs => rw [← hun]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        congr 2; ring
      have hsym : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) := by
        calc _ = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ < j then (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) else 0 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
          _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ < j then (xv ℓ * yw j + yw ℓ * xv j - 2 * ip ℓ * ip j) else 0 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
          _ = _ := Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
      simp_rw [hpart, Finset.sum_add_distrib] at hfull
      rw [hsym, ← Finset.mul_sum] at hfull
      linarith
    have hdiag_nn : 0 ≤ ∑ j : Fin m, (xv j * yw j - ip j ^ 2) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hip_cs j)
    have hupper : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) ≤ (∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) := by
      nlinarith only [hsum_id, hdiag_nn, sq_nonneg (∑ j : Fin m, ip j)]
    have hneg_eq : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) =
        -(∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    have hprod_le : c ^ 2 * ((∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ)) ≤ 1 / c ^ 2 := by
      have h1 : (c ^ 2 * ∑ j : Fin m, xv j) * (c ^ 2 * ∑ ℓ : Fin m, yw ℓ) ≤ 1 := by
        have hx0 : 0 ≤ c ^ 2 * ∑ j : Fin m, xv j := mul_nonneg hc2_pos.le (Finset.sum_nonneg fun j _ => hxv_nn j)
        have hy0 : 0 ≤ c ^ 2 * ∑ ℓ : Fin m, yw ℓ := mul_nonneg hc2_pos.le (Finset.sum_nonneg fun ℓ _ => hyw_nn ℓ)
        nlinarith only [hsum_xv, hsum_yw, hx0, hy0]
      rw [le_div_iff₀ hc2_pos]
      nlinarith only [h1]
    have hmul := mul_le_mul_of_nonneg_left hupper hc2_pos.le
    rw [hneg_eq, mul_neg]
    linarith
  · -- Upper bound: K ≤ 0 (every pair block is ≤ 0 by Cauchy–Schwarz + AM–GM)
    have hblock_nonpos : ∀ j ℓ : Fin m, 2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ ≤ 0 := fun j ℓ => by
      have h1 : (ip j * ip ℓ) ^ 2 ≤ (xv j * yw ℓ) * (yw j * xv ℓ) := by
        have hm := mul_le_mul (hip_cs j) (hip_cs ℓ) (sq_nonneg _) (mul_nonneg (hxv_nn j) (hyw_nn j))
        linarith [show (ip j * ip ℓ) ^ 2 = ip j ^ 2 * ip ℓ ^ 2 by ring,
          show (xv j * yw ℓ) * (yw j * xv ℓ) = (xv j * yw j) * (xv ℓ * yw ℓ) by ring]
      have ham : 4 * ((xv j * yw ℓ) * (yw j * xv ℓ)) ≤ (xv j * yw ℓ + yw j * xv ℓ) ^ 2 := by
        nlinarith only [sq_nonneg (xv j * yw ℓ - yw j * xv ℓ)]
      have hsum_nn : 0 ≤ xv j * yw ℓ + yw j * xv ℓ :=
        add_nonneg (mul_nonneg (hxv_nn j) (hyw_nn ℓ)) (mul_nonneg (hyw_nn j) (hxv_nn ℓ))
      nlinarith only [h1, ham, hsum_nn]
    exact mul_nonpos_of_nonneg_of_nonpos hc2_pos.le
      (Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun ℓ _ => hblock_nonpos j ℓ)

/-! ### Helper for Computing `sigmaMin` of Isotropic-Core Tucker Tensors -/

lemma sigmaMin_eq_of_core_gram {m : ℕ} {d r : Fin m → ℕ} (hm : 0 < m)
    (hr1 : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (td : TuckerDecomp r T₀) {s : ℝ} (hs : 0 < s)
    (hgram : ∀ j : Fin m, modeUnfold j td.core * (modeUnfold j td.core)ᵀ = (s ^ 2) • 1) :
    sigmaMin hm T₀ = s := by
  have hmode : ∀ j : Fin m, modeMinSV j T₀ = s := by
    intro j
    have hUnfold : modeUnfold j T₀ = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    let S := { x : ℝ | ∃ u : Fin (d j) → ℝ,
      u ∈ LinearMap.range (modeUnfold j T₀).mulVecLin ∧
      (∑ i, u i ^ 2 = 1) ∧
      x = Real.sqrt (∑ b, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2) }
    have hS_eq : S = {s} := by
      ext x; simp only [S, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, ⟨w, hw⟩, hu1, rfl⟩
        -- u = td.factor j * v where v = (C_(j) * K_jᵀ) w
        let v : Fin (r j) → ℝ := (modeUnfold j td.core * (kronCompl j td.factor)ᵀ).mulVec w
        have huv : u = (td.factor j).mulVec v := by
          rw [← hw]; change (modeUnfold j T₀).mulVec w = _; rw [hUnfold, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hv1 : ∑ α : Fin (r j), v α ^ 2 = 1 := by
          have hdot : dotProduct ((td.factor j).mulVec v) ((td.factor j).mulVec v) = dotProduct v v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              td.orthonormal j, Matrix.one_mulVec]
          rw [← huv] at hdot
          have hdot' : ∑ i : Fin (d j), u i ^ 2 = ∑ α : Fin (r j), v α ^ 2 := by
            simpa [dotProduct, sq] using hdot
          exact hdot'.symm.trans hu1
        have hMTu : ∑ b : ModeComplIdx d j, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2 = s ^ 2 := by
          have hT : (modeUnfold j T₀)ᵀ = kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
            rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          have hUTu : (td.factor j)ᵀ.mulVec u = v := by
            rw [huv, Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
          have hvec : (modeUnfold j T₀)ᵀ.mulVec u = (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec v) := by
            rw [hT, ← Matrix.mulVec_mulVec, hUTu, ← Matrix.mulVec_mulVec]
          have hdot : dotProduct ((modeUnfold j T₀)ᵀ.mulVec u) ((modeUnfold j T₀)ᵀ.mulVec u) =
              dotProduct v ((modeUnfold j td.core * (modeUnfold j td.core)ᵀ).mulVec v) := by
            rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
          have hv1' : dotProduct v v = 1 := by simpa [dotProduct, sq] using hv1
          rw [hgram j, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv1', mul_one] at hdot
          simpa [dotProduct, sq] using hdot
        rw [hMTu, Real.sqrt_sq hs.le]
      · intro hxs; rw [hxs]
        let e0 : Fin (r j) → ℝ := Pi.single ⟨0, hr1 j⟩ 1
        let u : Fin (d j) → ℝ := (td.factor j).mulVec e0
        -- Show u ∈ range (modeUnfold j T₀) using C_(j) C_(j)ᵀ = s² I
        let w : ModeComplIdx d j → ℝ := (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec ((s ^ 2)⁻¹ • e0))
        have hu_range : u ∈ LinearMap.range (modeUnfold j T₀).mulVecLin := by
          refine ⟨w, ?_⟩
          change (modeUnfold j T₀).mulVec w = u
          rw [hUnfold, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          dsimp only [w, u]
          congr 1
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
            Matrix.mulVec_mulVec, hgram j, Matrix.smul_mulVec, Matrix.one_mulVec,
            smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_smul]
        have hu1 : ∑ i : Fin (d j), u i ^ 2 = 1 := by
          have hdot : dotProduct u u = dotProduct e0 e0 := by
            dsimp only [u]
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              td.orthonormal j, Matrix.one_mulVec]
          have he0 : dotProduct e0 e0 = 1 := by
            simp [dotProduct, e0, Pi.single_apply]
          simpa [dotProduct, sq] using hdot.trans he0
        have hMTu : ∑ b : ModeComplIdx d j, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2 = s ^ 2 := by
          have hT : (modeUnfold j T₀)ᵀ = kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
            rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          have hUTu : (td.factor j)ᵀ.mulVec u = e0 := by
            dsimp only [u]; rw [Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
          have hvec : (modeUnfold j T₀)ᵀ.mulVec u = (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec e0) := by
            rw [hT, ← Matrix.mulVec_mulVec, hUTu, ← Matrix.mulVec_mulVec]
          have hdot : dotProduct ((modeUnfold j T₀)ᵀ.mulVec u) ((modeUnfold j T₀)ᵀ.mulVec u) =
              dotProduct e0 ((modeUnfold j td.core * (modeUnfold j td.core)ᵀ).mulVec e0) := by
            rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
          have he0 : dotProduct e0 e0 = 1 := by simp [dotProduct, e0, Pi.single_apply]
          rw [hgram j, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, he0, mul_one] at hdot
          simpa [dotProduct, sq] using hdot
        exact ⟨u, hu_range, hu1, by rw [hMTu, Real.sqrt_sq hs.le]⟩
    change sInf S = s
    rw [hS_eq, csInf_singleton]
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold sigmaMin
  simp_rw [hmode]
  exact Finset.inf'_const Finset.univ_nonempty s

/-! ### Finite-Sum Equivalences for Order-3 Witnesses -/

private def equivTensorIdx3 (a b c : ℕ) :
    (Fin a × Fin b × Fin c) ≃ TensorIdx (![a, b, c] : Fin 3 → ℕ) where
  toFun p j := match j with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  invFun α := (α 0, α 1, α 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv α := funext fun j => by fin_cases j <;> rfl

private lemma equivTensorIdx3_0 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 0 = p.1 := rfl
private lemma equivTensorIdx3_1 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 1 = p.2.1 := rfl
private lemma equivTensorIdx3_2 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 2 = p.2.2 := rfl

private lemma sum_tensorIdx3 {a b c : ℕ} (f : TensorIdx (![a, b, c] : Fin 3 → ℕ) → ℝ) :
    ∑ α : TensorIdx (![a, b, c] : Fin 3 → ℕ), f α =
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, f (equivTensorIdx3 a b c (i, j, k)) := by
  rw [← Equiv.sum_comp (equivTensorIdx3 a b c), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

private def equivCompl0 (a b c : ℕ) :
    (Fin b × Fin c) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, hk⟩ => absurd rfl hk
    | ⟨⟨1, _⟩, _⟩ => p.1
    | ⟨⟨2, _⟩, _⟩ => p.2
  invFun β := (β ⟨1, by decide⟩, β ⟨2, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · exact absurd rfl hk
    · rfl
    · rfl

private lemma equivCompl0_1 (a b c : ℕ) (p : Fin b × Fin c) :
    equivCompl0 a b c p ⟨1, by decide⟩ = p.1 := rfl
private lemma equivCompl0_2 (a b c : ℕ) (p : Fin b × Fin c) :
    equivCompl0 a b c p ⟨2, by decide⟩ = p.2 := rfl

private lemma sum_compl0 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0, f β =
    ∑ j : Fin b, ∑ k : Fin c, f (equivCompl0 a b c (j, k)) := by
  rw [← Equiv.sum_comp (equivCompl0 a b c), Fintype.sum_prod_type]

private def equivCompl1 (a b c : ℕ) :
    (Fin a × Fin c) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, hk⟩ => absurd rfl hk
    | ⟨⟨2, _⟩, _⟩ => p.2
  invFun β := (β ⟨0, by decide⟩, β ⟨2, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · rfl
    · exact absurd rfl hk
    · rfl

private lemma equivCompl1_0 (a b c : ℕ) (p : Fin a × Fin c) :
    equivCompl1 a b c p ⟨0, by decide⟩ = p.1 := rfl
private lemma equivCompl1_2 (a b c : ℕ) (p : Fin a × Fin c) :
    equivCompl1 a b c p ⟨2, by decide⟩ = p.2 := rfl

private lemma sum_compl1 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1, f β =
    ∑ i : Fin a, ∑ k : Fin c, f (equivCompl1 a b c (i, k)) := by
  rw [← Equiv.sum_comp (equivCompl1 a b c), Fintype.sum_prod_type]

private def equivCompl2 (a b c : ℕ) :
    (Fin a × Fin b) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, _⟩ => p.2
    | ⟨⟨2, _⟩, hk⟩ => absurd rfl hk
  invFun β := (β ⟨0, by decide⟩, β ⟨1, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk

private lemma equivCompl2_0 (a b c : ℕ) (p : Fin a × Fin b) :
    equivCompl2 a b c p ⟨0, by decide⟩ = p.1 := rfl
private lemma equivCompl2_1 (a b c : ℕ) (p : Fin a × Fin b) :
    equivCompl2 a b c p ⟨1, by decide⟩ = p.2 := rfl

private lemma sum_compl2 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2, f β =
    ∑ i : Fin a, ∑ j : Fin b, f (equivCompl2 a b c (i, j)) := by
  rw [← Equiv.sum_comp (equivCompl2 a b c), Fintype.sum_prod_type]

private lemma prod_ne_zero_fin3 (f : {k : Fin 3 // k ≠ 0} → ℝ) :
    ∏ k : {k : Fin 3 // k ≠ 0}, f k = f ⟨1, by decide⟩ * f ⟨2, by decide⟩ := by
  have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨k, hk⟩; fin_cases k
    · exact absurd rfl hk
    · simp
    · simp
  rw [huniv, Finset.prod_pair (by decide)]

/-! ### Explicit Witness 1 & Witness 3 on `3 × 3 × 3`, Rank `r = (2, 2, 2)` (`T₀ = e_{000} + e_{111}`) -/

private def diagCore3 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
  fun α => if (α 0).val = (α 1).val ∧ (α 1).val = (α 2).val then 1 else 0

private def truncId32 (j : Fin 3) : Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if a.val = α.val then 1 else 0

private def diagTensor3 : Tensor (![3, 3, 3] : Fin 3 → ℕ) :=
  tuckerProd diagCore3 truncId32

private lemma diagCore3_gram (j : Fin 3) :
    modeUnfold j diagCore3 * (modeUnfold j diagCore3)ᵀ = (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) _ ℝ) := by
  have h0 : modeUnfold 0 diagCore3 * (modeUnfold 0 diagCore3)ᵀ = (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 0)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl0];
       simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two])
  have h1 : modeUnfold 1 diagCore3 * (modeUnfold 1 diagCore3)ᵀ = (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 1)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl1];
       simp [joinIdx, equivCompl1_0, equivCompl1_2, Fin.sum_univ_two])
  have h2 : modeUnfold 2 diagCore3 * (modeUnfold 2 diagCore3)ᵀ = (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 2)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl2];
       simp [joinIdx, equivCompl2_0, equivCompl2_1, Fin.sum_univ_two])
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma truncId32_orth (j : Fin 3) : (truncId32 j)ᵀ * truncId32 j = 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, truncId32, Fin.sum_univ_three]

private lemma diagTensor3_mem : diagTensor3 ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) := by
  intro j
  have hUnf : modeUnfold j diagTensor3 = truncId32 j * modeUnfold j diagCore3 * (kronCompl j truncId32)ᵀ :=
    modeUnfold_tuckerProd diagCore3 truncId32 j
  have hsurj : Function.Surjective (modeUnfold j diagCore3).mulVecLin := by
    intro v
    refine ⟨(modeUnfold j diagCore3)ᵀ.mulVec v, ?_⟩
    change (modeUnfold j diagCore3).mulVec ((modeUnfold j diagCore3)ᵀ.mulVec v) = v
    rw [Matrix.mulVec_mulVec, diagCore3_gram j, one_smul, Matrix.one_mulVec]
  have hcrk : modeRank j diagCore3 = (![2, 2, 2] : Fin 3 → ℕ) j := by
    rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hback : modeUnfold j diagCore3 = (truncId32 j)ᵀ * modeUnfold j diagTensor3 * kronCompl j truncId32 := by
    rw [hUnf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, truncId32_orth j, Matrix.one_mul,
      Matrix.mul_assoc, kronCompl_transpose_mul_self j truncId32 truncId32_orth, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [modeRank, hUnf]
    exact le_trans (matRank_mul_le_left _ _) (le_trans (matRank_mul_le_right _ _) (by rw [← modeRank, hcrk]))
  · rw [← hcrk, modeRank, hback]
    exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)

private def diagTD3 : TuckerDecomp (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 :=
  { core := diagCore3
    factor := truncId32
    orthonormal := truncId32_orth
    core_rank := fun j => by
      have hsurj : Function.Surjective (modeUnfold j diagCore3).mulVecLin := by
        intro v
        refine ⟨(modeUnfold j diagCore3)ᵀ.mulVec v, ?_⟩
        change (modeUnfold j diagCore3).mulVec ((modeUnfold j diagCore3)ᵀ.mulVec v) = v
        rw [Matrix.mulVec_mulVec, diagCore3_gram j, one_smul, Matrix.one_mulVec]
      rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
    reconstruct := rfl }

/-- **Explicit Breakdown of Non-Positive Sectional Curvature (`K > 0`) at General Multilinear Rank:**
On `M_{(2,2,2)} ⊂ ℝ^{3×3×3}` at `T₀ = e_{000} + e_{111}` (`σ_min(T₀) = 1`), there exist explicit
orthonormal tangent vectors `V, W ∈ T_{T₀} M_{(2,2,2)}` whose sectional curvature is strictly positive:
`K_{T₀}(V, W) = +1 / σ_min(T₀)² > 0`, arising from the purely general-rank `H_1` core-factor coupling. -/
theorem positive_sectionalCurvature_witness :
    ∃ (T₀ V W : Tensor (![3, 3, 3] : Fin 3 → ℕ)),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      frobNormSq V = 1 ∧ frobNormSq W = 1 ∧ frobInner V W = 0 ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W =
        1 / sigmaMin (by omega : 0 < 3) T₀ ^ 2 ∧
      0 < sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let dC1 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
    fun α => if (α 0).val = 0 ∧ (α 1).val = 0 ∧ (α 2).val = 1 then s else 0
  let dC2 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
    fun α => if (α 0).val = 1 ∧ (α 1).val = 0 ∧ (α 2).val = 1 then s else 0
  let dU1 : ∀ j : Fin 3, Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
    fun j a α => if j.val = 0 ∧ a.val = 2 ∧ α.val = 0 then s else 0
  let dU2 : ∀ j : Fin 3, Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
    fun j a α => if j.val = 0 ∧ a.val = 2 ∧ α.val = 1 then s else 0
  let gV : TangentGauge diagTD3 :=
    ⟨dC1, dU1, fun j => by
      fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, diagTD3, truncId32, dU1, Fin.sum_univ_three]⟩
  let gW : TangentGauge diagTD3 :=
    ⟨dC2, dU2, fun j => by
      fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, diagTD3, truncId32, dU2, Fin.sum_univ_three]⟩
  let V := gaugeToTangent diagTD3 gV
  let W := gaugeToTangent diagTD3 gW
  have hsmin : sigmaMin hm0 diagTensor3 = 1 :=
    sigmaMin_eq_of_core_gram hm0 hr1 diagTD3 one_pos fun j => by
      simpa [diagTD3] using diagCore3_gram j
  have hV_mem : V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 diagTensor3_mem diagTD3]; exact ⟨gV, rfl⟩
  have hW_mem : W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 diagTensor3_mem diagTD3]; exact ⟨gW, rfl⟩
  -- Norm & orthogonality of V, W via frobNormSq_gaugeToTangent and direct evaluation
  have hV_norm : frobNormSq V = 1 := by
    rw [frobNormSq_gaugeToTangent diagTD3 gV]
    have h1 : frobNormSq gV.dCore = s ^ 2 := by
      simp only [frobNormSq, frobInner, gV, dC1]; rw [sum_tensorIdx3]
      simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two, sq]
    have h2 : ∑ j : Fin 3, matFrobSq (gV.dFactor j * modeUnfold j diagTD3.core) = s ^ 2 := by
      rw [Fin.sum_univ_three]
      have hm0_val : matFrobSq (gV.dFactor 0 * modeUnfold 0 diagTD3.core) = s ^ 2 := by
        simp only [matFrobSq, Matrix.mul_apply, gV, dU1, diagTD3, modeUnfold, diagCore3]
        simp_rw [sum_compl0]
        simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_three, Fin.sum_univ_two]
      have hm1_val : matFrobSq (gV.dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
        simp [matFrobSq, Matrix.mul_apply, gV, dU1]
      have hm2_val : matFrobSq (gV.dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
        simp [matFrobSq, Matrix.mul_apply, gV, dU1]
      rw [hm0_val, hm1_val, hm2_val]; ring
    rw [h1, h2, hs2]; norm_num
  have hW_norm : frobNormSq W = 1 := by
    rw [frobNormSq_gaugeToTangent diagTD3 gW]
    have h1 : frobNormSq gW.dCore = s ^ 2 := by
      simp only [frobNormSq, frobInner, gW, dC2]; rw [sum_tensorIdx3]
      simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two, sq]
    have h2 : ∑ j : Fin 3, matFrobSq (gW.dFactor j * modeUnfold j diagTD3.core) = s ^ 2 := by
      rw [Fin.sum_univ_three]
      have hm0_val : matFrobSq (gW.dFactor 0 * modeUnfold 0 diagTD3.core) = s ^ 2 := by
        simp only [matFrobSq, Matrix.mul_apply, gW, dU2, diagTD3, modeUnfold, diagCore3]
        simp_rw [sum_compl0]
        simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_three, Fin.sum_univ_two]
      have hm1_val : matFrobSq (gW.dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
        simp [matFrobSq, Matrix.mul_apply, gW, dU2]
      have hm2_val : matFrobSq (gW.dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
        simp [matFrobSq, Matrix.mul_apply, gW, dU2]
      rw [hm0_val, hm1_val, hm2_val]; ring
    rw [h1, h2, hs2]; norm_num
  have hVW_orth : frobInner V W = 0 := by
    have hsum : frobNormSq (V + W) = 2 := by
      have hVW_eq : V + W = gaugeToTangent diagTD3 (gV.add gW) := (gaugeToTangent_add diagTD3 gV gW).symm
      rw [hVW_eq, frobNormSq_gaugeToTangent diagTD3 (gV.add gW)]
      have h1 : frobNormSq (gV.add gW).dCore = 2 * s ^ 2 := by
        simp only [frobNormSq, frobInner, TangentGauge.add, gV, gW, dC1, dC2, Pi.add_apply]
        rw [sum_tensorIdx3]
        simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two]; ring
      have h2 : ∑ j : Fin 3, matFrobSq ((gV.add gW).dFactor j * modeUnfold j diagTD3.core) = 2 * s ^ 2 := by
        rw [Fin.sum_univ_three]
        have hm0_val : matFrobSq ((gV.add gW).dFactor 0 * modeUnfold 0 diagTD3.core) = 2 * s ^ 2 := by
          simp only [matFrobSq, Matrix.mul_apply, TangentGauge.add, Matrix.add_apply, gV, gW, dU1, dU2,
            diagTD3, modeUnfold, diagCore3]
          simp_rw [sum_compl0]
          simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_three, Fin.sum_univ_two]; ring
        have hm1_val : matFrobSq ((gV.add gW).dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
          simp [matFrobSq, Matrix.mul_apply, TangentGauge.add, gV, gW, dU1, dU2]
        have hm2_val : matFrobSq ((gV.add gW).dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
          simp [matFrobSq, Matrix.mul_apply, TangentGauge.add, gV, gW, dU1, dU2]
        rw [hm0_val, hm1_val, hm2_val]; ring
      rw [h1, h2, hs2]; norm_num
    rw [frobNormSq_add, hV_norm, hW_norm] at hsum; linarith
  -- Compute II(V, V) = II(W, W) = e_{2, 0, 1} and II(V, W) = 0!
  let e201 : Tensor (![3, 3, 3] : Fin 3 → ℕ) :=
    fun idx => if (idx 0).val = 2 ∧ (idx 1).val = 0 ∧ (idx 2).val = 1 then 1 else 0
  have hfac_zero : ∀ (ga gb : TangentGauge diagTD3)
      (ha : ∀ j : Fin 3, j ≠ 0 → ga.dFactor j = 0) (hb : ∀ j : Fin 3, j ≠ 0 → gb.dFactor j = 0)
      (j ℓ : Fin 3), ℓ ≠ j → secondFundFormFactorPart diagTD3 ga gb j ℓ = 0 := by
    intro ga gb ha hb j ℓ hℓj
    by_cases hj : j = 0
    · subst hj; simp [secondFundFormFactorPart, hb ℓ hℓj, tuckerProd_update_zero]
    · simp only [secondFundFormFactorPart]
      rw [Function.update_comm hℓj.symm, ha j hj]; exact tuckerProd_update_zero _ _ _
  have hcore_ne0 : ∀ (ga gb : TangentGauge diagTD3)
      (ha : ∀ j : Fin 3, j ≠ 0 → ga.dFactor j = 0) (hb : ∀ j : Fin 3, j ≠ 0 → gb.dFactor j = 0)
      (j : Fin 3), j ≠ 0 → secondFundFormCorePart diagTD3 ga gb j = 0 := by
    intro ga gb ha hb j hj
    ext idx; simp [secondFundFormCorePart, ha j hj, hb j hj, projRowsKer_zero, modeFold]
  have hga_z : ∀ j : Fin 3, j ≠ 0 → gV.dFactor j = 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · ext a α; simp [gV, dU1]
    · ext a α; simp [gV, dU1]
  have hgb_z : ∀ j : Fin 3, j ≠ 0 → gW.dFactor j = 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · ext a α; simp [gW, dU2]
    · ext a α; simp [gW, dU2]
  have hM_VV : gV.dFactor 0 * modeUnfold 0 gV.dCore + gV.dFactor 0 * modeUnfold 0 gV.dCore =
      fun a β => if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply, gV, dU1, dC1, modeUnfold]
    have hsum : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 0 then s else 0) *
        (if (joinIdx 0 x β 0).val = 0 ∧ (joinIdx 0 x β 1).val = 0 ∧ (joinIdx 0 x β 2).val = 1 then s else 0) =
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then s ^ 2 else 0 := by
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0))]
      · simp only [joinIdx_self, joinIdx_ne 0 _ _ (by decide : (1 : Fin 3) ≠ 0),
          joinIdx_ne 0 _ _ (by decide : (2 : Fin 3) ≠ 0), Fin.val_zero, true_and]
        by_cases h1 : a.val = 2 <;> by_cases h2 : (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 <;>
          simp [h1, h2, sq]
      · intro x _ hx
        have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
        simp [hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    split_ifs <;> linarith [hs2]
  have hM_WW : gW.dFactor 0 * modeUnfold 0 gW.dCore + gW.dFactor 0 * modeUnfold 0 gW.dCore =
      fun a β => if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply, gW, dU2, dC2, modeUnfold]
    have hsum : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 1 then s else 0) *
        (if (joinIdx 0 x β 0).val = 1 ∧ (joinIdx 0 x β 1).val = 0 ∧ (joinIdx 0 x β 2).val = 1 then s else 0) =
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then s ^ 2 else 0 := by
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0))]
      · simp only [joinIdx_self, joinIdx_ne 0 _ _ (by decide : (1 : Fin 3) ≠ 0),
          joinIdx_ne 0 _ _ (by decide : (2 : Fin 3) ≠ 0), Fin.val_zero, true_and]
        by_cases h1 : a.val = 2 <;> by_cases h2 : (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 <;>
          simp [h1, h2, sq]
      · intro x _ hx
        have hx1 : x.val ≠ 1 := fun h => hx (Fin.ext h)
        simp [hx1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    split_ifs <;> linarith [hs2]
  have hM_VW : gW.dFactor 0 * modeUnfold 0 gV.dCore + gV.dFactor 0 * modeUnfold 0 gW.dCore = 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, gV, gW, dU1, dU2, dC1, dC2, modeUnfold]
    have h1 : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 1 then s else 0) *
        (if (joinIdx 0 x β 0).val = 0 ∧ (joinIdx 0 x β 1).val = 0 ∧ (joinIdx 0 x β 2).val = 1 then s else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [joinIdx_self]; by_cases hx : x.val = 1 <;> simp [hx]
    have h2 : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 0 then s else 0) *
        (if (joinIdx 0 x β 0).val = 1 ∧ (joinIdx 0 x β 1).val = 0 ∧ (joinIdx 0 x β 2).val = 1 then s else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [joinIdx_self]; by_cases hx : x.val = 0 <;> simp [hx]
    rw [h1, h2, add_zero]
  have hproj_fixed :
      projRowsKer diagTD3 0 (fun a β => if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0) =
      (fun a β => if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0) := by
    ext a β
    let K := LinearMap.ker (modeUnfold 0 diagTD3.core).mulVecLin
    let row : ModeComplIdx (![2, 2, 2] : Fin 3 → ℕ) 0 → ℝ :=
      fun γ => if a.val = 2 ∧ (γ ⟨1, by decide⟩).val = 0 ∧ (γ ⟨2, by decide⟩).val = 1 then 1 else 0
    have hmem : row ∈ K := by
      change (modeUnfold 0 diagCore3).mulVec row = 0
      ext α; fin_cases α <;>
        (simp only [Matrix.mulVec, dotProduct, modeUnfold, diagCore3, row, Pi.zero_apply];
         rw [sum_compl0]; fin_cases a <;>
           simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two])
    have huniq := (Classical.choose_spec (exists_unique_orthProj K row)).2 row ⟨hmem, fun q _ => by simp⟩
    exact congrFun huniq.symm β
  have hII_VV : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V V = e201 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gV gV, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart diagTD3 gV gV j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ => hfac_zero gV gV hga_z hga_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero, Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gV gV hga_z hga_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [secondFundFormCorePart, hM_VV, hproj_fixed]
    ext idx
    obtain ⟨⟨i0, i1, i2⟩, rfl⟩ := (equivTensorIdx3 3 3 3).surjective idx
    simp only [modeFold, Matrix.mul_apply, Matrix.transpose_apply, diagTD3, kronCompl, truncId32, e201,
      prod_ne_zero_fin3]
    rw [sum_compl0]
    simp only [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, equivCompl0_1, equivCompl0_2,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    by_cases h0 : i0.val = 2 <;> by_cases h1 : i1.val = 0 <;> by_cases h2 : i2.val = 1 <;>
      simp [h0, h1, h2]
  have hII_WW : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 W W = e201 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gW gW, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart diagTD3 gW gW j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ => hfac_zero gW gW hgb_z hgb_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero, Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gW gW hgb_z hgb_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [secondFundFormCorePart, hM_WW, hproj_fixed]
    ext idx
    obtain ⟨⟨i0, i1, i2⟩, rfl⟩ := (equivTensorIdx3 3 3 3).surjective idx
    simp only [modeFold, Matrix.mul_apply, Matrix.transpose_apply, diagTD3, kronCompl, truncId32, e201,
      prod_ne_zero_fin3]
    rw [sum_compl0]
    simp only [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, equivCompl0_1, equivCompl0_2,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    by_cases h0 : i0.val = 2 <;> by_cases h1 : i1.val = 0 <;> by_cases h2 : i2.val = 1 <;>
      simp [h0, h1, h2]
  have hII_VW : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V W = 0 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gV gW, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart diagTD3 gV gW j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ => hfac_zero gV gW hga_z hgb_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero, Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gV gW hga_z hgb_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    ext idx; simp [secondFundFormCorePart, hM_VW, projRowsKer_zero, modeFold]
  have he201_norm : frobNormSq e201 = 1 := by
    simp only [frobNormSq, frobInner, e201]; rw [sum_tensorIdx3]
    simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_three]
  have hK_val : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V W = 1 := by
    rw [sectionalCurvature, hII_VV, hII_WW, hII_VW, (frobNormSq_eq_zero_iff 0).mpr rfl, sub_zero]
    exact he201_norm
  refine ⟨diagTensor3, V, W, diagTensor3_mem, hV_mem, hW_mem, hV_norm, hW_norm, hVW_orth, ?_, ?_⟩
  · rw [hK_val, hsmin]; norm_num
  · rw [hK_val]; norm_num

/-- **Strict Curvature Tightening on Purely Normal Queries (`P_{T₀}(I) = 0`):**
On `M_{(2,2,2)} ⊂ ℝ^{3×3×3}` at `T₀ = e_{000} + e_{111}`, for the purely normal `H_1` query
`I = e_{2, 0, 1}`, the first-order CRLB vanishes identically (`P_{T₀}(I) = 0`), whereas Part II
yields an explicit strictly positive nonasymptotic variance lower bound `c > 0` for every globally
unbiased `L²(P_{T₀})` estimator `g`. -/
theorem strict_curvature_tightening_witness (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ : 0 < σ) :
    ∃ (T₀ I : Tensor (![3, 3, 3] : Fin 3 → ℕ)) (c : ℝ),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      projTangent (![2, 2, 2] : Fin 3 → ℕ) T₀ I = 0 ∧
      0 < c ∧
      ∀ g : Sample (![3, 3, 3] : Fin 3 → ℕ) n → ℝ,
        IsL2 T₀ σ g → IsUnbiased (![2, 2, 2] : Fin 3 → ℕ) I n σ g → c ≤ var T₀ σ g := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hr2 : ∀ j : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) j ≤ (![3, 3, 3] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  obtain ⟨T₀, V, W, hT₀, hV_mem, hW_mem, hV1, _, _, _, hK_pos⟩ := positive_sectionalCurvature_witness
  set I : Tensor (![3, 3, 3] : Fin 3 → ℕ) := secondFundForm (![2, 2, 2] : Fin 3 → ℕ) T₀ V V
  have hI_ne : frobNormSq I ≠ 0 := by
    intro h0
    have hI0 : I = 0 := (frobNormSq_eq_zero_iff I).mp h0
    have hK0 : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W ≤ 0 := by
      rw [sectionalCurvature]; change frobInner I _ - _ ≤ 0
      rw [hI0, frobInner_zero_left, zero_sub]
      exact neg_nonpos.mpr (frobNormSq_nonneg _)
    linarith
  have hI_pos : 0 < frobNormSq I := lt_of_le_of_ne (frobNormSq_nonneg I) (Ne.symm hI_ne)
  have hproj0 : projTangent (![2, 2, 2] : Fin 3 → ℕ) T₀ I = 0 := by
    rw [projTangent, projSubspace_eq_iff]
    exact ⟨Submodule.zero_mem _, fun Z hZ => by
      rw [sub_zero]; exact secondFundForm_orth_tangent hm0 hr1 hT₀ V V hZ⟩
  let denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq I +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq (hadamard V V) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq V + (frobInner V V) ^ 2)
  have hd_pos : (0 : ℝ) < (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) := by
    simp [dStar, Fin.prod_univ_three]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < denom := by
    dsimp only [denom]
    have h1 : 0 < ((n : ℝ) / (σ ^ 2 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq I :=
      mul_pos (by positivity) hI_pos
    have h2 : 0 ≤ (2 * (n : ℝ) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq (hadamard V V) :=
      mul_nonneg (by positivity) (frobNormSq_nonneg _)
    have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) ^ 2)) *
        (frobNormSq V * frobNormSq V + (frobInner V V) ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg V)) (sq_nonneg _))
    linarith
  let c : ℝ := (frobNormSq I) ^ 2 / denom
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hI_pos) hden_pos
  refine ⟨T₀, I, c, hT₀, hproj0, hc_pos, fun g hgL2 hunb => ?_⟩
  have hpart2 := secondOrder_bhattacharyya_crlb (by omega : 2 ≤ 3) hr1 hr2 hT₀ I hn hσ hgL2 hunb hV_mem hV_mem
  rw [hproj0, (frobNormSq_eq_zero_iff 0).mpr rfl, mul_zero, zero_add] at hpart2
  exact hpart2

/-! ### Explicit Witness 2: Failure of Swijsen's `-1 / σ_min²` Lower Bound at General Rank (`4 × 4 × 4, r = (2, 2, 2)`) -/

/-- Complex-Segre core tensor `C^(3)_{a,b,c} = Re(i^{a+b+c})` in `ℝ^{2×2×2}`. -/
private def complexCore3 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
  fun α => if (α 0).val + (α 1).val + (α 2).val = 0 then 1
           else if (α 0).val + (α 1).val + (α 2).val = 2 then -1 else 0

private def truncId42 (j : Fin 3) : Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if a.val = α.val then 1 else 0

private def complexTensor3 : Tensor (![4, 4, 4] : Fin 3 → ℕ) :=
  tuckerProd complexCore3 truncId42

private lemma complexCore3_gram (j : Fin 3) :
    modeUnfold j complexCore3 * (modeUnfold j complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) _ ℝ) := by
  have h0 : modeUnfold 0 complexCore3 * (modeUnfold 0 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 0)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl0];
       simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two] <;> norm_num)
  have h1 : modeUnfold 1 complexCore3 * (modeUnfold 1 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 1)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl1];
       simp [joinIdx, equivCompl1_0, equivCompl1_2, Fin.sum_univ_two] <;> norm_num)
  have h2 : modeUnfold 2 complexCore3 * (modeUnfold 2 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 2)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl2];
       simp [joinIdx, equivCompl2_0, equivCompl2_1, Fin.sum_univ_two] <;> norm_num)
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private def Jmat2 (j : Fin 3) :
    Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun α β => if α.val = 0 ∧ β.val = 1 then -1 else if α.val = 1 ∧ β.val = 0 then 1 else 0

private lemma complexCore3_JJ_contract (j ℓ : Fin 3) (hjℓ : j ≠ ℓ) :
    ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3, (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
  have hsym : ∀ a b : Fin 3,
      (∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3, (if k = a ∨ k = b then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k))) =
      (∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3, (if k = b ∨ k = a then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k))) := by
    intro a b; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    congr 1; exact Finset.prod_congr rfl fun k _ => by simp only [or_comm]
  have h01 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3, (if k = (0 : Fin 3) ∨ k = (1 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  have h02 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3, (if k = (0 : Fin 3) ∨ k = (2 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  have h12 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3, (if k = (1 : Fin 3) ∨ k = (2 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  fin_cases j <;> fin_cases ℓ
  · exact absurd rfl hjℓ
  · exact h01
  · exact h02
  · rw [hsym]; exact h01
  · exact absurd rfl hjℓ
  · exact h12
  · rw [hsym]; exact h02
  · rw [hsym]; exact h12
  · exact absurd rfl hjℓ

private lemma truncId42_orth (j : Fin 3) : (truncId42 j)ᵀ * truncId42 j = 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, truncId42, Fin.sum_univ_four]

private lemma complexTensor3_mem : complexTensor3 ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) := by
  intro j
  have hUnf : modeUnfold j complexTensor3 = truncId42 j * modeUnfold j complexCore3 * (kronCompl j truncId42)ᵀ :=
    modeUnfold_tuckerProd complexCore3 truncId42 j
  have hsurj : Function.Surjective (modeUnfold j complexCore3).mulVecLin := by
    intro v
    refine ⟨(modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v), ?_⟩
    change (modeUnfold j complexCore3).mulVec ((modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v)) = v
    rw [Matrix.mulVec_mulVec, complexCore3_gram j, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul]; norm_num
  have hcrk : modeRank j complexCore3 = (![2, 2, 2] : Fin 3 → ℕ) j := by
    rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hback : modeUnfold j complexCore3 = (truncId42 j)ᵀ * modeUnfold j complexTensor3 * kronCompl j truncId42 := by
    rw [hUnf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, truncId42_orth j, Matrix.one_mul,
      Matrix.mul_assoc, kronCompl_transpose_mul_self j truncId42 truncId42_orth, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [modeRank, hUnf]
    exact le_trans (matRank_mul_le_left _ _) (le_trans (matRank_mul_le_right _ _) (by rw [← modeRank, hcrk]))
  · rw [← hcrk, modeRank, hback]
    exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)

private def complexTD3 : TuckerDecomp (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 :=
  { core := complexCore3
    factor := truncId42
    orthonormal := truncId42_orth
    core_rank := fun j => by
      have hsurj : Function.Surjective (modeUnfold j complexCore3).mulVecLin := by
        intro v
        refine ⟨(modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v), ?_⟩
        change (modeUnfold j complexCore3).mulVec ((modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v)) = v
        rw [Matrix.mulVec_mulVec, complexCore3_gram j, Matrix.smul_mulVec, Matrix.one_mulVec,
          smul_smul]; norm_num
      rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
    reconstruct := rfl }

private noncomputable def swijsenS : ℝ := (Real.sqrt 12)⁻¹

private lemma swijsenS_sq : swijsenS ^ 2 = 1 / 12 := by
  dsimp only [swijsenS]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]; norm_num

private noncomputable def swijsenDUV (j : Fin 3) :
    Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if (a.val = 2 ∧ α.val = 0) ∨ (a.val = 3 ∧ α.val = 1) then swijsenS else 0

private noncomputable def swijsenDUW (j : Fin 3) :
    Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if a.val = 2 ∧ α.val = 1 then -swijsenS else if a.val = 3 ∧ α.val = 0 then swijsenS else 0

private noncomputable def swijsenGV : TangentGauge complexTD3 :=
  ⟨0, swijsenDUV, fun j => by
    fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, complexTD3, truncId42, swijsenDUV, Fin.sum_univ_four]⟩

private noncomputable def swijsenGW : TangentGauge complexTD3 :=
  ⟨0, swijsenDUW, fun j => by
    fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, complexTD3, truncId42, swijsenDUW, Fin.sum_univ_four]⟩

private lemma swijsen_VV_gram (j : Fin 3) : (swijsenGV.dFactor j)ᵀ * swijsenGV.dFactor j = (swijsenS ^ 2) • 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, swijsenGV, swijsenDUV, Fin.sum_univ_four, sq]

private lemma swijsen_WW_gram (j : Fin 3) : (swijsenGW.dFactor j)ᵀ * swijsenGW.dFactor j = (swijsenS ^ 2) • 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, swijsenGW, swijsenDUW, Fin.sum_univ_four, sq]

private lemma swijsen_VW_gram (j : Fin 3) : (swijsenGV.dFactor j)ᵀ * swijsenGW.dFactor j = (swijsenS ^ 2) • Jmat2 j := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, swijsenGV, swijsenGW, swijsenDUV, swijsenDUW, Jmat2, Fin.sum_univ_four, sq]

private lemma swijsen_WV_gram (j : Fin 3) : (swijsenGW.dFactor j)ᵀ * swijsenGV.dFactor j = (-swijsenS ^ 2) • Jmat2 j := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, swijsenGV, swijsenGW, swijsenDUV, swijsenDUW, Jmat2, Fin.sum_univ_four, sq]

private lemma complexCore3_normSq : frobNormSq complexCore3 = 4 := by
  simp only [frobNormSq, frobInner, complexCore3]; rw [sum_tensorIdx3]
  simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two]; norm_num

private lemma swijsen_orthonormal :
    frobNormSq (gaugeToTangent complexTD3 swijsenGV) = 1 ∧
    frobNormSq (gaugeToTangent complexTD3 swijsenGW) = 1 ∧
    frobInner (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGW) = 0 := by
  have hnorm_of : ∀ (g : TangentGauge complexTD3), g.dCore = 0 →
      (∀ j : Fin 3, (g.dFactor j)ᵀ * g.dFactor j = (swijsenS ^ 2) • 1) →
      frobNormSq (gaugeToTangent complexTD3 g) = 1 := by
    intro g hgc hgram
    rw [frobNormSq_gaugeToTangent complexTD3 g, hgc, (frobNormSq_eq_zero_iff 0).mpr rfl, zero_add]
    have hmode : ∀ j : Fin 3, matFrobSq (g.dFactor j * modeUnfold j complexTD3.core) = 4 * swijsenS ^ 2 := by
      intro j
      have h1 : matFrobSq (g.dFactor j * modeUnfold j complexTD3.core) =
          frobNormSq (tuckerProd complexCore3 (Function.update truncId42 j (g.dFactor j))) :=
        (frobNormSq_tuckerProd_update complexTD3 j (g.dFactor j)).symm
      rw [h1, frobNormSq, frobInner_tuckerProd]
      have hprod : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          (∏ k : Fin 3, ((Function.update truncId42 j (g.dFactor j) k)ᵀ *
            Function.update truncId42 j (g.dFactor j) k) (α k) (β k)) =
          swijsenS ^ 2 * (if α = β then 1 else 0) := by
        intro α β
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, hgram j]
        have hrest : ∀ k ∈ Finset.univ.erase j,
            ((Function.update truncId42 j (g.dFactor j) k)ᵀ *
              Function.update truncId42 j (g.dFactor j) k) (α k) (β k) =
            (1 : Matrix _ _ ℝ) (α k) (β k) := fun k hk => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1, truncId42_orth k]
        rw [Finset.prod_congr rfl hrest]
        by_cases hαβ : α = β
        · subst hαβ; simp
        · rw [if_neg hαβ, mul_zero]
          obtain ⟨k₀, hk₀⟩ : ∃ k₀, α k₀ ≠ β k₀ := by
            by_contra h; push_neg at h; exact hαβ (funext h)
          by_cases hkj : k₀ = j
          · subst hkj; simp [Matrix.one_apply_ne hk₀]
          · have h0 : ∏ k ∈ Finset.univ.erase j, (1 : Matrix _ _ ℝ) (α k) (β k) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k₀⟩) (Matrix.one_apply_ne hk₀)
            rw [h0, mul_zero]
      simp_rw [hprod]
      have hsum : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          complexCore3 α * complexCore3 β * (swijsenS ^ 2 * if α = β then 1 else 0) = swijsenS ^ 2 * frobNormSq complexCore3 := by
        rw [frobNormSq, frobInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single α]
        · simp; ring
        · intro β _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [hsum, complexCore3_normSq]; ring
    simp_rw [hmode]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, swijsenS_sq]; norm_num
  refine ⟨hnorm_of swijsenGV rfl swijsen_VV_gram, hnorm_of swijsenGW rfl swijsen_WW_gram, ?_⟩
  have hJ_skew : ∀ (k : Fin 3) (x y : Fin ((![2, 2, 2] : Fin 3 → ℕ) k)), Jmat2 k y x = -Jmat2 k x y :=
    fun k x y => by fin_cases k <;> fin_cases x <;> fin_cases y <;> simp [Jmat2]
  simp only [gaugeToTangent, swijsenGV, swijsenGW, tuckerProd_zero_core, zero_add]
  rw [frobInner_sum_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [frobInner_sum_right, Finset.sum_eq_single j]
  · rw [frobInner_tuckerProd]
    dsimp only [complexTD3]
    have hskew : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          (∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) +
        complexCore3 β * complexCore3 α *
          (∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) = 0 := by
      intro α β
      have htr : ∀ k : Fin 3,
          ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (β k) (α k) =
          (if k = j then -1 else 1) *
          ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, ↓reduceIte]
          have hvw := swijsen_VW_gram k
          dsimp only [swijsenGV, swijsenGW] at hvw
          rw [hvw]
          simp only [Matrix.smul_apply, smul_eq_mul, hJ_skew k (α k) (β k)]; ring
        · simp only [Function.update_of_ne hkj, truncId42_orth k, hkj, ↓reduceIte, one_mul, Matrix.one_apply]
          by_cases h : β k = α k
          · simp [h]
          · simp [h, Ne.symm h]
      have hprod : ∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (β k) (α k) =
          -(∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) := by
        rw [Finset.prod_congr rfl fun k _ => htr k, Finset.prod_mul_distrib]
        have hneg : (∏ k : Fin 3, if k = j then (-1 : ℝ) else 1) = -1 := by
          rw [Finset.prod_ite_eq' Finset.univ j]; simp
        rw [hneg]; ring
      rw [hprod]; ring
    have h2sum : 2 * ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) = 0 := by
      calc 2 * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)
          = (∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) +
            (∑ α, ∑ β, complexCore3 β * complexCore3 α *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun α β => complexCore3 β * complexCore3 α *
                ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (β k) (α k))]; ring
        _ = ∑ α, ∑ β, (complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) +
            complexCore3 β * complexCore3 α *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ * Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun α _ => (Finset.sum_add_distrib).symm
        _ = 0 := Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => hskew α β
    linarith
  · intro k _ hkj
    exact frobInner_gaugeToTangent_orth_factors complexTD3 (Ne.symm hkj) (swijsenGV.dFactor j) (swijsenGW.dFactor k) (swijsenGV.orth j)
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma count_fin3_pairs (c : ℝ) :
    ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then c else 0) = 12 * c := by
  simp [Fin.sum_univ_three]; ring

private lemma swijsen_core0 (ga gb : TangentGauge complexTD3) (ha : ga.dCore = 0) (hb : gb.dCore = 0)
    (j : Fin 3) : secondFundFormCorePart complexTD3 ga gb j = 0 := by
  ext idx
  have hm0' : modeUnfold j (0 : Tensor (![2, 2, 2] : Fin 3 → ℕ)) = 0 := rfl
  simp [secondFundFormCorePart, ha, hb, hm0', projRowsKer_zero, modeFold]

private lemma swijsen_II_VV_WW :
    frobInner (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGV))
      (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGW) (gaugeToTangent complexTD3 swijsenGW)) = -1 / 3 := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hII_prod_VV_WW : ∀ (j ℓ j' ℓ' : Fin 3), ℓ ≠ j → ℓ' ≠ j' →
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGV j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ') =
      if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then -4 * swijsenS ^ 4 else 0 := by
    intro j ℓ j' ℓ' hℓj hℓ'j'
    by_cases hsame : (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j')
    · rw [if_pos hsame]
      have hswap : secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ' =
          secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j ℓ := by
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp only [secondFundFormFactorPart]; congr 1; exact Function.update_comm hℓj _ _ _
      rw [hswap, secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd]
      have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          (∏ k : Fin 3, ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGV.dFactor ℓ) k)ᵀ *
            Function.update (Function.update complexTD3.factor j (swijsenGW.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k) (α k) (β k)) =
          swijsenS ^ 4 * ∏ k : Fin 3, (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := by
        intro α β
        have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
          ← Finset.mul_prod_erase Finset.univ (fun k => if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) hmem]
        simp only [Function.update_self, Function.update_of_ne hℓj.symm]
        rw [swijsen_VW_gram j, swijsen_VW_gram ℓ]
        have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
            ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGV.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor j (swijsenGW.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k) (α k) (β k) =
            (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := fun k hk => by
          have hkℓ := (Finset.mem_erase.mp hk).1
          have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj, complexTD3.orthonormal k,
            if_neg (not_or.mpr ⟨hkj, hkℓ⟩)]
        rw [Finset.prod_congr rfl hrest]
        simp only [Matrix.smul_apply, smul_eq_mul, true_or, or_true, ↓reduceIte]; ring
      simp_rw [hprod_eq]
      have hpull : ∑ α, ∑ β, complexCore3 α * complexCore3 β *
            (swijsenS ^ 4 * ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) =
          swijsenS ^ 4 * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
            ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      dsimp only [complexTD3]
      rw [hpull, complexCore3_JJ_contract j ℓ hℓj.symm]; ring
    · rw [if_neg hsame]
      have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
        by_contra h; push_neg at h
        rcases h with ⟨h1, h2⟩
        by_cases hj1 : j = j'
        · have hℓ2 : ℓ = ℓ' := by
            by_cases hℓ1 : ℓ = j'
            · exact absurd (hℓ1.trans hj1.symm) hℓj
            · exact h2 hℓ1
          exact hsame (Or.inl ⟨hj1, hℓ2⟩)
        · have hj2 : j = ℓ' := h1 hj1
          have hℓ1 : ℓ = j' := by
            by_contra hne
            exact hℓj ((h2 hne).trans hj2.symm)
          exact hsame (Or.inr ⟨hj2, hℓ1⟩)
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
        rw [Function.update_of_ne hℓj.symm, Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT := congrArg Matrix.transpose (swijsenGV.orth j); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
        rw [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT := congrArg Matrix.transpose (swijsenGV.orth ℓ); simpa [Matrix.transpose_mul] using hT
  rw [secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGV swijsenGV,
    secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGW swijsenGW,
    secondFundFormGauge, secondFundFormGauge,
    Finset.sum_eq_zero fun j _ => swijsen_core0 swijsenGV swijsenGV rfl rfl j,
    Finset.sum_eq_zero fun j _ => swijsen_core0 swijsenGW swijsenGW rfl rfl j, zero_add, zero_add]
  simp_rw [frobInner_sum_left, frobInner_sum_right]
  have hsum : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGV j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ') =
      ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
        (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then -4 * swijsenS ^ 4 else 0) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun ℓ' hℓ' =>
        hII_prod_VV_WW j ℓ j' ℓ' (Finset.mem_erase.mp hℓ).1 (Finset.mem_erase.mp hℓ').1
  rw [hsum, count_fin3_pairs]
  have hs4 : swijsenS ^ 4 = 1 / 144 := by
    have : swijsenS ^ 4 = (swijsenS ^ 2) ^ 2 := by ring
    rw [this, swijsenS_sq]; norm_num
  rw [hs4]; norm_num

private lemma swijsen_II_VW_VW :
    frobNormSq (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGW)) = 1 / 3 := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hII_prod_VW_VW : ∀ (j ℓ j' ℓ' : Fin 3), ℓ ≠ j → ℓ' ≠ j' →
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j' ℓ') =
      if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then 4 * swijsenS ^ 4 else 0 := by
    intro j ℓ j' ℓ' hℓj hℓ'j'
    by_cases hsame : (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j')
    · rw [if_pos hsame]
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [secondFundFormFactorPart, frobInner_tuckerProd]
        have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
            (∏ k : Fin 3, ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k) (α k) (β k)) =
            swijsenS ^ 4 * (if α = β then 1 else 0) := by
          intro α β
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem]
          simp only [Function.update_self, Function.update_of_ne hℓj.symm]
          rw [swijsen_VV_gram j, swijsen_WW_gram ℓ]
          have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k)ᵀ *
                Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k) (α k) (β k) =
              (1 : Matrix _ _ ℝ) (α k) (β k) := fun k hk => by
            have hkℓ := (Finset.mem_erase.mp hk).1
            have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj, complexTD3.orthonormal k]
          rw [Finset.prod_congr rfl hrest]
          by_cases hαβ : α = β
          · subst hαβ; simp; ring
          · rw [if_neg hαβ, mul_zero]
            obtain ⟨k₀, hk₀⟩ : ∃ k₀, α k₀ ≠ β k₀ := by
              by_contra h; push_neg at h; exact hαβ (funext h)
            by_cases hkj : k₀ = j
            · subst hkj; simp [Matrix.one_apply_ne hk₀]
            · by_cases hkℓ : k₀ = ℓ
              · subst hkℓ; simp [Matrix.one_apply_ne hk₀]
              · have h0 : ∏ k ∈ (Finset.univ.erase j).erase ℓ, (1 : Matrix _ _ ℝ) (α k) (β k) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkℓ, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k₀⟩⟩)
                    (Matrix.one_apply_ne hk₀)
                rw [h0, mul_zero, mul_zero]
        simp_rw [hprod_eq]
        have hsum : ∑ α, ∑ β, complexCore3 α * complexCore3 β * (swijsenS ^ 4 * if α = β then 1 else 0) =
            swijsenS ^ 4 * frobNormSq complexCore3 := by
          rw [frobNormSq, frobInner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single α]
          · simp; ring
          · intro β _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ α) h
        dsimp only [complexTD3]
        rw [hsum, complexCore3_normSq]; ring
      · rw [secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd]
        have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
            (∏ k : Fin 3, ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor ℓ (swijsenGV.dFactor ℓ)) j (swijsenGW.dFactor j) k) (α k) (β k)) =
            (-swijsenS ^ 4) * ∏ k : Fin 3, (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := by
          intro α β
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
            ← Finset.mul_prod_erase Finset.univ (fun k => if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) hmem]
          simp only [Function.update_self, Function.update_of_ne hℓj, Function.update_of_ne hℓj.symm]
          rw [swijsen_VW_gram j, swijsen_WV_gram ℓ]
          have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ (swijsenGW.dFactor ℓ) k)ᵀ *
                Function.update (Function.update complexTD3.factor ℓ (swijsenGV.dFactor ℓ)) j (swijsenGW.dFactor j) k) (α k) (β k) =
              (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := fun k hk => by
            have hkℓ := (Finset.mem_erase.mp hk).1
            have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj, complexTD3.orthonormal k,
              if_neg (not_or.mpr ⟨hkj, hkℓ⟩)]
          rw [Finset.prod_congr rfl hrest]
          simp only [Matrix.smul_apply, smul_eq_mul, true_or, or_true, ↓reduceIte]; ring
        simp_rw [hprod_eq]
        have hpull : ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ((-swijsenS ^ 4) * ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) =
            (-swijsenS ^ 4) * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
        dsimp only [complexTD3]
        rw [hpull, complexCore3_JJ_contract j ℓ hℓj.symm]; ring
    · rw [if_neg hsame]
      have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
        by_contra h; push_neg at h
        rcases h with ⟨h1, h2⟩
        by_cases hj1 : j = j'
        · have hℓ2 : ℓ = ℓ' := by
            by_cases hℓ1 : ℓ = j'
            · exact absurd (hℓ1.trans hj1.symm) hℓj
            · exact h2 hℓ1
          exact hsame (Or.inl ⟨hj1, hℓ2⟩)
        · have hj2 : j = ℓ' := h1 hj1
          have hℓ1 : ℓ = j' := by
            by_contra hne
            exact hℓj ((h2 hne).trans hj2.symm)
          exact hsame (Or.inr ⟨hj2, hℓ1⟩)
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
        rw [Function.update_of_ne hℓj.symm, Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT := congrArg Matrix.transpose (swijsenGV.orth j); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
        rw [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT := congrArg Matrix.transpose (swijsenGW.orth ℓ); simpa [Matrix.transpose_mul] using hT
  rw [frobNormSq, secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGV swijsenGW,
    secondFundFormGauge, Finset.sum_eq_zero fun j _ => swijsen_core0 swijsenGV swijsenGW rfl rfl j, zero_add]
  simp_rw [frobInner_sum_left, frobInner_sum_right]
  have hsum : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j' ℓ') =
      ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
        (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then 4 * swijsenS ^ 4 else 0) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun ℓ' hℓ' =>
        hII_prod_VW_VW j ℓ j' ℓ' (Finset.mem_erase.mp hℓ).1 (Finset.mem_erase.mp hℓ').1
  rw [hsum, count_fin3_pairs]
  have hs4 : swijsenS ^ 4 = 1 / 144 := by
    have : swijsenS ^ 4 = (swijsenS ^ 2) ^ 2 := by ring
    rw [this, swijsenS_sq]; norm_num
  rw [hs4]; norm_num

/-- **Explicit Breakdown of Swijsen's `-1 / σ_min²` Curvature Lower Bound at General Rank:**
On `M_{(2,2,2)} ⊂ ℝ^{4×4×4}` at the complex-Segre core `C^(3)_{a,b,c} = Re(i^{a+b+c})`
(`σ_min(T₀)² = 2`), there exist explicit orthonormal tangent vectors `V, W ∈ T_{T₀} M_{(2,2,2)}`
with `K_{T₀}(V, W) = -4 / (3 σ_min(T₀)²) = -2/3 < -1 / σ_min(T₀)² = -1/2`. -/
theorem swijsen_bound_failure_witness :
    ∃ (T₀ V W : Tensor (![4, 4, 4] : Fin 3 → ℕ)),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      frobNormSq V = 1 ∧ frobNormSq W = 1 ∧ frobInner V W = 0 ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W =
        -(4 / (3 * sigmaMin (by omega : 0 < 3) T₀ ^ 2)) ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W <
        -(1 / sigmaMin (by omega : 0 < 3) T₀ ^ 2) := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  let V := gaugeToTangent complexTD3 swijsenGV
  let W := gaugeToTangent complexTD3 swijsenGW
  have hsmin : sigmaMin hm0 complexTensor3 = Real.sqrt 2 :=
    sigmaMin_eq_of_core_gram hm0 hr1 complexTD3 (Real.sqrt_pos.mpr two_pos) fun j => by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact complexCore3_gram j
  have hsmin_sq : sigmaMin hm0 complexTensor3 ^ 2 = 2 := by
    rw [hsmin, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hV_mem : V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 complexTensor3_mem complexTD3]; exact ⟨swijsenGV, rfl⟩
  have hW_mem : W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 complexTensor3_mem complexTD3]; exact ⟨swijsenGW, rfl⟩
  obtain ⟨hV_norm, hW_norm, hVW_orth⟩ := swijsen_orthonormal
  have hK_val : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 V W = -2 / 3 := by
    rw [sectionalCurvature, swijsen_II_VV_WW, swijsen_II_VW_VW]; norm_num
  refine ⟨complexTensor3, V, W, complexTensor3_mem, hV_mem, hW_mem, hV_norm, hW_norm, hVW_orth, ?_, ?_⟩
  · rw [hK_val, hsmin_sq]; norm_num
  · rw [hK_val, hsmin_sq]; norm_num

end ComplementaryTheorems

end SolveAll.TuckerManifoldIntrinsicCRLB

/-! ## Master Audited Theorem: `SolveAll.TuckerManifoldIntrinsicCRLB` -/

open SolveAll.TuckerManifoldIntrinsicCRLB in
/-- **Master Theorem — General-Rank Intrinsic Cramér–Rao Lower Bound and Curvature Geometry on Tucker Manifolds:**
For arbitrary order `m ≥ 2`, ambient dimensions `d = (d_1, ..., d_m)`, feasible multilinear rank
`r = (r_1, ..., r_m)` with `1 ≤ r_j ≤ d_j`, base tensor `T₀ ∈ M_r`, linear functional query `I`,
sample size `n ≥ 1`, and Gaussian noise scale `σ > 0`, establishes simultaneously:
1. **Part I (Exact nonasymptotic 1st-order CRLB):** Every locally unbiased `L²(P_{T₀})` estimator `g`
   satisfies `Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F²` with zero `(1 - o(1))` curvature loss and
   zero incoherence or SNR assumptions.
2. **Exact Attainment:** The explicit locally unbiased affine estimator `g_loc` is `L²(P_{T₀})`,
   unbiased at `T₀`, locally unbiased at `T₀`, and attains `(σ² d* / n) ‖P_{T₀}(I)‖_F²` with equality.
3. **Part II (Exact nonasymptotic curvature-tightened 2nd-order Bhattacharyya CRLB):** Every globally
   unbiased `L²(P_{T₀})` estimator `g` and all `V, W ∈ T_{T₀} M_r` satisfy the exact extrinsic-curvature
   tightening `Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F² + ⟨II_{T₀}(V, W), I⟩² / ( (n/(σ² d*))‖II_{T₀}(V, W)‖_F² + (2n/(σ⁴ d*))‖V ⊙ W‖_F² + (n(n-1)/(σ⁴ (d*)²))(‖V‖_F² ‖W‖_F² + ⟨V, W⟩²) )`.
4. **Canonical Extrinsic Geometry:** `tangentSpace r T₀` equals the exact geometric tangent space of
   smooth curves in `M_r`, and `secondFundForm r T₀` equals the exact normal acceleration of every
   smooth curve in `M_r` through `T₀`.
5. **Universal Minimality and Non-Positive Ricci Curvature:** `M_r` is a minimal submanifold
   (`tr II_{T₀} = 0`) with universally non-positive Ricci curvature (`Ric_{T₀}(V, V) ≤ 0`).
6. **Universal Dimension- and Rank-Free Curvature Envelope:** Exact universal bounds on `‖II_{T₀}(V, W)‖_F²`,
   sectional curvature `K_{T₀}(V, W) ∈ [-4m / ((m + 1) σ_min²), 2m / ((m + 1) σ_min²)]`, and the
   Riemann curvature 4-tensor `|⟨R_{T₀}(X, Y)Z, W⟩| ≤ (4m / ((m + 1) σ_min²)) ‖X‖‖Y‖‖Z‖‖W‖`.
7. **Exact Rank-1 Specialization (Swijsen 2022, Cor. 6.2.4):** When `r_j = 1` for all `j`,
   `-1 / ‖T₀‖_F² ≤ K_{T₀}(V, W) ≤ 0` for all unit tangent vectors `V, W`. -/
theorem SolveAll.TuckerManifoldIntrinsicCRLB
    (m : ℕ) (hm : 2 ≤ m) (d r : Fin m → ℕ)
    (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    (T₀ : Tensor d) (hT₀ : T₀ ∈ tuckerManifold r)
    (I : Tensor d) (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ : 0 < σ) :
    -- (1) Part I: Exact nonasymptotic 1st-order constrained CRLB (all locally unbiased L² estimators)
    (∀ g : Sample d n → ℝ, IsL2 T₀ σ g → IsLocallyUnbiased r T₀ I n σ g →
      (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) ≤ var T₀ σ g) ∧
    -- (2) Exact attainment of Part I by an explicit locally unbiased L² estimator
    (∃ g_loc : Sample d n → ℝ,
      IsL2 T₀ σ g_loc ∧
      expect T₀ σ g_loc = frobInner T₀ I ∧
      IsLocallyUnbiased r T₀ I n σ g_loc ∧
      var T₀ σ g_loc = (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I)) ∧
    -- (3) Part II: Exact nonasymptotic curvature-tightened 2nd-order Bhattacharyya CRLB (globally unbiased)
    (∀ g : Sample d n → ℝ, IsL2 T₀ σ g → IsUnbiased r I n σ g →
      ∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) +
          (frobInner (secondFundForm r T₀ V W) I) ^ 2 /
            (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq (secondFundForm r T₀ V W) +
             (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
             ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
               (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) ≤
          var T₀ σ g) ∧
    -- (4) Exact geometric tangent space & canonical curve-independent second fundamental form
    ((∀ V : Tensor d, V ∈ tangentSpace r T₀ ↔ V ∈ geometricTangentSet r T₀) ∧
     (∀ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ →
        projNormal r T₀ (deriv (deriv γ) 0) = secondFundForm r T₀ (deriv γ 0) (deriv γ 0))) ∧
    -- (5) Universal minimality (mean curvature = 0) & non-positive Ricci curvature
    (∀ (k : ℕ) (e : Fin k → Tensor d),
      (∀ a, e a ∈ tangentSpace r T₀) →
      (∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0) →
      Submodule.span ℝ (Set.range e) = tangentSpace r T₀ →
        (∑ a : Fin k, secondFundForm r T₀ (e a) (e a) = 0) ∧
        (∀ V : Tensor d, ricciCurvature r T₀ e V ≤ 0)) ∧
    -- (6) Universal dimension- and rank-free bounds on ‖II‖, sectional curvature K, and Riemann 4-tensor R
    ((∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq (secondFundForm r T₀ V W) ≤
          (2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) *
            frobNormSq V * frobNormSq W) ∧
     (∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq V = 1 → frobNormSq W = 1 →
        -(4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) ≤
          sectionalCurvature r T₀ V W ∧
        sectionalCurvature r T₀ V W ≤
          2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) ∧
     (∀ X Y Z W : Tensor d,
        X ∈ tangentSpace r T₀ → Y ∈ tangentSpace r T₀ →
        Z ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        |riemannCurvature r T₀ X Y Z W| ≤
          (4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) *
            frobNorm X * frobNorm Y * frobNorm Z * frobNorm W)) ∧
    -- (7) Exact rank-1 specialization (Swijsen 2022, Cor. 6.2.4)
    ((∀ j, r j = 1) →
      ∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq V = 1 → frobNormSq W = 1 →
        -(1 / frobNormSq T₀) ≤ sectionalCurvature r T₀ V W ∧
        sectionalCurvature r T₀ V W ≤ 0) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hgL2 hloc
    exact firstOrder_crlb_locallyUnbiased hm hr1 hr2 hT₀ I hn hσ hgL2 hloc
  · exact ⟨oracleEst r T₀ I n, firstOrder_crlb_attained hm hr1 hr2 hT₀ I hn hσ⟩
  · intro g hgL2 hunb V W hV hW
    exact secondOrder_bhattacharyya_crlb hm hr1 hr2 hT₀ I hn hσ hgL2 hunb hV hW
  · exact ⟨fun V => mem_tangentSpace_iff_geometric hm0 hr1 hT₀ V,
      fun γ hγ => secondFundForm_eq_normal_accel hm0 hr1 hT₀ hγ⟩
  · intro k e he_mem he_orth he_span
    exact ⟨tuckerManifold_minimal hm0 hr1 hT₀ e he_mem he_orth he_span,
      fun V => tuckerManifold_ricci_nonpos hm0 hr1 hT₀ e he_mem he_orth he_span V⟩
  · exact ⟨fun V W hV hW => secondFundForm_normSq_le hm1 hr1 hT₀ hV hW,
      fun V W hV hW hV1 hW1 => sectionalCurvature_bounds hm1 hr1 hT₀ hV hW hV1 hW1,
      fun X Y Z W hX hY hZ hW => riemannCurvature_bound hm1 hr1 hT₀ hX hY hZ hW⟩
  · intro hr_eq1 V W hV hW hV1 hW1
    exact rankOne_sectionalCurvature_bounds hm1 hr_eq1 hT₀ hV hW hV1 hW1

