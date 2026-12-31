module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.integral_prod_norm_rpow_brownianSL_tree

/-! # Theorem 3.21(b): the tree moments

`sections/13-tree.tex:83`: `𝔼 ∏_j |F_j ξ|^{p_j} = exp(∑_E |E| A_d(p(E)))` (*Matrix multiplicative
chaos*, Proposition 2.6(3)), and
`∑_E |E| A_d(p(E)) = ∑_j A_d(p_j) λ_j + (d+2)^{-1} ∑_{i<j} p_i p_j λ_ij`
(`lltree_integral_prod_vecNorm_rpow`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Matrix AnomalousScaling
open scoped NNReal

namespace LagrangianIntermittency.Tree

/-- `(∑ x_i)² = ∑ x_i² + 2 ∑_{i<j} x_i x_j`. -/
private theorem lltree_sq_sum {r : ℕ} (x : Fin r → ℝ) :
    (∑ i, x i) ^ 2 = ∑ i, x i ^ 2 + 2 * ∑ i, ∑ j, if i < j then x i * x j else 0 := by
  have e : ∀ i j : Fin r, x i * x j = (if i < j then x i * x j else 0) +
      (if j < i then x j * x i else 0) + if i = j then x i ^ 2 else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [sq]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have hs : (∑ i, ∑ j : Fin r, if j < i then x j * x i else 0) =
      ∑ i, ∑ j, if i < j then x i * x j else 0 := Finset.sum_comm
  have hd : ∀ i : Fin r, (∑ j, if i = j then x i ^ 2 else 0) = x i ^ 2 := fun i ↦ by simp
  rw [sq, Finset.sum_mul_sum]
  conv_lhs => enter [2, i, 2, j]; rw [e i j]
  simp only [Finset.sum_add_distrib, hs, hd]
  ring

/-- `A_d(∑ x_i) = ∑ A_d(x_i) + (d+2)^{-1} ∑_{i<j} x_i x_j`. -/
private theorem lltree_growthExponent_sum (d : ℕ) {r : ℕ} (x : Fin r → ℝ) :
    growthExponent d (∑ i, x i) = ∑ i, growthExponent d (x i) +
      1 / ((d : ℝ) + 2) * ∑ i, ∑ j, if i < j then x i * x j else 0 := by
  have h : ∀ p : ℝ, growthExponent d p = (p ^ 2 + p * d) / (2 * ((d : ℝ) + 2)) := fun p ↦ by
    unfold growthExponent
    ring
  simp only [h]
  rw [lltree_sq_sum x, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp
  ring

/-- The sum of `|E| A_d(p(E))` over the edges of a marked tree. -/
private theorem lltree_sum_edges (d : ℕ) {r : ℕ} (T : MatrixChaos.RootedMetricTree r)
    (p : Fin r → ℝ) [∀ E i, Decidable (T.Prec E (T.mark i))] :
    (∑ᶠ E ∈ T.G.edgeSet, T.len E *
        growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0)) =
      ∑ i, growthExponent d (p i) * T.height i +
        1 / ((d : ℝ) + 2) * ∑ i, ∑ j, if i < j then p i * p j * T.branchHeight i j else 0 := by
  classical
  have : Finite T.V := T.finite
  have hfin : T.G.edgeSet.Finite := Set.toFinite _
  set S := hfin.toFinset with hS
  have hsub : ∀ i, (T.path (T.mark i)).edges.toFinset ⊆ S := fun i E hE ↦
    hfin.mem_toFinset.2 ((T.path (T.mark i)).edges_subset_edgeSet (List.mem_toFinset.1 hE))
  have hprec : ∀ E i, T.Prec E (T.mark i) ↔ E ∈ (T.path (T.mark i)).edges.toFinset := fun E i ↦
    List.mem_toFinset.symm
  have h1 : ∀ i, (∑ E ∈ S, if T.Prec E (T.mark i) then T.len E else 0) = T.height i := fun i ↦ by
    simp only [hprec]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub i)]
    rfl
  have h2 : ∀ i j, (∑ E ∈ S, if T.Prec E (T.mark i) ∧ T.Prec E (T.mark j) then T.len E else 0) =
      T.branchHeight i j := fun i j ↦ by
    simp only [hprec, ← Finset.mem_inter]
    rw [Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (Finset.inter_subset_left.trans (hsub i))]
    rfl
  have hterm : ∀ E, T.len E * growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0) =
      ∑ i, growthExponent d (p i) * (if T.Prec E (T.mark i) then T.len E else 0) +
        1 / ((d : ℝ) + 2) * ∑ i, ∑ j, if i < j then
          p i * p j * (if T.Prec E (T.mark i) ∧ T.Prec E (T.mark j) then T.len E else 0)
          else 0 := by
    intro E
    rw [lltree_growthExponent_sum, mul_add, mul_left_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · ring
      · simp [growthExponent]
    · rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · by_cases hi : T.Prec E (T.mark i) <;> by_cases hj : T.Prec E (T.mark j) <;>
          simp [hij, hi, hj, mul_comm]
      · simp [hij]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hS]
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, h1]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      rw [← Finset.mul_sum, h2]
    · simp [hij]

/-- **The tree moments** with the edge algebra of `13:83`, for a unit vector `ξ`. -/
theorem lltree_integral_prod_vecNorm_rpow {d r : ℕ} (hd : 2 ≤ d) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (T : MatrixChaos.RootedMetricTree r) {lam : ℝ} (hT : T.height = fun _ ↦ lam)
    {lam₂ : Fin r → Fin r → ℝ} (hTb : T.branchHeight = lam₂) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ξ : Sym2 T.V → Ω → Mat d}
    (hΞ : MatrixChaos.IsEdgeFamily T P Ξ P₀ (MatrixChaos.brownianSL hG₀)) {ξ : Vec d}
    (hξ : Book.Ch02.vecNorm ξ = 1) (p : Fin r → ℝ) :
    Integrable (fun ω ↦ ∏ i, Book.Ch02.vecNorm
        (matVecMul (T.edgeProduct (fun e ↦ Ξ e ω) (T.mark i)) ξ) ^ p i) P ∧
      ∫ ω, ∏ i, Book.Ch02.vecNorm
          (matVecMul (T.edgeProduct (fun e ↦ Ξ e ω) (T.mark i)) ξ) ^ p i ∂P =
        Real.exp (∑ i, growthExponent d (p i) * lam +
          1 / ((d : ℝ) + 2) * ∑ i, ∑ j, if i < j then p i * p j * lam₂ i j else 0) := by
  classical
  have h := (MatrixChaos.integral_prod_norm_rpow_brownianSL_tree hd hG₀ T hΞ (e := ξ)
    (IntermittentField.Corollaries.Moments.euclid_self ξ hξ)).1 p
  have e : ∀ A : Mat d, MatrixChaos.euclidNorm (A *ᵥ ξ) =
      Book.Ch02.vecNorm (matVecMul A ξ) := fun A ↦
    (IntermittentField.Corollaries.Moments.vecNorm_eq _).symm
  simp only [e, MatrixChaos.chatAExp_eq hd] at h
  refine ⟨h.1, h.2.trans (congrArg Real.exp ?_)⟩
  subst hTb
  refine (lltree_sum_edges d T p).trans ?_
  simp only [hT]

end LagrangianIntermittency.Tree
