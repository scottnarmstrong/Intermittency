module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Corollaries.Moments.Poly
import IntermittentField.Corollaries.Moments.Tree
import IntermittentField.Corollaries.Separated.Tree
import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.integral_prod_norm_rpow_brownianSL_tree

/-! # The three marks of the fusion limit (`06:131`)

For the edge family of the separated tree `Separated.sepTree` the edge products at the marks are `X₀`,
`X₁X₀`, `X₂X₀`, and `integral_prod_norm_rpow_brownianSL_tree` gives
`E |X₁X₀e|^a |X₂X₀e|^b = exp (l₁ A_d(a+b) + (l₂-l₁)(A_d(a) + A_d(b)))`. -/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Homogenization Matrix
open scoped NNReal

namespace IntermittentField.Corollaries.Moments

open Separated

variable {d : ℕ}

open Classical in
/-- The moments of the separated pair: independent factors `X₀, X₁, X₂` of laws `F_{l₁}`, `F_{l₂-l₁}`,
`F_{l₂-l₁}` exist, and `E |X₁X₀e|^a |X₂X₀e|^b = exp (l₁ A_d(a+b) + (l₂-l₁)(A_d(a) + A_d(b)))`. -/
theorem exists_sepFamily (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {l₁ l₂ : ℝ} (h : 0 ≤ l₁ ∧ l₁ ≤ l₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Xl : Fin 3 → Ω → Mat d), iIndepFun Xl P ∧
      IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ l₁.toNNReal) P P₀ ∧
      IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀ ∧
      IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀ ∧
      ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ a b : ℝ,
        ∫ ω, Book.Ch02.vecNorm (matVecMul (Xl 1 ω * Xl 0 ω) e) ^ a *
            Book.Ch02.vecNorm (matVecMul (Xl 2 ω * Xl 0 ω) e) ^ b ∂P =
          Real.exp (l₁ * AnomalousScaling.growthExponent d (a + b) +
            (l₂ - l₁) * (AnomalousScaling.growthExponent d a + AnomalousScaling.growthExponent d b)) := by
  obtain ⟨Ω, _, P, Ξ, hP, hΞ⟩ := MatrixChaos.exists_isEdgeFamily (sepTree l₁ l₂ h)
    (MatrixChaos.brownianSL hG₀)
  have hinj : Function.Injective fun j : Fin 3 ↦ s(sepParent j, some j) := fun a b hab ↦
    Option.some.inj ((sepChild_edge a).symm.trans ((congrArg LLN.starChild hab).trans (sepChild_edge b)))
  have hmem (j : Fin 3) : s(sepParent j, some j) ∈ (sepTree l₁ l₂ h).G.edgeSet := by
    rw [sepTree_edgeSet]; exact ⟨j, rfl⟩
  set Xl : Fin 3 → Ω → Mat d := fun j ω ↦ Ξ s(sepParent j, some j) ω with hXl
  have hind : iIndepFun Xl P :=
    hΞ.indep.precomp (g := fun j : Fin 3 ↦ (⟨_, hmem j⟩ : (sepTree l₁ l₂ h).G.edgeSet))
      (fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
  have hlaw (j : Fin 3) : IdentDistrib (Xl j)
      (MatrixChaos.brownianSL hG₀ (sepLen l₁ l₂ j).toNNReal) P P₀ := by
    have := hΞ.law _ (hmem j)
    rwa [sepTree_len] at this
  have h0 : IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ l₁.toNNReal) P P₀ := hlaw 0
  have h1 : IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀ := hlaw 1
  have h2 : IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (l₂ - l₁).toNNReal) P P₀ := hlaw 2
  refine ⟨Ω, inferInstance, P, hP, Xl, hind, h0, h1, h2, fun e he a b ↦ ?_⟩
  have hΞ' := sepTree_isEdgeFamily (h := h) hG₀ Xl hind h0 h1 h2
  have hprec (j i : Fin 3) :
      (sepTree l₁ l₂ h).Prec s(sepParent j, some j) (some i) ↔ (j = 0 ∨ j = i) := by
    have e0 : s(none, some (0 : Fin 3)) = s(sepParent 0, some 0) := by simp [sepParent]
    unfold MatrixChaos.RootedMetricTree.Prec
    by_cases hi : i = 0
    · subst hi
      rw [sepTree_edges_zero, e0, List.mem_singleton, hinj.eq_iff, or_self]
    · have ei : s(some (0 : Fin 3), some i) = s(sepParent i, some i) := by simp [sepParent, hi]
      rw [sepTree_edges_succ i hi, e0, ei]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hinj.eq_iff]
  obtain ⟨hmom, -⟩ := MatrixChaos.integral_prod_norm_rpow_brownianSL_tree hd hG₀ (sepTree l₁ l₂ h) hΞ'
    (e := e) (euclid_self e he)
  have key := (hmom ![0, a, b]).2
  have hi : ∀ ω, ∏ i : Fin 3, MatrixChaos.euclidNorm
      ((sepTree l₁ l₂ h).edgeProduct (fun E ↦ Xl (sepIdx E) ω) ((sepTree l₁ l₂ h).mark i) *ᵥ e) ^
        (![0, a, b] : Fin 3 → ℝ) i =
      Book.Ch02.vecNorm (matVecMul (Xl 1 ω * Xl 0 ω) e) ^ a *
        Book.Ch02.vecNorm (matVecMul (Xl 2 ω * Xl 0 ω) e) ^ b := fun ω ↦ by
    have hm (i : Fin 3) : (sepTree l₁ l₂ h).edgeProduct (fun E ↦ Xl (sepIdx E) ω)
        ((sepTree l₁ l₂ h).mark i) = if i = 0 then Xl 0 ω else Xl i ω * Xl 0 ω :=
      sepTree_edgeProduct Xl ω i
    simp only [Fin.prod_univ_three, hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, one_mul, vecNorm_eq]
    rfl
  simp only [hi] at key
  refine key.trans ?_
  congr 1
  rw [sepTree_edgeSet (h := h), finsum_mem_range hinj, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  simp only [hprec, MatrixChaos.chatAExp_eq hd, Fin.sum_univ_three]
  simp only [sepChild_edge, Option.elim_some]
  simp [sepLen, AnomalousScaling.growthExponent]
  ring

end IntermittentField.Corollaries.Moments
