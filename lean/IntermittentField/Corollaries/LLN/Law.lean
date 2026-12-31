module

public import IntermittentField.Corollaries.LLN.Star
import IntermittentField.Genealogy.Config.Trunk
import Mathlib.Probability.Independence.Integration

/-! # The pair of independent marks of the star (Corollary 3.12(a), `06:154`)

On the product space `Fin 3 → Ω₀` the three coordinates of the family `X_j = 𝐅_{λ_j}(ω_j)` are independent;
they form an edge family of the star tree of the lengths `λ_j`. For `φ` continuous the marks `1` and `2` have
`E[φ(X_1) φ(X_2)] = (E φ(𝐅_λ))²` when `λ_1 = λ_2 = λ`. -/

public section

open MeasureTheory ProbabilityTheory MatrixChaos
open scoped NNReal

namespace IntermittentField.Corollaries.LLN

variable {d : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}

/-- The star tree of the heights `(0, λ, λ)` with an edge family on a probability space whose edge
products at the marks `1` and `2` are independent copies of `𝐅_λ`. -/
theorem exists_star_edgeFamily [NeZero d] (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ (h : ∀ j : Fin 3, 0 ≤ (fun j : Fin 3 ↦ if j = 0 then 0 else lam) j)
      (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (Ξ : Sym2 (starTree (fun j : Fin 3 ↦ if j = 0 then 0 else lam) h).V → Ω₁ →
        Matrix (Fin d) (Fin d) ℝ),
      IsEdgeFamily (starTree (fun j : Fin 3 ↦ if j = 0 then 0 else lam) h) P₁ Ξ P₀
        (brownianSL hG₀) ∧
      ∀ φ : Matrix (Fin d) (Fin d) ℝ → ℝ, Continuous φ →
        (∫ ω, φ ((starTree (fun j : Fin 3 ↦ if j = 0 then 0 else lam) h).edgeProduct
              (fun E ↦ Ξ E ω) (some 1)) *
          φ ((starTree (fun j : Fin 3 ↦ if j = 0 then 0 else lam) h).edgeProduct
              (fun E ↦ Ξ E ω) (some 2)) ∂P₁) =
          (∫ ω, φ (brownianSL hG₀ lam.toNNReal ω) ∂P₀) ^ 2 := by
  set L : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else lam with hL
  have h : ∀ j, 0 ≤ L j := fun j ↦ by by_cases hj : j = 0 <;> simp [hL, hj, hlam]
  let Xl : Fin 3 → (Fin 3 → Ω₀) → Matrix (Fin d) (Fin d) ℝ := fun j p ↦
    brownianSL hG₀ (L j).toNNReal (p j)
  have hm : ∀ j, AEMeasurable (brownianSL hG₀ (L j).toNNReal) P₀ := fun j ↦
    (brownianSL hG₀ (L j).toNNReal).aemeasurable
  have hind : iIndepFun Xl (Measure.pi fun _ : Fin 3 ↦ P₀) := iIndepFun_pi hm
  have hev := measurePreserving_eval (fun _ : Fin 3 ↦ P₀)
  have hlaw : ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (L j).toNNReal)
      (Measure.pi fun _ : Fin 3 ↦ P₀) P₀ := fun j ↦
    ⟨(hm j).comp_quasiMeasurePreserving (hev j).quasiMeasurePreserving, hm j, by
      calc Measure.map (Xl j) (Measure.pi fun _ : Fin 3 ↦ P₀)
          = Measure.map (brownianSL hG₀ (L j).toNNReal)
              (Measure.map (fun p : Fin 3 → Ω₀ ↦ p j) (Measure.pi fun _ : Fin 3 ↦ P₀)) :=
            (AEMeasurable.map_map_of_aemeasurable (by rw [(hev j).map_eq]; exact hm j)
              (measurable_pi_apply j).aemeasurable).symm
        _ = _ := by rw [(hev j).map_eq]⟩
  refine ⟨h, Fin 3 → Ω₀, inferInstance, Measure.pi fun _ ↦ P₀, inferInstance,
    fun E ω ↦ Xl (starIdx E) ω, starTree_isEdgeFamily hG₀ Xl hind hlaw, fun φ hφ ↦ ?_⟩
  simp only [starTree_edgeProduct]
  have hL1 : L 1 = lam := by simp [hL]
  have hL2 : L 2 = lam := by simp [hL]
  have h1 := (hlaw 1).comp hφ.measurable
  have h2 := (hlaw 2).comp hφ.measurable
  have hI : IndepFun (φ ∘ Xl 1) (φ ∘ Xl 2) (Measure.pi fun _ : Fin 3 ↦ P₀) :=
    (hind.indepFun (by decide : (1 : Fin 3) ≠ 2)).comp hφ.measurable hφ.measurable
  have key := hI.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable_fst
    h2.aestronglyMeasurable_fst
  have e1 := h1.integral_eq
  have e2 := h2.integral_eq
  rw [hL1] at e1
  rw [hL2] at e2
  rw [pow_two]
  exact key.trans (by rw [e1, e2]; rfl)

end IntermittentField.Corollaries.LLN
