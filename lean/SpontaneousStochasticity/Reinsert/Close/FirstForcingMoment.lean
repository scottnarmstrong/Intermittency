module

public import SpontaneousStochasticity.Reinsert.MollifiedProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The assembled order-ten forcing bound -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_first_moment_add {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f g : Ω → E} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : eLpNorm f 10 μ ≤ ENNReal.ofReal C)
    (hg : eLpNorm g 10 μ ≤ ENNReal.ofReal D) :
    eLpNorm (f + g) 10 μ ≤ ENNReal.ofReal (C + D) := by
  rw [ENNReal.ofReal_add hC hD]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hf hg)

private theorem reinsertion_first_moment_sub {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f g : Ω → E} {p : ℝ≥0∞} (hp : 1 ≤ p) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal C)
    (hg : eLpNorm g p μ ≤ ENNReal.ofReal D) :
    eLpNorm (f - g) p μ ≤ ENNReal.ofReal (C + D) := by
  rw [ENNReal.ofReal_add hC hD]
  exact (eLpNorm_sub_le hp).trans (add_le_add hf hg)

/-- The clipping error is multiplied by the mollified difference of
the two original gradients, using orders 160/11 and 32. -/
theorem reinsertion_first_clipping_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ CV CA : ℝ} (hCV : 0 ≤ CV) (hCA : 0 ≤ CA)
    (A : Ω → Mat d) (hA : Measurable A)
    (hAp : MemLp (fun ω => matrixFrobeniusNorm (A ω)) (ENNReal.ofReal (160 / 11)) μ)
    (hAn : eLpNorm (fun ω => matrixFrobeniusNorm (A ω)) (ENNReal.ofReal (160 / 11)) μ ≤
      ENNReal.ofReal (CA * Real.sqrt γ))
    (V V₀ : Ω → HilbertVec d) (hV : MemLp V 32 μ) (hV₀ : MemLp V₀ 32 μ)
    (hVn : eLpNorm V 32 μ ≤ ENNReal.ofReal CV)
    (hV₀n : eLpNorm V₀ 32 μ ≤ ENNReal.ofReal CV) :
    let F ω := matToHilbertOperator d (A ω) (V ω - V₀ ω)
    MemLp F 10 μ ∧ eLpNorm F 10 μ ≤ ENNReal.ofReal ((CA * (CV + CV)) * Real.sqrt γ) := by
  intro F
  have hAs : AEStronglyMeasurable A μ := by
    let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    let : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    exact hA.aestronglyMeasurable
  have hr : (160 / 11 : ℝ).HolderTriple 32 10 := by norm_num [Real.holderTriple_iff]
  let : ENNReal.HolderTriple (ENNReal.ofReal (160 / 11)) 32 10 := by
    simpa only [ENNReal.ofReal_ofNat] using hr.ennrealOfReal
  obtain ⟨hF, hFn⟩ := reinsertion_mollified_matrix_moment
    (p := ENNReal.ofReal (160 / 11)) (q := 32) (r := 10) hAs hAp (hV.sub hV₀)
  refine ⟨hF, hFn.trans ?_⟩
  have hδ := reinsertion_first_moment_sub (by norm_num) hCV hCV hVn hV₀n
  calc
    _ ≤ ENNReal.ofReal (CA * Real.sqrt γ) * ENNReal.ofReal (CV + CV) := mul_le_mul' hAn hδ
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hCA (Real.sqrt_nonneg _))]
      congr 1
      ring

/-- Summing the leading term and all four remainders gives the order-ten
forcing bound in sections/05-contraction.tex:327–333. The common block
factor dominates each order-√γ remainder since h₀ ≥ 1. -/
theorem reinsertion_first_forcing_sum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (γ h₀ C D E : ℝ)
    (hγ : 0 ≤ γ) (hh₀ : 1 ≤ h₀) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (s : Bool) (K R₁ R₂ R₃ R₃₀ R₄ : Ω → HilbertVec d)
    (hK : MemLp K 10 μ) (hR₁ : MemLp R₁ 10 μ) (hR₂ : MemLp R₂ 10 μ)
    (hR₃ : MemLp R₃ 10 μ) (hR₃₀ : MemLp R₃₀ 10 μ) (hR₄ : MemLp R₄ 10 μ)
    (hKn : eLpNorm K 10 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * h₀)))
    (hR₁n : eLpNorm R₁ 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ))
    (hR₂n : eLpNorm R₂ 10 μ ≤ ENNReal.ofReal (D * Real.sqrt γ))
    (hR₃n : eLpNorm R₃ 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ))
    (hR₃₀n : eLpNorm R₃₀ 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ))
    (hR₄n : eLpNorm R₄ 10 μ ≤ ENNReal.ofReal (E * Real.sqrt γ)) :
    let t := if s then -(1 : ℝ) else 1
    let H := t • K + t • R₁ + R₂ + (R₃ - R₃₀) + R₄
    MemLp H 10 μ ∧ eLpNorm H 10 μ ≤ ENNReal.ofReal ((4 * C + D + E) * Real.sqrt (γ * h₀)) := by
  intro t H
  have hs : ∀ f : Ω → HilbertVec d, eLpNorm (t • f) 10 μ = eLpNorm f 10 μ := by
    intro f
    cases s <;> simp only [t, Bool.false_eq_true, ite_false, one_smul, ite_true, neg_smul, eLpNorm_neg]
  have hS : Real.sqrt γ ≤ Real.sqrt (γ * h₀) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hγ hh₀)
  let a := Real.sqrt (γ * h₀)
  let b := Real.sqrt γ
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h₁ : eLpNorm (t • K + t • R₁) 10 μ ≤ ENNReal.ofReal (C * a + C * b) :=
    reinsertion_first_moment_add (mul_nonneg hC ha) (mul_nonneg hC hb)
      ((hs K).trans_le hKn) ((hs R₁).trans_le hR₁n)
  have h₂ := reinsertion_first_moment_add (add_nonneg (mul_nonneg hC ha) (mul_nonneg hC hb))
    (mul_nonneg hD hb) h₁ hR₂n
  have h₃ := reinsertion_first_moment_sub (by norm_num) (mul_nonneg hC hb) (mul_nonneg hC hb) hR₃n hR₃₀n
  have h₄ := reinsertion_first_moment_add
    (add_nonneg (add_nonneg (mul_nonneg hC ha) (mul_nonneg hC hb)) (mul_nonneg hD hb))
    (add_nonneg (mul_nonneg hC hb) (mul_nonneg hC hb)) h₂ h₃
  have h₅ := reinsertion_first_moment_add
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC ha) (mul_nonneg hC hb)) (mul_nonneg hD hb))
      (add_nonneg (mul_nonneg hC hb) (mul_nonneg hC hb))) (mul_nonneg hE hb) h₄ hR₄n
  refine ⟨((((hK.const_smul t).add (hR₁.const_smul t)).add hR₂).add (hR₃.sub hR₃₀)).add hR₄,
    h₅.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hC' : C * b ≤ C * a := mul_le_mul_of_nonneg_left hS hC
  have hD' : D * b ≤ D * a := mul_le_mul_of_nonneg_left hS hD
  have hE' : E * b ≤ E * a := mul_le_mul_of_nonneg_left hS hE
  nlinarith only [hC', hD', hE']

end SpontaneousStochasticity.Reinsert
