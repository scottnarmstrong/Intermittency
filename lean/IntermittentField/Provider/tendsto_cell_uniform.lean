module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Corollaries.Nested.Core
import IntermittentField.Limits.Convergence.PolyGrowth

/-! # Proof of `IntermittentField.tendsto_cell_uniform`

Corollary 3.7(a) (`sections/01-statements.tex:304-318`; proof `06:123`--`06:125`): the case `r = 1`
of `Corollaries.Nested.nested_core`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_cell_uniform (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun N y ω ↦
      (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
        energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Y : Ω₀ → Mat d × Mat d := fun ω ↦
        (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
            MatrixChaos.brownianSL hG₀ lam.toNNReal ω))
      (∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
      (∀ g : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) ∧
      (∀ g : Mat d × Mat d → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) := by
  have : NeZero d := ⟨by omega⟩
  intro X Ω₀ _ P₀ _ G₀ hG₀ Y
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hso : ∀ (N : ℕ) (y : Fin d → ℤ), SecondOrder.soCentre (n N) (n N + 2) y = y := fun N y ↦
    funext fun i ↦ by simp [SecondOrder.soCentre]
  obtain ⟨c1, c2, c3, -⟩ := Corollaries.Nested.nested_core hd cstar hcstar 1 le_rfl R γ hγ hγ0 M hM hRot m
    (fun N _ ↦ n N) (fun N _ _ _ ↦ le_rfl) hn hϱ (fun _ ↦ lam) (fun _ ↦ hlam) (fun _ ↦ hlim)
    (fun N y ω _ ↦ X N y ω) (fun N y ω j ↦ by simp only [hso]; rfl) Ω₀ P₀ G₀ hG₀ Ω₀ P₀
    (fun _ ω ↦ MatrixChaos.brownianSL hG₀ lam.toNNReal ω) (iIndepFun.of_subsingleton)
    (fun j ↦ by
      have hj : (j : ℕ) = 0 := by omega
      simp only [hj, ite_true, sub_zero]
      exact IdentDistrib.refl (MatrixChaos.brownianSL hG₀ lam.toNNReal).aestronglyMeasurable.aemeasurable)
    (fun ω _ ↦ Y ω) (fun ω j ↦ by fin_cases j; simp [Y, List.finRange_succ])
  refine ⟨fun N y hy ↦ (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (c1 N y hy),
    fun g ↦ c2 (g.compContinuous ⟨fun x ↦ x 0, continuous_apply 0⟩), fun g hg hgp ↦ ?_⟩
  obtain ⟨Cg, q, hq⟩ := hgp
  obtain ⟨Cg', hq'⟩ := cvlaw_polyGrowth_nonneg_exponent hg hq
  refine c3 (fun x ↦ g (x 0)) (hg.comp (continuous_apply 0)) ⟨|Cg'|, max q 0, fun x ↦ ?_⟩
  have h1 := Real.rpow_le_rpow (norm_nonneg (x 0)) (norm_le_pi_norm x 0) (le_max_right q 0)
  have h2 : 0 ≤ 1 + ‖x 0‖ ^ max q 0 := by positivity
  calc |g (x 0)| ≤ Cg' * (1 + ‖x 0‖ ^ max q 0) := hq' (x 0)
    _ ≤ |Cg'| * (1 + ‖x 0‖ ^ max q 0) := mul_le_mul_of_nonneg_right (le_abs_self _) h2
    _ ≤ |Cg'| * (1 + ‖x‖ ^ max q 0) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end

end IntermittentField.Provider
