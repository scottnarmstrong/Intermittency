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
public import AnomalousScaling.SecondOrder.Crude.Chain
import IntermittentField.Corollaries.Nested.Core

/-! # Proof of `IntermittentField.tendsto_cells_nested`

Corollary 3.7(b) at `ν > 0` (`sections/01-statements.tex:304-318`; proof `06:123`--`06:125`): `nested_core`, from
the translated cells of Theorem 3.6(a). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

open IntermittentField.Corollaries.Nested

noncomputable section

theorem tendsto_cells_nested (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N ⟨r - 1, by omega⟩ + 2) ≤ R)
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin r → Mat d × Mat d := fun N y ω j ↦
      (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω,
        energyTensor (M N) (m N) (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin r → Ω₁ → Mat d), iIndepFun Xl P₁ →
      (∀ j : Fin r, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀
        (lam j - if (j : ℕ) = 0 then 0 else lam ⟨j - 1, by omega⟩).toNNReal) P₁ P₀) →
      let Y : Ω₁ → Fin r → Mat d × Mat d := fun ω j ↦
        ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
          Real.exp (-lam j) •
            ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
              (((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))
      (∀ N, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
      (∀ g : (Fin r → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩)
          (m N - 2)) fun y ↦ Book.Ch02.matrixOperatorNorm ((X N y ω i).1 - (X N y ω j).1) ^ p)
          ∂(M N).P.toMeasure) atTop (𝓝 0)) := by
  have : NeZero d := ⟨by omega⟩
  intro X Ω₀ _ P₀ _ G₀ hG₀ Ω₁ _ P₁ _ Xl hind hlaw Y
  exact nested_core hd cstar hcstar r hr R γ hγ hγ0 M hM hRot m n hanti hn hϱ lam hlam hlim X
    (fun _ _ _ _ ↦ rfl) Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind hlaw Y (fun _ _ ↦ rfl)

end

end IntermittentField.Provider
