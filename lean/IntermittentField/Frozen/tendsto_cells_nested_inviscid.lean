module

import IntermittentField.Provider.tendsto_cells_nested_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_cells_nested_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:304-318`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.7(b) at `ν = 0`: nested cells (0-based: `n 0 = n_1 ≥ … ≥ n (r−1) = n_r`), with the
energy tensors and polynomial growth. `Q_r` uniform in `𝒞_{n_r}(□_{m−2})`, `Q_j ⊇ Q_r` the cell of
scale `n_j` (AZ's `SecondOrder.soCentre`, characterized by `soCentre_iff`); the limit `X_j ⋯ X_1` with `X`
independent, `X_j ∼ F_{λ_j − λ_{j−1}}`, `λ_0 = 0` (non-vacuous: `exists_iIndepFun_brownianSL`). -/
theorem tendsto_cells_nested_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin r → Mat d × Mat d := fun N y ω j ↦
      (inviscidCellMatrix (m N) (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j) ω,
        ((volume (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j))).toReal)⁻¹ •
            Mγ N ω (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)))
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
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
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
          ∂(M N).P.toMeasure) atTop (𝓝 0)) :=
  by exact IntermittentField.Provider.tendsto_cells_nested_inviscid d hd cstar hcstar r hr γ hγ hγ0 M hM hRot m n hanti hn Mγ hMγ lam hlam hlim

end

end IntermittentField
