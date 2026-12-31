module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import ScalarMultifractal.Dimension.Upper.DimUpper
import ScalarMultifractal.Dimension.Upper.Main

/-! # Proof of `dim_upper`

Source: *The multifractal structure*, `sections/02-results.tex:34-44`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.3 (upper bound, `02-results.tex:34–44`), with `q = 1 − ε/(10(2d + 1))`,
`α₁ = 2γ/(d + 2) (1 − 2ε/5)` and `θ = d − 2γ/(d + 2) (1 − ε)`. (a) For a cell `I₀ = 3^{−n₀} z + □_{−n₀}` with
`closure I₀ ⊆ D` and each `q′ ∈ [q, 1)` there is `C₁` (data, `ε`, `γ`, `I₀`, `q′`; not the law) such that, at
every depth `N = n₀ + k ≥ n₀`, `F = ⨍_{P ∈ 𝒞_{−N}(I₀)} (tr 𝕐_P)^{q′}` (`tr 𝕐_P = τ(P)/|P|`) is a.e. measurable
and `𝔼 F ≤ C₁ 3^{−α₁(1−q′)N}` ((e.dm.frac) at `q′ = q`); almost surely, for all `q′ ∈ [q, 1)` at once, the
upper limit of `N⁻¹ log₃ F` is at most `−α₁(1 − q′)` (`log 0 = −∞`). (b) Almost surely `Dim_loc ≤ θ` `τ`-a.e.,
`μ_tr`-a.e. and, for every unit `ξ` at once, `μ_ξ`-a.e.; `τ` is carried by a Borel set of packing dimension at
most `θ`, and is singular with respect to Lebesgue measure. -/
theorem dim_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let q : ℝ := 1 - ε / (10 * (2 * d + 1))
      let α1 : ℝ := 2 * γ / (d + 2) * (1 - 2 * ε / 5)
      let θ : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
      (∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
        ∀ q' : ℝ, ∀ hq'0 : 0 < q', q ≤ q' → q' < 1 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ k : ℕ,
          let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q' hq'0 z (-n0)
              (-(n0 + k)) (by omega)
          AEMeasurable F M.P.toMeasure ∧
            ∫⁻ ω, F ω ∂M.P.toMeasure ≤
              ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(α1 * (1 - q') * ((n0 : ℝ) + k))))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            ∀ q' : ℝ, ∀ hq'0 : 0 < q', q ≤ q' → q' < 1 →
            limsup (fun k : ℕ ↦ ENNReal.log (cellDensityAvg (traceMeasure (μ ω) hA) q' hq'0 z (-n0)
                (-(n0 + k)) (by omega)) * ((((n0 : ℝ) + k) * Real.log 3)⁻¹ : ℝ))
              atTop ≤ ((-(α1 * (1 - q')) : ℝ) : EReal)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ᵐ x ∂traceMeasure (μ ω) hA, upperLocalDim (traceMeasure (μ ω) hA) x ≤ θ) ∧
          (∀ᵐ x ∂centralTraceMeasure (μ ω) hA,
            upperLocalDim (centralTraceMeasure (μ ω) hA) x ≤ θ) ∧
          (∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
            upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤ θ) ∧
          (∃ E : Set (Vec d), MeasurableSet E ∧ traceMeasure (μ ω) hA Eᶜ = 0 ∧ packingDim E ≤ θ) ∧
          traceMeasure (μ ω) hA ⟂ₘ volume :=
  Dimension.Upper.dim_upper_of_block_fractional_moment d hd cstar hcstar
    (Dimension.Upper.exists_lintegral_block_le d hd cstar hcstar κ hκ)

end

end ScalarMultifractal.Provider
