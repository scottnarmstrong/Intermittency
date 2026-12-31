module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import ScalarMultifractal.Oscillation.Recursion.Iterate

/-!
# The oscillation moments on the enlarged interval of orders

Proposition 6.5(a) (`sections/06-pressure.tex:97-102`) for the orders of `[(1 + p₀)/2, P + 1]`. It is the bound
`Oscillation.Recursion.exists_sum_osc_le` for the orders of `[1, P + 1]`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Increments

noncomputable section

/-- Proposition 6.5(a) on the enlarged interval (`06-pressure.tex:93–106`, proof `06-pressure.tex:110–130`, which
proves the bound for `p ∈ [p₁, P₁]`). `γ₀` is an existential constant of the data, `p₀`, `P`. For `γ ≤ γ₀` and every
compact `K ⊂ D` there are `C_K` and a depth `N₀ ≥ 2` (data, `p₀`, `P`, `γ`, `K`; before the law and the slopes) such
that for every law, unit `ξ`, `p ∈ [p₁, P₁]`, unit `e′` and `N ≥ N₀`: each `(3^N osc_I u_ξ)^p`, `I` a cell of scale
`−N` meeting `K`, is a.e. measurable, `𝒮⁰_p(N) < ∞`, and `∑_I |I| 𝔼 (3^N osc_I u_ξ)^p ≤ C_K (N + 3)^{C_K} 𝒮⁰_p(N)`. -/
theorem oscillations_increments_early (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P →
    let p1 : ℝ := (1 + p0) / 2
    let P1 : ℝ := P + 1
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
      ∃ CK : ℝ, 0 < CK ∧ ∃ N0 : ℕ, ∃ _hN0 : 2 ≤ N0,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p ∈ Set.Icc p1 P1,
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ N : ℕ, ∀ hN : N0 ≤ N,
        let cells : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧
          (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩ K).Nonempty}
        let oscI : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
          (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam
            (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p
        (∀ y ∈ cells, AEMeasurable (oscI y) M.P.toMeasure) ∧
        inviscidStructureFn M e' p N (by omega) < ⊤ ∧
        ∑ᶠ y ∈ cells, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
            ∫⁻ ω, oscI y ω ∂M.P.toMeasure ≤
          ENNReal.ofReal (CK * ((N : ℝ) + 3) ^ CK) * inviscidStructureFn M e' p N (by omega) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P h1 _ h3 p1 P1
  obtain ⟨γ0, hγ0, H⟩ := Oscillation.Recursion.exists_sum_osc_le d hd cstar hcstar (P + 1) (by linarith)
  refine ⟨γ0, hγ0, fun γ hγ hle K hK hKD ↦ ?_⟩
  obtain ⟨CK, hCK, N0, hN0, H⟩ := H γ hγ hle K hK hKD
  exact ⟨CK, hCK, N0, hN0, fun M hM hrot ξ hξ p hp ↦
    H M hM hrot ξ hξ p ⟨(by linarith : (1 : ℝ) ≤ (1 + p0) / 2).trans hp.1, hp.2⟩⟩

end

end ScalarMultifractal.Increments
