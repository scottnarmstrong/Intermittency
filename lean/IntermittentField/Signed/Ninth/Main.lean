module

public import IntermittentField.Signed.Ninth.Cauchy
public import IntermittentField.Signed.Ninth.Limit
import IntermittentField.Signed.Ninth.Meas
import MatrixChaos.Common.RandDist.Test

/-!
# The limit `T_{A_*} e` of Remark 3.3: first conjunct of `centralNinth`

`sections/07-inviscid.tex:290-296`, `sections/01-statements.tex:213-215`. For a unit vector `e`, there is a functional
`T`, linear in the test matrix for every `ω`, such that `ω ↦ ‖𝟙_{A_*} J^ν_0 e eᵀ - T‖_{H^{-s}}` is a.e.-measurable and
`E ‖𝟙_{A_*} J^ν_0 e eᵀ - T‖^p_{H^{-s}} → 0` as `ν ↓ 0`, for every `s > γ/2` and `p ≥ 1`: the family is `L^p`-Cauchy
(`cnlim_cauchy`), pairings are measurable and continuous linear functionals (`cnlim_measurable_L`,
`cnlim_continuous_L`, `cnlim_isLinearMap_L`), and `cnlim_construct` produces the limit.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **The limit exists** (first conjunct of `centralNinth`; `cnlim_IsLimit` is its `IsLimit`, with `Lν = cnlim_L e`):
for `γ ≤ γ_A` and a rotation-invariant shell model, for every unit vector `e` there is a functional `T`, linear
for every `ω`, with `IsLimit T s p` for all `s > γ/2` and `p ≥ 1`. -/
theorem cnlim_isLimit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, vecDot e e = 1 →
      ∃ T : (ℤ → ShellField d) → CnTest d → ℝ,
        ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → cnlim_IsLimit M e T s p := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hcau⟩ := cnlim_cauchy d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e he ↦ ?_⟩
  obtain ⟨T, hTlin, hT⟩ := cnlim_construct (P := M.P.toMeasure) (cnlim_L e) (fun ν ω ↦ cnlim_isLinearMap_L e ν ω)
    (s₀ := γ / 2)
    (fun ν μ s _ ↦ MatrixChaos.RandDist.aemeasurable_sobolevNegNorm s
      (fun Φ ↦ (cnlim_measurable_L e ν Φ).sub (cnlim_measurable_L e μ Φ))
      (Filter.Eventually.of_forall fun ω ↦ (cnlim_continuous_L e ν ω).sub (cnlim_continuous_L e μ ω)))
    (fun s hs p hp ε hε ↦ hcau γ hγ hle M hM hrot e he s hs p hp ε hε)
  exact ⟨T, fun s hs p hp ↦ ⟨hTlin, (hT s hs).1, (hT s hs).2 p hp⟩⟩

end IntermittentField
