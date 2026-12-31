module

public import MatrixChaos.Composition.BackInv.Assembly.Parts
public import MatrixChaos.Composition.BackInv.Assembly.Pull
public import MatrixChaos.Composition.BackInv.Assembly.Sigma
public import MatrixChaos.Composition.BackInv.Dep.Export
public import MatrixChaos.Composition.BackInv.Step.Export
import MatrixChaos.Composition.Forward.Freezing

/-! # Per-step bounds for the telescoping sum

For one index `j < N` write `Z = Z_{j+1}(y)`, `Φ = Φ_{j+1}`, `e = e_j(Z)`, `𝒢 = 𝓕_{t_{j+1}, t}`,
`m = E[e | 𝒢]`, `D = DΦ(Z)`, `ξ = e - m`. Then
`Φ(Z + e) - Φ(Z) = R + D ξ + D m` with `R` the Taylor remainder, and
`E‖R‖ ≲ δ²`, `E‖D m‖ ≲ δ^{3/2}`, `E‖D ξ‖² ≲ δ²` (all times `1 + ‖y‖^q`), `D` is `𝒢`-measurable.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {s t : ℝ≥0}

/-- The derivative `DΦ_{j+1}(Z_{j+1})` is `𝓕_{t_{j+1}, t}`-measurable. -/
theorem stronglyMeasurable_fderiv_eulerFwdFrom (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hst : s ≤ t) {N j : ℕ} (hjN : j < N)
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable[compSigma P W (s + (j + 1) * (t - s) / N) t] Z) :
    StronglyMeasurable[compSigma P W (s + (j + 1) * (t - s) / N) t]
      fun ω => fderiv ℝ (eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))) (Z ω) := by
  have h := hW.isFlowDriver_forward hd hQ (s + (j + 1) * (t - s) / N) t
  have hπ : ∀ u ∈ eulerGridFrom s t N (j + 1) (N - (j + 1)),
      u ∈ Set.Icc (s + (j + 1) * (t - s) / N) t := by
    intro u hu
    refine ⟨?_, (mem_Icc_of_mem_eulerGridFrom hst (by omega) hu).2⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    calc s + (j + 1) * (t - s) / N ≤ s + ((j + 1 + i : ℕ) : ℝ≥0) * (t - s) / N := by
          gcongr
          push_cast
          exact le_self_add
      _ = _ := rfl
  have hm := h.measurable_fderiv_flowEuler_band (b := fun a _ => Real.sqrt (g a)) le_rfl hπ
  simp only [← eulerFwdFrom_eq_flowEuler] at hm
  exact (hm.comp (measurable_id.prodMk hZ)).stronglyMeasurable

end MatrixChaos
