module

public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Model.Core.Model
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-! Marginal transport from a normalized shell to shell zero. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

/-- Composition with two measurable maps of the same law gives the same
sub-Gaussian norm for each measurable observable. -/
theorem psi2Norm_comp_eq_of_map_eq {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (he : Measure.map f μ = Measure.map g μ) {Y : X → E} (hY : Measurable Y) :
    psi2Norm (Y ∘ f) μ = psi2Norm (Y ∘ g) μ := by
  have hexp (t : ℝ) : ∫⁻ s, ENNReal.ofReal (Real.exp (‖(Y ∘ f) s‖ ^ 2 / t ^ 2)) ∂μ =
      ∫⁻ s, ENNReal.ofReal (Real.exp (‖(Y ∘ g) s‖ ^ 2 / t ^ 2)) ∂μ := by
    let F (z : X) := ENNReal.ofReal (Real.exp (‖Y z‖ ^ 2 / t ^ 2))
    have hm : Measurable F := ((hY.norm.pow_const 2).div_const _).exp.ennreal_ofReal
    change ∫⁻ s, F (f s) ∂μ = ∫⁻ s, F (g s) ∂μ
    rw [← lintegral_map hm hf, ← lintegral_map hm hg, he]
  simp only [psi2Norm, hexp]

/-- Undoing the amplitude and spatial scaling of a shell gives the
zero-shell marginal law. -/
theorem map_normalizedShell_eq_zero {d : ℕ} (M : ABKModel d) (k : ℤ) :
    Measure.map (fun sample : ℤ → ShellField d ↦
      ShellField.rescale ((3 : ℝ) ^ (M.gamma * (k : ℝ)))⁻¹ ((3 : ℝ) ^ k) (sample k)) M.P.toMeasure =
      Measure.map (fun sample : ℤ → ShellField d ↦ sample 0) M.P.toMeasure := by
  let a := (3 : ℝ) ^ (M.gamma * (k : ℝ))
  let r := (3 : ℝ) ^ k
  let R := ShellField.rescale (d := d) a⁻¹ r
  let S := ShellField.triadicScale (d := d) M.gamma k
  have hmR : Measurable R := (ShellField.continuous_rescale _ _).measurable
  have hmS : Measurable S := ShellField.measurable_triadicScale _ _
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hr : r ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 3) _).ne'
  have hRS : R ∘ S = id := by
    funext j
    apply ShellField.ext
    intro x
    change a⁻¹ • (a • j (r⁻¹ • (r • x))) = j x
    rw [inv_smul_smul₀ hr, inv_smul_smul₀ ha]
  have hM : Measure.map (fun sample : ℤ → ShellField d ↦ sample k) M.P.toMeasure =
      (Measure.map (fun sample : ℤ → ShellField d ↦ sample 0) M.P.toMeasure).map S := by
    simpa only [ShellField.shellMarginalLaw, ShellField.zeroShellLaw,
      ProbabilityMeasure.toMeasure_map] using
        congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  change Measure.map (R ∘ fun sample : ℤ → ShellField d ↦ sample k) M.P.toMeasure = _
  rw [← Measure.map_map hmR (ShellField.measurable_shellCoordinate k), hM,
    Measure.map_map hmR hmS, hRS, Measure.map_id]

end AnomalousScaling.Prelim.Shell
