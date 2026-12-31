module

public import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Sobolev.Fractional.ConvexApproxGagliardoSmoothing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Moments of spatial averages of stationary gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open scoped ENNReal

/-- Spatial probability averaging contracts every finite stationary (L^p)
norm for (pgeq1). This applies in particular at order 64 to both
comparison slopes in sections/05-contraction.tex:235. -/
theorem omission_shell_average_moment {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] {p : ℝ} (hp : 1 ≤ p)
    {f : ShellSequence d → HilbertVec d} (hf : MemLp f (ENNReal.ofReal p) P.toMeasure) :
    let A := fun ω => ∫ x, shellRealization f ω x ∂η
    MemLp A (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm A (ENNReal.ofReal p) P.toMeasure ≤ eLpNorm f (ENNReal.ofReal p) P.toMeasure := by
  intro A
  let μ := P.toMeasure
  let g := Function.uncurry (shellRealization f)
  let r := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hrfin : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hr : r.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hg : MemLp g r (μ.prod η) := memLp_shellRealization hf hP η
  have hgint : Integrable g (μ.prod η) := hg.integrable (by
    change 1 ≤ ENNReal.ofReal p
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hgp := hg.integrable_norm_rpow hr0 hrfin
  rw [hr] at hgp
  have hj := lintegral_enorm_rpow_integral_le_lintegral_lintegral μ η
    (H := fun x ω => g (ω, x)) hp hgint.prod_right_ae hgp.prod_right_ae
    (hg.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
  have he (x : Vec d) : (∫⁻ ω, ‖g (ω, x)‖ₑ ^ p ∂μ) = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ := by
    let T := ShellField.translateSequence x
    have hT := Shell.measurePreserving_translate hP x
    have ha : AEMeasurable (fun ω => ‖f ω‖ₑ ^ p) (Measure.map T μ) :=
      hT.map_eq.symm ▸ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const p)
    have h := lintegral_comp' ha hT.measurable.aemeasurable
    rw [hT.map_eq] at h
    exact h
  simp_rw [he, lintegral_const, measure_univ, mul_one] at hj
  have hA : AEStronglyMeasurable A μ := hg.aestronglyMeasurable.integral_prod_right'
  have hbound : eLpNorm A r μ ≤ eLpNorm f r μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrfin hA,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrfin hf.aestronglyMeasurable, hr]
    exact ENNReal.rpow_le_rpow hj (by positivity)
  have hmem : MemLp A r μ := hbound.trans_lt hf.eLpNorm_lt_top
  exact And.intro hmem hbound

end SpontaneousStochasticity.Omit
