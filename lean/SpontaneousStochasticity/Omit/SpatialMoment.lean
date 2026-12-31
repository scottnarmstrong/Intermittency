module

public import SpontaneousStochasticity.Energy.AverageMoment
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Spatial (L^2) readout of stationary omission moments -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad FractionalNecas
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-p form of the stationary spatial (L^2) estimate. It is
used for the order-32 Hessian and for the order-six errors in the
moving-average gradient in sections/05-contraction.tex:270–276. -/
theorem omission_spatial_l2_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : ShellSequence d → E} (hG : Measurable G) {p : ℝ} (hp : 2 ≤ p)
    (hGp : MemLp G (ENNReal.ofReal p) P.toMeasure) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    let D (ω : ShellSequence d) := normalizedL2On (openCube z r) (fun x => ‖shellRealization G ω x‖)
    MemLp D (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm D (ENNReal.ofReal p) P.toMeasure ≤ eLpNorm G (ENNReal.ofReal p) P.toMeasure := by
  intro D
  let η := necasCubeMeasure z r
  let : IsProbabilityMeasure η := ⟨by
    dsimp only [η]
    rw [necas_cube_measure_eq_restrict z hr, Measure.smul_apply, Measure.restrict_apply_univ,
      Classical.volume_openCube_side z hr, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le _)),
      inv_mul_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one]⟩
  let Q := openCube z r
  let μ := P.toMeasure
  let ν : Measure (Vec d) := volume.restrict Q
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqfin : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq2 : 2 ≤ q := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hQ : volume Q < ∞ := by
    change volume (openCube z r) < ∞
    rw [Classical.volume_openCube_side z hr]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hQ.ne
  have hG2 : MemLp G 2 μ := hGp.mono_exponent hq2
  have hg := memLp_shellRealization hG2 hP ν
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have havg : AEStronglyMeasurable (fun ω => volumeAverage Q
      (fun x => ‖shellRealization G ω x‖ ^ 2)) μ :=
    (hi.integral_prod_left.const_mul (volume Q).toReal⁻¹).aestronglyMeasurable
  have hD : AEStronglyMeasurable D μ := Real.continuous_sqrt.comp_aestronglyMeasurable havg
  have hpoint : ∀ᵐ ω ∂μ, ‖D ω‖ₑ ^ p ≤ ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ p ∂η := by
    filter_upwards [ae_memLp_two_shellRealization hP hG hG2 η] with ω hω
    have hD0 : 0 ≤ D ω := normalizedL2On_nonneg _ _
    rw [← ofReal_norm, Real.norm_of_nonneg hD0, Energy.block_normalizedL2On_eq_eLpNorm z hr hω]
    have hm := eLpNorm_le_eLpNorm_of_exponent_le (μ := η) (f := shellRealization G ω) hq2
    refine (ENNReal.rpow_le_rpow hm hp0.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqfin hω.aestronglyMeasurable,
      hq, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hf : Measurable (fun ω => ‖G ω‖ₑ ^ p) := hG.enorm.pow_const _
  have hlin : (∫⁻ ω, ∫⁻ x, ‖shellRealization G ω x‖ₑ ^ p ∂η ∂μ) = ∫⁻ ω, ‖G ω‖ₑ ^ p ∂μ := by
    have hprod := lintegral_prod ((fun ω => ‖G ω‖ₑ ^ p) ∘ T)
      (μ := μ) (ν := η) (hf.comp hT).aemeasurable
    refine hprod.symm.trans ?_
    have hmap := lintegral_map (μ := μ.prod η) hf hT
    refine hmap.symm.trans ?_
    rw [map_shell_shift_prod hP η, measure_univ, one_smul]
  have hbound : eLpNorm D q μ ≤ eLpNorm G q μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqfin hD,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqfin hG.aestronglyMeasurable, hq]
    exact ENNReal.rpow_le_rpow ((lintegral_mono_ae hpoint).trans_eq hlin) (by positivity)
  exact ⟨hbound.trans_lt hGp.eLpNorm_lt_top, hbound⟩

end SpontaneousStochasticity.Omit
