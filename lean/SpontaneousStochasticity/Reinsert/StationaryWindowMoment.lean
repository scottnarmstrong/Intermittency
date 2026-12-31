module

public import SpontaneousStochasticity.Grad.Realization
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Spatial averaging of the mollified-gradient moment -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad
open scoped ENNReal

private theorem reinsertion_slice_norm_measurable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ShellSequence d → E} (hF : Measurable F) (η : Measure (Vec d)) [IsFiniteMeasure η]
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) :
    Measurable (fun ω => eLpNorm (shellRealization F ω) p η) := by
  have h := (measurable_shellRealization (hF.enorm.pow_const p.toReal)).lintegral_prod_right' (ν := η)
  convert h.pow_const (1 / p.toReal) using 1
  funext ω
  have hω : Measurable (shellRealization F ω) :=
    (measurable_shellRealization hF).comp measurable_prodMk_left
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hω.aestronglyMeasurable]
  rfl

/-- At every spatial probability window, the spatial order-two norm of a
stationary field has its order-`p` moment bounded by the same moment at the
origin. The cases `p = 10` and `p = 4` are used in returning from the
mollified field to the local oscillation at sections/05-contraction.tex:339,346. -/
theorem reinsertion_stationary_window_moment {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ShellSequence d → E} (hF : Measurable F)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) (hLp : MemLp F p P.toMeasure) :
    MemLp (fun ω => eLpNorm (shellRealization F ω) 2 η) p P.toMeasure ∧
      eLpNorm (fun ω => eLpNorm (shellRealization F ω) 2 η) p P.toMeasure ≤ eLpNorm F p P.toMeasure := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hp).ne'
  let X (ω : ShellSequence d) := eLpNorm (shellRealization F ω) p η
  let Y (ω : ShellSequence d) := eLpNorm (shellRealization F ω) 2 η
  have hX := reinsertion_slice_norm_measurable hF η hp0 hpt
  have hY := reinsertion_slice_norm_measurable hF η (p := 2) (by norm_num) (by simp)
  have he : eLpNorm X p P.toMeasure = eLpNorm F p P.toMeasure := by
    let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
    have hT : MeasurePreserving T (P.toMeasure.prod η) P.toMeasure := by
      refine ⟨measurable_shellRealization measurable_id, ?_⟩
      rw [map_shell_shift_prod hP η, measure_univ, one_smul]
    have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hpow (ω : ShellSequence d) : X ω ^ p.toReal =
        ∫⁻ y, ‖shellRealization F ω y‖ₑ ^ p.toReal ∂η := by
      have hm : Measurable (shellRealization F ω) :=
        (measurable_shellRealization hF).comp measurable_prodMk_left
      dsimp only [X]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hm.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpp.ne', ENNReal.rpow_one]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hX.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hF.aestronglyMeasurable]
    simp only [enorm_eq_self]
    congr 1
    calc
      (∫⁻ ω, X ω ^ p.toReal ∂P.toMeasure) =
          ∫⁻ ω, ∫⁻ y, ‖shellRealization F ω y‖ₑ ^ p.toReal ∂η ∂P.toMeasure := by
        simp_rw [hpow]
      _ = ∫⁻ z : ShellSequence d × Vec d, ‖F (T z)‖ₑ ^ p.toReal ∂(P.toMeasure.prod η) :=
        (lintegral_prod (μ := P.toMeasure) (ν := η) (fun z => ‖F (T z)‖ₑ ^ p.toReal)
          ((hF.enorm.pow_const p.toReal).comp hT.measurable).aemeasurable).symm
      _ = ∫⁻ ω, ‖F ω‖ₑ ^ p.toReal ∂P.toMeasure :=
        hT.lintegral_comp (hF.enorm.pow_const p.toReal)
  have hn : eLpNorm Y p P.toMeasure ≤ eLpNorm F p P.toMeasure := by
    rw [← he]
    apply eLpNorm_mono_enorm hY.aestronglyMeasurable
    intro ω
    simpa only [X, Y, enorm_eq_self] using
      eLpNorm_le_eLpNorm_of_exponent_le (f := shellRealization F ω) (μ := η) hp
  exact ⟨memLp_iff.mpr (hn.trans_lt hLp.eLpNorm_lt_top), hn⟩

end SpontaneousStochasticity.Reinsert
