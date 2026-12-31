module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Strongrate.DepthMoment
import SpontaneousStochasticity.Strongrate.AdmissibleHolderRegularity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The common fixed-viscosity Hölder majorant and its moment -/

public section

namespace SpontaneousStochasticity.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal NNReal

private theorem strongrate_factor_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 2 ≤ d) {X : Ω → ℕ} (hX : Measurable X)
    {B : ℝ}
    (h : (∫⁻ w, ENNReal.ofReal ((3 : ℝ) ^ (2 * (d : ℝ) * (X w : ℝ))) ∂P) ≤
      ENNReal.ofReal B) :
    let Z := fun w => (3 : ℝ) ^ ((X w : ℝ) / 4)
    eLpNorm Z (8 * (d : ℝ≥0∞)) P ≤ ENNReal.ofReal (max 1 B) := by
  intro Z
  let p : ℝ≥0 := 8 * (d : ℝ≥0)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (1 : ℝ) ≤ (p : ℝ) := by
    change 1 ≤ 8 * (d : ℝ)
    linarith only [hd']
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, NNReal.coe_zero] at hp
    norm_num at hp
  have hZ : Measurable Z :=
    (Measurable.of_discrete (f := fun n : ℕ => (3 : ℝ) ^ ((n : ℝ) / 4))).comp hX
  have he (w : Ω) : ‖Z w‖ₑ ^ (p : ℝ) =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * (d : ℝ) * (X w : ℝ))) := by
    have hz : 0 < Z w := Real.rpow_pos_of_pos (by norm_num) _
    rw [← ofReal_norm, Real.norm_of_nonneg hz.le, ENNReal.ofReal_rpow_of_pos hz]
    dsimp only [Z]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    change ((X w : ℝ) / 4) * (8 * (d : ℝ)) = _
    ring
  change eLpNorm Z (p : ℝ≥0∞) P ≤ _
  rw [eLpNorm_nnreal_eq_lintegral hp0 hZ.aestronglyMeasurable, lintegral_congr he]
  have hq : 0 ≤ 1 / (p : ℝ) := by positivity
  have hq1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hp)).2 hp
  refine (ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 B))) hq).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le (le_max_left 1 B))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B) hq1

/-- The statement on the Hölder moments, from the cutoff and Newtonian results, without further
hypotheses. -/
theorem holderMomentsStmt_cond : Interfaces.Strongrate.holderMomentsStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨kR, C1R, Creg, gammaR, hregular⟩ := CutoffRegularity.cutoff_regularity d cstar hcstar
  have hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg :=
    ⟨kR, C1R, gammaR, hregular⟩
  obtain ⟨kC, C1, C, gamma0, hCr, hC, hg0, hcap, hsmall0, hreg⟩ :=
    strongrate_holder_regularity_of_admissible d cstar hd hcstar Creg hCreg
  obtain ⟨B, _, hmoment⟩ := strongrate_depth_moment d hd Creg hCr
  refine ⟨C * max 1 B, gamma0, by positivity, hg0, hcap, ?_⟩
  intro gamma hg hsmall P hP nu lam _
  let X := CutoffRegularity.literalCutoffDepth hP nu C1 (1 / 2) kC 1 (0 : Vec d)
  let Z := fun w => (3 : ℝ) ^ ((X w : ℝ) / 4)
  let M := C * (1 + (lam : ℝ)⁻¹)
  have hM : 1 ≤ M := hC.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (inv_nonneg.mpr lam.property.le)))
  obtain ⟨hX, htail, hbound⟩ := hreg gamma hg hsmall P hP nu lam
  have hsmall' : 32 * d * Creg * gamma * Real.log 3 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity))
      (Real.log_nonneg (by norm_num))).trans hsmall0
  have hZ := strongrate_factor_eLpNorm hd hX (hmoment P.toMeasure X hX gamma hg hsmall' htail)
  let H := fun w => M * Z w
  have hZm : Measurable Z :=
    (Measurable.of_discrete (f := fun n : ℕ => (3 : ℝ) ^ ((n : ℝ) / 4))).comp hX
  refine ⟨H, measurable_const.mul hZm, ?_, ?_, hbound⟩
  · intro j
    exact hM.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by norm_num) (by positivity)))
  · change eLpNorm (M • Z) _ _ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (zero_le_one.trans hM)]
    refine (mul_le_mul_right hZ _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hM)]
    congr 1
    dsimp only [M]
    ring

end SpontaneousStochasticity.Strongrate
