module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Model.Law.Completion
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The probability measure tilted by the observation -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem observationTilt_nonneg (M : ABKModel d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n) (p : ℝ) (z : Vec d) (c : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ observationTilt M n e' obs p z c ω := by
  unfold observationTilt latticeAverage
  refine div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  apply finsum_nonneg
  intro i
  exact finsum_nonneg fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _

theorem sigmaLE_le_completed (M : ABKModel d) (c : ℤ) :
    sigmaLE M c ≤ (inferInstance : MeasurableSpace
      (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) := by
  apply sup_le
  · intro s hs
    exact (Cutoff.shellIndexSigma_le_borel _ _ hs).nullMeasurableSet
  · exact MeasurableSpace.generateFrom_le fun s hs ↦ NullMeasurableSet.of_null hs

/-- Completing the probability space does not change an a.e.-measurable
nonnegative integral. -/
theorem conditional_lintegral_completion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) :
    (∫⁻ ω, f ω ∂P.completion) = ∫⁻ ω, f ω ∂P := by
  let m := (inferInstance : MeasurableSpace Ω)
  let m' := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
  have hle : m ≤ m' := fun _ hs ↦ hs.nullMeasurableSet
  have ht : @Measure.trim Ω m m' P.completion hle = P := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hle hs
  have hfm : AEMeasurable f (@Measure.trim Ω m m' P.completion hle) := ht.symm ▸ hf
  exact (lintegral_trim_ae hle hfm).symm.trans (congrArg (fun μ : Measure Ω ↦ ∫⁻ ω, f ω ∂μ) ht)

/-- Proposition 8.2 (density). Given the normalization and measurability in (8.14) and the second
moment bound in (8.15), the density is admissible with the very same constant C as in the second
moment bound. -/
theorem observationTilt_density_of_inputs (C : ℝ) (hC : 1 ≤ C)
    (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (hp : 2 ≤ p) (z : Vec d) (c : ℤ)
    (e_slopes_tilt :
      Measurable[sigmaLE M c] (observationTilt M n e' obs p z c) ∧
      (∫⁻ ω, ENNReal.ofReal (observationTilt M n e' obs p z c ω) ∂M.P.toMeasure) = 1)
    (e_mean_insert :
      (∫⁻ ω, (ENNReal.ofReal (observationTilt M n e' obs p z c ω)) ^ (2 : ℕ)
        ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p)) :
    let ζ := fun ω ↦ (1 + observationTilt M n e' obs p z c ω) / 2
    let μ := M.P.toMeasure.completion
    (∀ ω, 0 ≤ ζ ω) ∧ Measurable[sigmaLE M c] ζ ∧
    (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 ∧
    (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C ^ p) ∧
    ENNReal.ofReal (C ^ p) ≤ ENNReal.ofReal (C ^ (4 * p)) := by
  let Z := observationTilt M n e' obs p z c
  let P := M.P.toMeasure
  have hZ : ∀ ω, 0 ≤ Z ω := observationTilt_nonneg M n e' obs p z c
  have hZm : Measurable[sigmaLE M c] Z := e_slopes_tilt.1
  have hZae : AEMeasurable Z P :=
    (show NullMeasurable Z P from hZm.mono (sigmaLE_le_completed M c) le_rfl).aemeasurable
  have hζae : AEMeasurable (fun ω ↦ ENNReal.ofReal ((1 + Z ω) / 2)) P :=
    ((aemeasurable_const.add hZae).div_const 2).ennreal_ofReal
  have hmass := e_slopes_tilt.2
  have hsecond := e_mean_insert
  have hCpow : 1 ≤ ENNReal.ofReal (C ^ p) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hC (by linarith))
  dsimp only
  change (∀ ω, 0 ≤ (1 + Z ω) / 2) ∧
    Measurable[sigmaLE M c] (fun ω ↦ (1 + Z ω) / 2) ∧
    (∫⁻ ω, ENNReal.ofReal ((1 + Z ω) / 2) ∂P.completion) = 1 ∧
    (∫⁻ ω, (ENNReal.ofReal ((1 + Z ω) / 2)) ^ (2 : ℕ) ∂P.completion) ≤ ENNReal.ofReal (C ^ p) ∧
    ENNReal.ofReal (C ^ p) ≤ ENNReal.ofReal (C ^ (4 * p))
  refine ⟨fun ω ↦ by linarith [hZ ω], (measurable_const.add hZm).div_const 2, ?_, ?_, ?_⟩
  · rw [conditional_lintegral_completion P _ hζae]
    have he (ω : ℤ → ShellField d) :
        ENNReal.ofReal ((1 + Z ω) / 2) = (1 / 2) * (1 + ENNReal.ofReal (Z ω)) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (hZ ω)]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simp_rw [he]
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, hmass]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [conditional_lintegral_completion P _ (hζae.pow_const 2)]
    calc
      _ ≤ ∫⁻ ω, (1 / 2) * (1 + (ENNReal.ofReal (Z ω)) ^ (2 : ℕ)) ∂P := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal ((1 + Z ω) / 2) ^ (2 : ℕ) ≤ (1 / 2) * (1 + ENNReal.ofReal (Z ω) ^ (2 : ℕ))
        rw [← ENNReal.ofReal_pow (by linarith [hZ ω])]
        have he : (1 / 2 : ℝ≥0∞) * (1 + ENNReal.ofReal (Z ω) ^ (2 : ℕ)) =
            ENNReal.ofReal ((1 + (Z ω) ^ 2) / 2) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_pow (hZ ω)]
          rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [he]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (Z ω - 1)])
      _ = (1 / 2) * (1 + ∫⁻ ω, (ENNReal.ofReal (Z ω)) ^ (2 : ℕ) ∂P) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
      _ ≤ (1 / 2) * (ENNReal.ofReal (C ^ p) + ENNReal.ofReal (C ^ p)) :=
        mul_le_mul' le_rfl (add_le_add hCpow hsecond)
      _ = _ := by
        rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hC (by linarith))

end AZCondensed.Slopes
