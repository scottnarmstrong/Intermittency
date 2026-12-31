module

public import AnomalousScaling.Root.Algebra.Expansion
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Second moments from pure-factor fourth moments

The Hölder estimate for root expansions used at AZ 13:522.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra

/-- An expansion controls the second moment if its pure factors are controlled in fourth moment. -/
theorem Expansion.eLpNorm_two_le_norm_four {Ω Atom ι : Type*} [mΩ : MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {outside : MeasurableSpace Ω} (hle : outside ≤ mΩ)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Y) (CX : ℝ) (profile : ℕ → ℝ≥0∞)
    (hY : AEMeasurable Y μ) (hmeas : ∀ i, Measurable[mΩ] ((E.index i).eval countExp error))
    (hbound : ∀ i, eLpNorm ((E.index i).eval countExp error) 4 μ ≤ (E.index i).profile CX profile) :
    eLpNorm Y 2 μ ≤ E.norm CX profile 4 := by
  classical
  let : MeasurableSpace Ω := mΩ
  let f (i : ι) (ω : Ω) := E.coeff i ω * (E.index i).eval countExp error ω
  have hf (i : ι) : Measurable (f i) := ((E.measurable_coeff i).mono hle le_rfl).mul (hmeas i)
  have htwo {g : Ω → ℝ≥0∞} (hg : Measurable g) :
      eLpNorm g 2 μ = (∫⁻ ω, (g ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, enorm_eq_self] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by simp) hg.aestronglyMeasurable
  have hfour {g : Ω → ℝ≥0∞} (hg : Measurable g) :
      eLpNorm g 4 μ = (∫⁻ ω, (g ω) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, enorm_eq_self] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 4) (by norm_num) (by simp) hg.aestronglyMeasurable
  have hs (s : Finset ι) : Measurable (fun ω ↦ ∑ i ∈ s, f i ω) :=
    s.measurable_fun_sum fun i _ ↦ hf i
  have hsum : eLpNorm (fun ω ↦ ∑' i, f i ω) 2 μ ≤ ∑' i, eLpNorm (f i) 2 μ := by
    rw [htwo (Measurable.tsum hf)]
    have hm : Monotone fun s : Finset ι ↦ fun ω ↦ (∑ i ∈ s, f i ω) ^ (2 : ℝ) :=
      fun s t h ω ↦ ENNReal.rpow_le_rpow (Finset.sum_mono_set_of_nonneg (fun _ ↦ zero_le) h) (by norm_num)
    have hpow (ω : Ω) : (∑' i, f i ω) ^ (2 : ℝ) = ⨆ s, (∑ i ∈ s, f i ω) ^ (2 : ℝ) := by
      rw [ENNReal.tsum_eq_iSup_sum, ← ENNReal.orderIsoRpow_apply 2 (by norm_num),
        (ENNReal.orderIsoRpow 2 (by norm_num)).map_iSup]
      rfl
    simp_rw [hpow]
    rw [lintegral_iSup_directed_of_measurable (μ := μ) (fun s ↦ (hs s).pow_const _) hm.directed_le,
      ← ENNReal.orderIsoRpow_apply (1 / 2) (by norm_num),
      (ENNReal.orderIsoRpow (1 / 2) (by norm_num)).map_iSup, ENNReal.tsum_eq_iSup_sum]
    simp only [ENNReal.orderIsoRpow_apply]
    refine iSup_le fun s ↦ le_iSup_of_le s ?_
    rw [← htwo (hs s)]
    have he : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := funext fun ω ↦ (Finset.sum_apply ω s f).symm
    rw [he]
    exact eLpNorm_sum_le (by norm_num)
  refine (eLpNorm_mono_enorm_ae (g := fun ω ↦ ∑' i, f i ω) hY.aestronglyMeasurable
    (by simpa only [enorm_eq_self, f] using E.dominates)).trans (hsum.trans ?_)
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  have hc := (E.measurable_coeff i).mono hle le_rfl
  have hp := hmeas i
  have hmul : eLpNorm (f i) 2 μ ≤
      eLpNorm (E.coeff i) 4 μ * eLpNorm ((E.index i).eval countExp error) 4 μ := by
    rw [htwo (hf i), hfour hc, hfour hp]
    simp only [f, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hc.aemeasurable.pow_const (2 : ℝ)) (hp.aemeasurable.pow_const (2 : ℝ))
    have H' := ENNReal.rpow_le_rpow H (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using H'
  rw [mul_comm] at hmul
  exact hmul.trans (mul_le_mul' (hbound i) le_rfl)

end AnomalousScaling.Root.Algebra
