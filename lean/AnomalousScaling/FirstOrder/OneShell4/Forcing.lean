module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Shell.Forcing
import all AnomalousScaling.FirstOrder.OneShellA.Add
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox

/-!
# The partition forcing on the lower chain

AZ 13:398 uses the scalar oscillation control for the negative norm and
the fractional control for the fractional norm. The difference contains
two forcings of the same function.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_mono_of_abs_le)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The two bounds for the difference of the partition forcings, retaining the
separate scalar and fractional oscillation controls as in AZ 13:398. -/
theorem exists_oneShell_band_partition_forcing_le (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (L k : ℤ), k ≤ L →
      ∀ (y : Vec d) (t : ℤ), cube y t ⊆ cube z L →
      ∀ (w : H1Function (cube z L)) (J J' : ShellField d) (σ : ℝ), 0 < σ →
      let P := partitionForcing J k z L w.toFun
      let P' := partitionForcing J' k z L w.toFun
      let G := fun x ↦ P x - P' x
      let Z := σ⁻¹ * ((Root.shellSize 0 k (foNbhd k (cube y t)) J).toReal +
        (Root.shellSize 0 k (foNbhd k (cube y t)) J').toReal)
      MemVectorL2 (cube y t) G ∧ fracSeminorm s (cube y t) G ≠ ∞ ∧
        σ⁻¹ * normalizedL2On (cube y t) (fun x ↦ vecNorm (G x)) ≤
          C * Z * (foB0 z L k y t w.toFun).toReal ∧
        foNegForcing σ y t G ≤ C * Z * (foB0 z L k y t w.toFun).toReal ∧
        foForcing σ s y t G ≤
          C * (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) * Z * (foB s z L k y t w.toFun).toReal := by
  obtain ⟨C, hC, HC⟩ := fo_shell_forcing_cube d hs hs2
  refine ⟨2 * C, by positivity, ?_⟩
  intro z L k hk y t ht w J J' σ hσ P P' G Z
  let V := cube y t
  have hVm := (isBox_cube y t).isDomain.isOpen.measurableSet
  obtain ⟨hP₀, hP, hPf, hPa, -⟩ := HC z L k hk w J σ hσ y t ht
  obtain ⟨hP'₀, hP', hP'f, hP'a, -⟩ := HC z L k hk w J' σ hσ y t ht
  have hG : MemVectorL2 V G := hP.sub hP'
  have hfrac : fracSeminorm s V G ≤ 2 * (fracSeminorm s V P + fracSeminorm s V P') := by
    have H := osa_fracSeminorm_add_le s V hP.aemeasurable hP'.neg.aemeasurable
    change fracSeminorm s V G ≤ 2 * (fracSeminorm s V P + fracSeminorm s V (fun y ↦ -P' y)) at H
    simpa only [fracSeminorm_neg] using H
  have hGf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.mpr ⟨hPf, hP'f⟩)) hfrac
  have hnorm (F : Vec d → Vec d) (hF : MemVectorL2 V F) :
      MemScalarL2 V (fun x ↦ vecNorm (F x)) := by
    have hc := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm (d := d)
    have hm := (hc.measurable.comp_aemeasurable hF.aemeasurable).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, by
      simpa only [Function.comp_apply, vecNorm_sq_eq_vecNormSq] using
        (chain_integrable_vecNormSq hF).2⟩
  have hsum : normalizedL2On V (fun x ↦ vecNorm (G x)) ≤
      normalizedL2On V (fun x ↦ vecNorm (P x)) + normalizedL2On V (fun x ↦ vecNorm (P' x)) := by
    have hPm := hnorm P hP
    have hP'm := hnorm P' hP'
    refine (normalizedL2On_mono_of_abs_le hVm (hnorm G hG).integrable_sq
      (hPm.add hP'm).integrable_sq fun x _ ↦ ?_).trans (normalizedL2On_add_le hPm hP'm)
    rw [abs_of_nonneg (vecNorm_nonneg _)]
    change vecNorm (P x - P' x) ≤ vecNorm (P x) + vecNorm (P' x)
    rw [sub_eq_add_neg]
    have hn : vecNorm (-P' x) = vecNorm (P' x) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using chain_vecNorm_smul (-1) (P' x)
    exact (chain_vecNorm_add_le _ _).trans_eq (congrArg (_ + ·) hn)
  have hN : σ⁻¹ * normalizedL2On V (fun x ↦ vecNorm (G x)) ≤
      C * Z * (foB0 z L k y t w.toFun).toReal := by
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hσ.le)).trans ?_
    rw [mul_add]
    refine (add_le_add hP₀ hP'₀).trans_eq ?_
    dsimp only [Z]
    ring
  have hZ : 0 ≤ Z := mul_nonneg (inv_nonneg.2 hσ.le) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨hG, hGf, ?_, ?_, ?_⟩
  · exact hN.trans (by nlinarith only [mul_nonneg hC.le (mul_nonneg hZ
      (show 0 ≤ (foB0 z L k y t w.toFun).toReal from ENNReal.toReal_nonneg))])
  · exact (foNegForcing_le hσ y t hG).trans (by
      have hh := mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [mul_assoc] using hh)
  · let Q := (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0)
    have hQ : 0 < Q := Real.rpow_pos_of_pos three_pos _
    have ha (F : Vec d → Vec d) (M : ℝ)
        (H : σ⁻¹ * normalizedL2On V (fun x ↦ vecNorm (F x)) +
            (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) * foForcing σ s y t F ≤ M) :
        foForcing σ s y t F ≤ Q * M := by
      rw [Real.rpow_neg zero_le_three] at H
      exact (inv_mul_le_iff₀ hQ).1 ((le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le)
        (normalizedL2On_nonneg _ _))).trans H)
    have hF : foForcing σ s y t G ≤ 2 * (foForcing σ s y t P + foForcing σ s y t P') := by
      have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.mpr ⟨hPf, hP'f⟩)) hfrac
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hPf hP'f] at H
      unfold foForcing
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H
        (Real.rpow_nonneg zero_le_three _)) (inv_nonneg.2 hσ.le)).trans_eq ?_
      ring
    refine hF.trans ((mul_le_mul_of_nonneg_left (add_le_add (ha P _ hPa) (ha P' _ hP'a))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
    dsimp only [Z, Q]
    ring

end AnomalousScaling.FirstOrder
