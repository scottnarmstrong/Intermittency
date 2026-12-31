module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Equipartition.Comparison
import IntermittentField.Ext.Energy.Trace
import IntermittentField.Frozen.cubeError_moment_le
import ScalarMultifractal.Pressure.Energy.Moment
import ScalarMultifractal.WeightedRecursion.Main

/-! # The mean energy of a cube of `D`, uniformly in the viscosity and in `γ`

Source: `sections/05-dimension.tex:282`, with (11.23) of *The intermittent field*:
`𝔼 tr 𝕐_{I₀} ≤ |I₀|⁻¹ sup_ν 𝔼 tr 𝕐_D ≤ C/|I₀|`, where `C` depends only on `d`, `c⋆` and `κ`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

/-- **(11.23) of *The intermittent field* on a cube of `D`**: `𝔼 tr 𝕐^{(0,ν)}_Q ≤ C/|Q|` for all `Q ⊆ D`, `ν > 0` and
small `γ`, with `C` independent of `γ`. -/
theorem exists_lintegral_trace_energyTensor_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (x : Vec d) (l : ℤ), cube x l ⊆ cube 0 0 →
        ∫⁻ ω, ENNReal.ofReal (Matrix.trace (energyTensor M 0 (cube x l) ω)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C / (volume (cube x l)).toReal) := by
  obtain ⟨C, c, γ0, hC, hc, hγ0, H⟩ := cubeError_moment_le d hd cstar hcstar κ hκ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨d * (2 + 8 * (2 * C ^ 2)), by positivity, min γ0 (min 1 (c / 2)), by positivity,
    fun γ hγ hle M hM hrot x l hQ ↦ ?_⟩
  have := neZero_of_model M
  obtain ⟨hle₁, hle₂, hle₃⟩ : γ ≤ γ0 ∧ γ ≤ 1 ∧ γ ≤ c / 2 := by simpa only [le_min_iff] using hle
  let E (ω : ℤ → ShellField d) : ℝ := cubeError M 0 0 0 (1 / 32) ω
  have hEm : Measurable E := Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) 0 0 0 (by norm_num)
    (Annealed.sigmaBar M 0).2
  -- the second moment of the error on `D`
  have hE : ∫⁻ ω, ENNReal.ofReal (E ω ^ 2) ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C ^ 2) := by
    have h := H γ hγ hle₁ M hM hrot 0 0 0 le_rfl 2 one_le_two (by rw [le_div_iff₀ hγ]; linarith)
    rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hEm.aestronglyMeasurable] at h
    have h2 := ENNReal.rpow_le_rpow h zero_le_two
    rw [← ENNReal.rpow_mul, ENNReal.toReal_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two] at h2
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    · rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg C]
  have hvD : (volume (cube (0 : Vec d) 0)).toReal = 1 := by simp [TwoLevel.chain_volume_cube]
  have hv : 0 < (volume (cube x l)).toReal := ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  have hpt (ω : ℤ → ShellField d) : Matrix.trace (energyTensor M 0 (cube x l) ω) ≤
      (volume (cube x l)).toReal⁻¹ * (d * (2 + 8 * E ω ^ 2)) := by
    obtain ⟨f, hf, hint, hY⟩ := WeightedRecursion.exists_energyDensity M ω
    have h1 : Matrix.trace (energyTensor M 0 (cube 0 0) ω) ≤ d * (2 + 8 * E ω ^ 2) := by
      rw [exenergy_trace_eq]
      refine (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ (equi_energyTensor_top_le hd M 0 ω _
        (bkrem_vecNorm_single a)).trans (?_ : _ ≤ 2 + 8 * E ω ^ 2)).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin])
      nlinarith [sq_nonneg (1 - 2 * E ω)]
    rw [hY _ le_rfl, volumeAverage, hvD, inv_one, one_mul] at h1
    rw [hY _ hQ, volumeAverage]
    gcongr
    exact (setIntegral_mono_set hint (ae_of_all _ hf) hQ.eventuallyLE).trans h1
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((volume (cube x l)).toReal⁻¹ * d) *
        (ENNReal.ofReal 2 + ENNReal.ofReal 8 * ENNReal.ofReal (E ω ^ 2)) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hpt ω)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ = ENNReal.ofReal ((volume (cube x l)).toReal⁻¹ * d) *
        (ENNReal.ofReal 2 + ENNReal.ofReal 8 * ∫⁻ ω, ENNReal.ofReal (E ω ^ 2) ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((volume (cube x l)).toReal⁻¹ * d) *
        (ENNReal.ofReal 2 + ENNReal.ofReal 8 * ENNReal.ofReal (2 * C ^ 2)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_inv_mul]
        ring

end ScalarMultifractal.Dimension.Upper
