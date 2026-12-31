module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Second.Step
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.Uniqueness.Variation
import IntermittentField.Inviscid.Uniqueness.Viscous
import IntermittentField.Second.Frac.Energy
import ScalarMultifractal.Dimension.Local.Setting.Objects

/-! # The second moment of the total energy, uniformly in `γ` (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:47-48`, `𝔼 τ(D)² ≤ C₂` with `C₂` depending on `d` and `c_*`. The number
`J` of windows is chosen with `C₂`, before `γ`; so the bound is derived here from the moments of the
error `e(□_0; 0)`, whose constants do not depend on `γ`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- `tr 𝕐_D ≤ d (1 + 2 e(□_0; 0))²`. -/
private theorem trace_energyTensor_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) :
    Matrix.trace (energyTensor M 0 (cube 0 0) ω) ≤ d * (1 + 2 * cubeError M 0 0 0 (1 / 32) ω) ^ 2 := by
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1
  have hs : ∀ᵐ p ∂volume.restrict (cube (0 : Vec d) 0),
      symmPart (coeffField M.nu 0 ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
    FirstOrder.osa_symmPart_coeffField M.nu 0 ω p
  have hε : FirstOrder.foError (1 / 16) (sigmaBar M 0) 0 0 (coeffField M.nu 0 ω) ≤
      cubeError M 0 0 0 (1 / 32) ω :=
    (FirstOrder.foError_le (by norm_num) _ 0 0 _
      (Root.rootCutoffShift_isSkew M.nu 1 0 0 0 ω)).trans
      (homogErrorS_antitone (by norm_num) (by norm_num) 1 0 0 _ _)
  rw [← Dimension.Local.windowEnergyTensor_zero, Dimension.Local.trace_windowEnergyTensor, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ ((1 + 2 * cubeError M 0 0 0 (1 / 32) ω) ^ 2)
    fun a _ ↦ ?_).trans_eq (by simp)
  obtain ⟨F, -, hFg, hF, hbc⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 0).1
    (cube_isDomain 0 0) (coeffField M.nu 0 ω) ha (Pi.single a 1)
  have h₂ := FirstOrder.fo_affine ha M.nu_pos.le hs hσ (s := 1 / 2) (by norm_num) _ F hF hbc
  rw [show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num, extwo_vecNorm_single, mul_one] at h₂
  have hen₀ := FirstOrder.foEnergy_nonneg (sigmaBar M 0) M.nu (cube 0 0) F.grad
  have h := pow_le_pow_left₀ hen₀ (h₂.trans (by linarith only [hε] :
    _ ≤ 1 + 2 * cubeError M 0 0 0 (1 / 32) ω)) 2
  rw [FirstOrder.foEnergy, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le,
    Algsuperdiff.Section4.Support.normalizedL2On, Real.sq_sqrt (Algsuperdiff.Section4.Support.volumeAverage_sq_nonneg _ _)] at h
  simp only [vecNorm_sq_eq_vecNormSq] at h
  refine Eq.trans_le ?_ h
  refine congrArg ((sigmaBar M 0)⁻¹ * ·) ?_
  rw [volumeAverage, volumeAverage, mul_left_comm, ← integral_const_mul M.nu]
  refine congrArg ((volume (cube (0 : Vec d) 0)).toReal⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [hFg] with y hy
  rw [hy]

/-- From the fourth moment of `e` to the second moment of `t ≤ d (1 + 2 e)²`. -/
private theorem lintegral_sq_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e t : Ω → ℝ} (hem : Measurable e) (he : ∀ ω, 0 ≤ e ω)
    (ht : ∀ ω, 0 ≤ t ω) {D K : ℝ} (h : ∀ ω, t ω ≤ D * (1 + 2 * e ω) ^ 2)
    (hK : eLpNorm e (ENNReal.ofReal 4) P ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (t ω) ^ 2 ∂P ≤
      ENNReal.ofReal (8 * D ^ 2) * (1 + 16 * ENNReal.ofReal K ^ (4 : ℝ)) := by
  have h₄ : ∫⁻ ω, ‖e ω‖ₑ ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal K ^ (4 : ℝ) := by
    have h' := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := e) (p := 4) (by norm_num)
      hem.aestronglyMeasurable
    rw [show ((4 : NNReal) : ℝ) = 4 by norm_num] at h'
    rw [← h', show (((4 : NNReal) : ℝ≥0∞)) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.rpow_le_rpow hK (by norm_num)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (8 * D ^ 2) * (1 + 16 * ‖e ω‖ₑ ^ (4 : ℝ)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h4 : e ω ^ (4 : ℝ) = e ω ^ 4 := by exact_mod_cast Real.rpow_natCast (e ω) 4
        rw [← ENNReal.ofReal_pow (ht ω), Real.enorm_of_nonneg (he ω),
          ENNReal.ofReal_rpow_of_nonneg (he ω) (by norm_num), h4,
          show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by have := he ω; positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (ht ω) (h ω) 2).trans ?_)
        have h₅ : (1 + 2 * e ω) ^ 2 ≤ 2 * (1 + 4 * e ω ^ 2) := by
          linarith only [sq_nonneg (1 - 2 * e ω)]
        have h₆ := pow_le_pow_left₀ (sq_nonneg _) h₅ 2
        have h₂ : (1 + 2 * e ω) ^ 4 ≤ 8 * (1 + 16 * e ω ^ 4) := by
          linarith only [h₆, sq_nonneg (1 - 4 * e ω ^ 2)]
        linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)]
    _ = ENNReal.ofReal (8 * D ^ 2) * (1 + 16 * ∫⁻ ω, ‖e ω‖ₑ ^ (4 : ℝ) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ (by norm_num), lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

/-- `𝔼 (tr 𝕐^ν_D)² ≤ C`, for every `ν > 0`, with `C` and the threshold depending on `d`, `c_*`. -/
theorem exists_lintegral_trace_energyTensor_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (C : ℝ≥0∞) (γ₀ : ℝ), C ≠ ∞ ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∫⁻ ω, ENNReal.ofReal (Matrix.trace (energyTensor M 0 (cube 0 0) ω)) ^ 2 ∂M.P.toMeasure ≤ C := by
  obtain ⟨C, c, γ₀, hC, hc, hγ₀, H⟩ := cubeError_moment_le d hd cstar hcstar (3 / 4) (by norm_num)
  refine ⟨ENNReal.ofReal (8 * (d : ℝ) ^ 2) *
      (1 + 16 * ENNReal.ofReal (C * Real.sqrt (4 * 1)) ^ (4 : ℝ)),
    min (min γ₀ (c / 4)) 1, by finiteness,
    lt_min (lt_min hγ₀ (by positivity)) one_pos, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  have h := H γ hγ hle.1.1 M hM hrot 0 0 0 le_rfl 4 (by norm_num)
    ((le_div_iff₀ hγ).2 (by linarith only [hle.1.2]))
  refine lintegral_sq_le_of_le (e := cubeError M 0 0 0 (1 / 32))
    (Root.measurable_rootAdjustedError M.nu_pos (one_mem _) 0 0 0 (by norm_num)
      (Annealed.sigmaBar M 0).2)
    (fun ω ↦ homogErrorS_nonneg (by norm_num) ..)
    (fun ω ↦ Dimension.Local.trace_windowEnergyTensor_nonneg M 0 0 _ ω) (trace_energyTensor_le M)
    (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have := hle.2
  gcongr

private theorem integral_one_vectorMeasure {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (ν : VectorMeasure X F) :
    ∫ᵛ _ : X, (1 : ℝ) ∂•ν = ν Set.univ := by
  have := ivuniq_isFiniteMeasure_variation ν
  have := FiniteDimensional.complete ℝ F
  exact (VectorMeasure.integral_const (1 : ℝ)).trans (one_smul ℝ _)

private theorem ofReal_sq_le_of_le_add {u y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : u ≤ y + s) : ENNReal.ofReal u ^ 2 ≤
      2 * ENNReal.ofReal y ^ 2 + 2 * ENNReal.ofReal s ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hu, ← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_pow hs,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hu h 2).trans
    (by linarith only [sq_nonneg (y - s)]))

/-- **`𝔼 (tr 𝓜(D))² ≤ C₂`** with `C₂` depending on `d` and `c_*` (Step 2a). -/
theorem exists_lintegral_trace_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (C : ℝ≥0∞) (γ₀ : ℝ), C ≠ ∞ ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∫⁻ ω, ENNReal.ofReal |Matrix.trace (μ ω Set.univ)| ^ 2 ∂M.P.toMeasure ≤ C := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exists_lintegral_trace_energyTensor_sq_le d hd cstar hcstar
  refine ⟨2 * C, γ₀, ENNReal.mul_ne_top (by norm_num) hC, hγ₀, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  have h := ivprop_conv M hμ (g := fun _ ↦ 1) continuous_const two_pos
  have hint (ω : ℤ → ShellField d) : ∫ᵛ _ : Vec d, (1 : ℝ) ∂•μ ω = μ ω Set.univ :=
    integral_one_vectorMeasure (μ ω)
  simp only [hint] at h
  have hlim := (ENNReal.Tendsto.const_mul h (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))).const_add (2 * C)
  rw [mul_zero, add_zero] at hlim
  have := ivlim_neBot
  refine ge_of_tendsto' hlim fun ν ↦ ?_
  let M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  have hY (ω : ℤ → ShellField d) : Matrix.trace (ivmeasC_A M ν ω fun _ ↦ 1) =
      Matrix.trace (energyTensor M' 0 (cube 0 0) ω) := by
    refine congrArg Matrix.trace (Matrix.ext fun a b ↦ ?_)
    rw [ivmeasC_A_apply, energyTensor, Matrix.smul_apply, smul_eq_mul]
    simp only [one_mul]
    refine congrArg (ν.1 / sigmaBar M' 0 * ·) ?_
    change _ = (volume (cube (0 : Vec d) 0)).toReal⁻¹ * _
    rw [sofrac_volume_cube, ENNReal.toReal_one, inv_one, one_mul]
  have hYm : Measurable fun ω ↦ Matrix.trace (ivmeasC_A M ν ω fun _ ↦ 1) := by
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    simp only [Matrix.diag, ivmeasC_A_apply]
    exact (ivuniq_measurable_energyIntegral ν.2 0 continuous_const a a).const_mul _
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (H γ hγ hle M' hM hrot) 2) _)
  simp only [← hY]
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left ((hYm.ennreal_ofReal.pow_const 2).const_mul 2)]
  refine lintegral_mono fun ω ↦ ?_
  have h₀ : 0 ≤ Matrix.trace (ivmeasC_A M ν ω fun _ ↦ 1) :=
    hY ω ▸ Dimension.Local.trace_windowEnergyTensor_nonneg M' 0 0 _ ω
  have h₁ := (ivprop_abs_trace_le_S (ivmeasC_A M ν ω (fun _ ↦ 1) - μ ω Set.univ))
  rw [Matrix.trace_sub, abs_sub_comm] at h₁
  have h₂ := (abs_sub_abs_le_abs_sub _ _).trans h₁
  rw [abs_of_nonneg h₀] at h₂
  exact ofReal_sq_le_of_le_add h₀ ((abs_nonneg _).trans h₁) (abs_nonneg _) (by linarith only [h₂])

end ScalarMultifractal.One.Blocks
