module

public import AZCondensed.Maximal.FunctionB.AffineMeasurable
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Maximal.FunctionB.ForcedMoments
import AZCondensed.Maximal.FunctionB.ForcedEnergy
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

import AZCondensed.Maximal.FunctionB.ForcedMomentAssembly

/-! # The harmonic residual moment on the local cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

/-- Equation (7.4). The gradient and the normalized harmonic residual are controlled by the higher
gradient moment, which is bounded by the affine slope moment. -/
theorem affine_cube_energy_residual_le_of_inputs
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (s_local_affine_energy :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A : ℝ, 1 ≤ A →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
      ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
      ∀ (η : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → Vec d),
      AEMeasurable η M.P.toMeasure.completion →
      ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      lintegralRootMoment M.P.toMeasure.completion (4 * q / 3) (fun ω ↦ ENNReal.ofReal
        (Real.sqrt (M.nu / sigmaBar M j) *
          vectorNormalizedL2On (cube x j) (harmonicCubeGrad M z₀ m₀ ω (η ω)))) ≤
        ENNReal.ofReal C * lintegralRootMoment M.P.toMeasure.completion (2 * q)
          (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))))
    (e_app_harmonic_comparison :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u v : H1Function (cube y n)),
        IsDivFormWeakSolutionOn a (cube y n) u 0 →
        IsWeaklyHarmonicOn (cube y n) v →
        HasZeroTraceDifferenceOn (cube y n) u v →
        (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
          C * homogenizationError y n (1 / 16) a σ *
            Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad)
    (e_errors_normalized :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ K C γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ hx : x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀,
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    ∀ (η : Ω → Vec d), AEMeasurable η μ →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let u := fun ω ↦ harmonicCubeSobolev M z₀ m₀ ω (η ω)
    let v := fun ω ↦ (u ω).restrict (Model.cube_isDomain x j).1 (local_cube_subset_of_centre hx)
    let G := fun ω ↦ ENNReal.ofReal
      (Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) (u ω).grad)
    let R := fun ω ↦ ENNReal.ofReal (localHarmonicResidual x j (v ω))
    lintegralRootMoment μ q G + lintegralRootMoment μ q R / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
      ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ∧
    ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ≤
      ENNReal.ofReal C * lintegralRootMoment μ (2 * q) (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) := by
  obtain ⟨C₀, hC₀, HG⟩ := s_local_affine_energy
  obtain ⟨L, hL, Hcomp⟩ := e_app_harmonic_comparison
  obtain ⟨_, _, Herr⟩ := e_errors_normalized hd
  obtain ⟨B, δ, hB, hδ, hδ₄, Herr⟩ := Herr cstar hcstar.1 hcstar.2
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨K₀, δ₀, hK₀, hδ₀, hδC₀, HG⟩ := HG A hA
  let K := 1 + L * (4 * B)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hδA : 0 < ((4 * A)⁻¹) ^ 2 := by positivity
  refine ⟨K, K * K₀, min δ₀ (min δ ((4 * A)⁻¹ ^ 2)), hK,
    one_le_mul_of_one_le_of_one_le hK hK₀, by positivity, (min_le_left _ _).trans hδC₀, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z₀ x m₀ j hj hgap hx Ω μ η hη q hq hqA u v G R
  let : IsProbabilityMeasure μ := ⟨(Measure.completion_apply M.P.toMeasure _).trans measure_univ⟩
  have hr₀ : 0 < q := by linarith
  have hσ : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hδγ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₄ := hδγ.trans hδ₄
  have hsub := local_cube_subset_of_centre hx
  have hG := ((affine_cube_quantities_aemeasurable M z₀ m₀ (cube x j) (Model.cube_isDomain x j).1 hsub j η hη).2.1.const_mul
    (Real.sqrt (M.nu / sigmaBar M j))).ennreal_ofReal
  let E := fun ω : ℤ → ShellField d ↦ homogenizationError x j (1 / 16)
    (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x j m₀ ω) (sigmaBar M j)
  let e : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (E ω)
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal L * (e ω * G ω)
  have hept : R ≤ᵐ[μ] F := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsol := harmonicCubeSobolev_isDivFormWeakSolutionOn M z₀ m₀ ω (η ω)
    let a : CoeffField d := fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x j m₀ ω
    have hu : IsDivFormWeakSolutionOn a (cube x j) (v ω) 0 :=
      isDivFormWeakSolutionOn_sub_const_of_skew (local_coarseShellAverage_skew x j m₀ ω)
        (isDivFormWeakSolutionOn_restrict (Model.cube_isDomain x j).1 hsub hsol)
    have ha := coeffField_isUniformlyElliptic M.nu_pos m₀ ω (Model.cube_isDomain x j).2.1
    have hs : ∀ᵐ y ∂volume.restrict (cube x j), a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) :=
      ae_of_all _ (local_shifted_coeff_add_transpose M x j m₀ ω)
    obtain ⟨w, hw, htrace, hrep⟩ := localHarmonicReplacement_spec x j (v ω)
    have H := Hcomp x j M.nu (sigmaBar M j) M.nu_pos hσ a (fun i k ↦
      (ha.1 i k).sub (memLp_top_const _)) hs (v ω) w hu hw htrace
    have heq : normalizedL2On (cube x j) (fun y ↦ v ω y - w y) =
        normalizedL2On (cube x j) (fun y ↦ v ω y - localHarmonicReplacement x j (v ω) y) := by
      apply Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    rw [heq] at H
    change ENNReal.ofReal (localHarmonicResidual x j (v ω)) ≤
      ENNReal.ofReal L * (ENNReal.ofReal (E ω) * G ω)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by
      have : 0 ≤ E ω := Real.sqrt_nonneg _
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact H.trans_eq (by dsimp only [E, G, v]; rw [mul_assoc]; rfl)
  have hC1 : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hγA := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have horder := local_four_mul_order_le hγ hγ₄ hC1 hA hp hq hqA hpr hγA
  have hjm : j ≤ m₀ := by omega
  obtain ⟨hem, hE⟩ := Herr γ hγ hδγ M hM hR x j m₀ (4 * q) (by linarith) horder
  rw [min_eq_left hjm] at hem
  rw [min_eq_left hjm, max_eq_right (sub_nonpos.mpr hjm), Int.cast_zero, neg_zero,
    zero_div, Real.rpow_zero] at hE
  obtain ⟨he, heq⟩ := lintegralRootMoment_completion M.P.toMeasure hem.ennreal_ofReal (4 * q)
  let S := ENNReal.ofReal (Real.sqrt (q * γ))
  have hS : S ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have heM : lintegralRootMoment μ (4 * q) e ≤ ENNReal.ofReal (4 * B) * S := by
    rw [heq, ← ENNReal.ofReal_mul (by positivity)]
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    rw [show 4 * q * γ = 4 * (q * γ) by ring, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (show 1 + Real.sqrt γ ≤ 2 by linarith)
      (by positivity : 0 ≤ B * (2 * Real.sqrt (q * γ)))).trans_eq (by ring)
  have hmul := lintegralRootMoment_mul_le he hG (r := q) (s := 4 * q) (t := 4 * q / 3)
    hr₀ (by positivity) (by positivity) (by field_simp; norm_num)
  have hRm : lintegralRootMoment μ q R ≤
      ENNReal.ofReal (L * (4 * B)) * lintegralRootMoment μ (4 * q / 3) G * S := by
    refine (lintegralRootMoment_mono hr₀.le hept).trans ?_
    change lintegralRootMoment μ q (fun ω ↦ ENNReal.ofReal L * (e ω * G ω)) ≤ _
    rw [lintegralRootMoment_scale (f := fun ω ↦ e ω * G ω) (by exact he.mul hG) _ hr₀]
    refine (mul_le_mul' le_rfl (hmul.trans (mul_le_mul' heM le_rfl))).trans_eq ?_
    rw [ENNReal.ofReal_mul hL.le]
    ring
  have hRq : lintegralRootMoment μ q R / S ≤
      ENNReal.ofReal (L * (4 * B)) * lintegralRootMoment μ (4 * q / 3) G := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul' hRm le_rfl).trans_eq ?_
    rw [mul_assoc, ENNReal.mul_inv_cancel hS ENNReal.ofReal_ne_top, mul_one]
  constructor
  · have hGq := lintegralRootMoment_exponent_le hG hr₀ (show q ≤ 4 * q / 3 by linarith)
    refine (add_le_add hGq hRq).trans_eq ?_
    dsimp only [K]
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  · have H := HG γ hγ (hsmall.trans (min_le_left _ _)) p hp hpr M hM hR z₀ x m₀ j hj hgap
      hx η hη q hq hqA
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul' le_rfl H).trans_eq (mul_assoc _ _ _).symm

end AZCondensed.Maximal
