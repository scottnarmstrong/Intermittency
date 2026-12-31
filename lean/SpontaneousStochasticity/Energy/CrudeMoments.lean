module

public import SpontaneousStochasticity.Composite.BlockEllipticity
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Blocks.CenterTails
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Tiling.Transpose
import SpontaneousStochasticity.Blocks.MomentTools
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The amplitude and ellipticity factors in the crude estimate -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open Homogenization.IndependentSums Algsuperdiff.Frozen.Assumptions
open Interfaces.Energy Interfaces.Compare
open scoped ENNReal Matrix.Norms.Frobenius

/-- The order-256 norms of the upper-block Frobenius amplitude and the
square root of the relative ellipticity are bounded uniformly in the block. -/
theorem block_crude_amplitude_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
      let h := Blocks.blockWidth c1 γ
      let S := effectiveDiffusivity P hP m ν
      ∀ adjoint : Bool,
      let a := fun ω => if adjoint then
        Tiling.tilingTransposeFamily (Composite.composite_neutralBlockFamily ν m h h0 ω)
        else Composite.composite_neutralBlockFamily ν m h h0 ω
      let X := fun ω => 1 + matrixFrobeniusNorm
        (comparisonOrient adjoint (Blocks.normalizedUpperBlock P hP ν m h h0 ω 0))
      let Y := fun ω => Real.sqrt (relativeCoarseEllipticity (originCube d (m + h)) (a ω) (1 / 32) S)
      MemLp X 256 P.toMeasure ∧ eLpNorm X 256 P.toMeasure ≤ ENNReal.ofReal K ∧
      MemLp Y 256 P.toMeasure ∧ eLpNorm Y 256 P.toMeasure ≤ ENNReal.ofReal K := by
  obtain ⟨gB, CB, hgB, hgB32, hCB, HB⟩ := Blocks.upperBlock_origin_tail_and_moment d cstar hcstar
  obtain ⟨gZ, CZ, hgZ, _, hCZ, HZ⟩ := Composite.composite_block_ellipticity_moments hd cstar hcstar
  let KB := gammaMomentConst 2 * Real.sqrt 256 * CB
  let KZ := Real.sqrt (CZ * (128 : ℝ) ^ 4)
  let K := max (1 + KB) KZ
  have hKB : 0 < KB := mul_pos
    (mul_pos (gammaMomentConst_pos (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))) hCB
  refine ⟨min gB gZ, K, lt_min hgB hgZ, (min_le_left _ _).trans hgB32,
    (add_pos_of_pos_of_nonneg zero_lt_one hKB.le).trans_le (le_max_left _ _), ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h S adjoint a X Y
  obtain ⟨_, hc1, hc1₁, hh, hh₀, hh₀₄⟩ := hact
  have hquarter : (h0 : ℝ) ≤ (h : ℝ) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast (show h0 * 4 ≤ h by omega)
  let B := Blocks.normalizedUpperBlock P hP ν m h h0
  let U := fun ω => matrixFrobeniusNorm (B ω 0)
  have hnorm (M : Mat d) : matrixFrobeniusNorm M = ‖M‖ := by
    rw [matrixFrobeniusNorm_eq_matNorm]
    exact matNorm_eq_norm M
  have heX : X = fun ω => 1 + U ω := by
    funext ω
    have hhB : (B ω 0).transpose = -B ω 0 := by
      change ((S : ℝ)⁻¹ • finiteShellIncrement ω (m + h0) (m + h) 0).transpose = _
      rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]
      rfl
    cases adjoint
    · rfl
    · change 1 + matrixFrobeniusNorm (B ω 0).transpose = 1 + U ω
      rw [hhB, hnorm, norm_neg, ← hnorm]
  have hU : Measurable U := by
    simp only [U, hnorm]
    exact ((Blocks.measurable_finite_increment_eval (m + h0) (m + h) (0 : Vec d)).const_smul (S : ℝ)⁻¹).norm
  have htail := (HB γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m c1 hc1 hc1₁ h0 hh₀ hh hquarter).1
  have hsqrt : Real.sqrt (c1 * Real.sqrt γ) ≤ 1 := by
    have hγ₁ : γ ≤ 1 := hsmall.trans ((min_le_left _ _).trans (hgB32.trans (by norm_num)))
    have hh' : Real.sqrt γ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hγ₁
    have he := mul_le_mul hc1₁ hh' (Real.sqrt_nonneg γ) (by norm_num : (0 : ℝ) ≤ 1)
    exact (Real.sqrt_le_sqrt (by simpa only [one_mul] using he)).trans_eq Real.sqrt_one
  have hb := Blocks.eLpNorm_le_of_gammaTwo hU (fun _ => matrixFrobeniusNorm_nonneg _) hCB
    (by norm_num : (1 : ℝ) ≤ 256)
    (htail.mono_scale (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt hCB.le))
  rw [show ENNReal.ofReal (256 : ℝ) = 256 by norm_num] at hb
  have hX : eLpNorm X 256 P.toMeasure ≤ ENNReal.ofReal K := by
    rw [heX]
    change eLpNorm ((fun _ : ShellSequence d => (1 : ℝ)) + U) 256 P.toMeasure ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    have hp : P.toMeasure ≠ 0 := IsProbabilityMeasure.ne_zero _
    rw [eLpNorm_const _ (by norm_num) hp]
    simp only [enorm_one, measure_univ, ENNReal.one_rpow, mul_one]
    have hn : ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal KB = ENNReal.ofReal (1 + KB) :=
      (ENNReal.ofReal_add zero_le_one hKB.le).symm
    rw [ENNReal.ofReal_one] at hn
    exact (add_le_add_right hb 1).trans (hn.le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  let Q := originCube d (m + h)
  let Z := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 32) S
  let Z' := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 64) S
  have hbZ :
      eLpNorm Z' 128 P.toMeasure ≤ ENNReal.ofReal (CZ * (128 : ℝ) ^ 4) := by
    have hZ := (HZ γ hγ (hsmall.trans (min_le_right _ _)) P hP ν m c1 hc1 hc1₁ hh h0 hh₀ hh₀₄
      0 adjoint 128 (by norm_num)).1
    rw [show ENNReal.ofReal (128 : ℝ) = 128 by norm_num] at hZ
    have hz (ω : ShellSequence d) : ShellField.translateSequence 0 ω = ω := by
      funext n
      apply ShellField.ext
      intro x
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]
    simpa only [Z', Q, a, S, hz] using hZ
  have hZm : Measurable Z := by
    have he : Z = fun ω => relativeCoarseEllipticity Q
        (Composite.composite_neutralBlockFamily ν m h h0 ω) (1 / 32) S := by
      funext ω
      cases adjoint
      · rfl
      · exact Tiling.tiling_Z_transpose Q _ _ S
    rw [he]
    exact Composite.composite_neutralBlock_ellipticity_measurable ν m h h0 Q S (by norm_num)
  have hZ0 (ω : ShellSequence d) : 0 ≤ Z ω :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr S.2.le) (LambdaSq_nonneg _ _ (by norm_num) (by norm_num)))
      (mul_nonneg S.2.le (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num) (by norm_num))))
  have hZZ' (ω : ShellSequence d) : Z ω ≤ Z' ω := by
    unfold Z Z' relativeCoarseEllipticity
    exact add_le_add
      (mul_le_mul_of_nonneg_left (LambdaSq_antitone Q (a ω) (by norm_num) (by norm_num) (by norm_num))
        (inv_nonneg.mpr S.2.le))
      (mul_le_mul_of_nonneg_left
        (inv_anti₀ (lambdaSq_pos Q (a ω) (by norm_num) (by norm_num))
          (lambdaSq_mono Q (a ω) (by norm_num) (by norm_num) (by norm_num))) S.2.le)
  have hZn := (eLpNorm_mono_ae_real (p := 128) hZm.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hZ0 ω)).trans_le (hZZ' ω))).trans hbZ
  have hY : eLpNorm Y 256 P.toMeasure ≤ ENNReal.ofReal K := by
    have hYeq : Y = fun ω => ‖Z ω‖ ^ (1 / 2 : ℝ) := by
      funext ω
      change Real.sqrt (Z ω) = _
      rw [Real.sqrt_eq_rpow, Real.norm_of_nonneg (hZ0 ω)]
    rw [hYeq, eLpNorm_norm_rpow Z hZm.aestronglyMeasurable (by norm_num : (0 : ℝ) < 1 / 2),
      show (256 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 128 by
        rw [← ENNReal.ofReal_ofNat (n := 256), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256)]
        norm_num]
    refine (ENNReal.rpow_le_rpow hZn (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ CZ * (128 : ℝ) ^ 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ⟨memLp_iff.mpr (hX.trans_lt ENNReal.ofReal_lt_top), hX,
    memLp_iff.mpr (hY.trans_lt ENNReal.ofReal_lt_top), hY⟩

end SpontaneousStochasticity.Energy
