module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import Algsuperdiff.Section4.Provider.GoodEvents.InductionState
import Algsuperdiff.Section4.Provider.BoundsEaL.SecondTermSlots
import Algsuperdiff.Section4.Provider.BoundsEaL.SecondTermArithmetic
import Algsuperdiff.Section3.Provider.Tail.TailSqrt
import Algsuperdiff.Section3.Cutoff.Symmetry
import Homogenization.CoarseGraining.OriginCubeOpenBridge

/-! # The response atom at separated scales

Adapted from `AnomalousScaling/Prelim/HomogModel/ResponseTail.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.IndependentSums
open Algsuperdiff.Section3 Cutoff Observable
open Algsuperdiff.Section3.Provider.MultiscaleEstimate
open Algsuperdiff.Section4.Provider.GoodEvents
open Algsuperdiff.Section4.Provider.BoundsEaL
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Pointwise

namespace AZCondensed

private theorem separated_atom_scale {J H ε : ℝ} (hJ : 0 < J)
    (hH : H ≤ J / (2 * Real.log 3)) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {k L : ℤ} (h : (3 : ℝ) ^ (-2 * ((k : ℝ) - L) / J) ≤ ε) :
    (L : ℝ) ≤ k - H * |Real.log ε| := by
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos three_pos _) h
  rw [Real.log_rpow three_pos] at hlog
  have hbound : |Real.log ε| ≤ 2 * Real.log 3 * ((k : ℝ) - L) / J := by
    rw [abs_of_nonpos (Real.log_nonpos hε.le (hε1.trans (by norm_num)))]
    refine (neg_le_neg hlog).trans_eq ?_
    ring
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 ≤ J / (2 * Real.log 3) by positivity)
  have heq : J / (2 * Real.log 3) * (2 * Real.log 3 * ((k : ℝ) - L) / J) =
      (k : ℝ) - L := by field_simp
  rw [heq] at hmul
  have hh := (mul_le_mul_of_nonneg_right hH (abs_nonneg _)).trans hmul
  linarith only [hh]

private theorem separated_atom_moment_majorant {B a ε γ q : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (hγ : 0 < γ) (hq : 2 ≤ q) (hqγ : q ≤ 3 * γ⁻¹) :
    gammaMomentConst 1 * (q / 2) ^ (1 : ℝ)⁻¹ * (ε * B ^ 2 * γ) +
      gammaMomentConst (1 / 4) * (q / 2) ^ ((1 / 4 : ℝ)⁻¹) *
        (ε * Real.exp (-(a * γ⁻¹))) ≤
      (gammaMomentConst 1 * B ^ 2 + gammaMomentConst (1 / 4) * (9720 / a ^ 5)) *
        q * γ * ε := by
  have hq0 : 0 ≤ q := by linarith
  have hx := pow_mul_exp_neg_inv_le_mul 4 ha hγ
    (show 0 ≤ q / 3 by positivity) (show q / 3 ≤ γ⁻¹ by linarith only [hqγ])
  have hra : (q / 2) ^ (4 : ℕ) * Real.exp (-(a * γ⁻¹)) ≤ (9720 / a ^ 5) * γ := by
    calc
      _ ≤ q ^ (4 : ℕ) * Real.exp (-(a * γ⁻¹)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hq0]) _)
          (Real.exp_pos _).le
      _ = 81 * ((q / 3) ^ (4 : ℕ) * Real.exp (-(a * γ⁻¹))) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hx (by norm_num)).trans_eq ?_
        norm_num [Nat.factorial]
        ring
  have h1 := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1)).le
  have h4 := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 4)).le
  rw [inv_one, Real.rpow_one, show (1 / 4 : ℝ)⁻¹ = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hq1 : 1 ≤ q := by linarith only [hq]
  calc
    _ ≤ gammaMomentConst 1 * q * (ε * B ^ 2 * γ) +
        gammaMomentConst (1 / 4) * (ε * ((9720 / a ^ 5) * γ)) := by
      refine add_le_add (by gcongr; linarith only [hq0]) ?_
      calc
        _ = gammaMomentConst (1 / 4) * (ε * ((q / 2) ^ (4 : ℕ) *
              Real.exp (-(a * γ⁻¹)))) := by ring
        _ ≤ _ := by gcongr
    _ ≤ gammaMomentConst 1 * q * (ε * B ^ 2 * γ) +
        gammaMomentConst (1 / 4) * (ε * (((9720 / a ^ 5) * γ) * q)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hq1) hε.le) h4)
    _ = _ := by ring

/-- Equation (3.20) (small epsilon). The separated-scale atom moment in the regime where the
separation parameter is at most one half. The constant multiplying `γ` in that parameter is fixed
before the model and the scales. -/
theorem separated_cutoff_atom_moment (d : ℕ) (hd : 2 ≤ d) (J : ℕ)
    (hJ : 64 ≤ J) (hsep : homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ B C γ₀ : ℝ, 0 < B ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (k L : ℤ) (q : ℝ), 32 * d ≤ q → q ≤ 3 * γ⁻¹ →
      let ε := (3 : ℝ) ^ (-2 * ((k : ℝ) - L) / (J : ℝ)) + B * γ
      ε ≤ 1 / 2 →
      (∫⁻ ω, (ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coeffField M.nu L ω) (sigmaBar M L))) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
        ENNReal.ofReal (C * q * γ * ε) := by
  obtain ⟨K, hK6, hK15, hstate⟩ := exists_allScalesInductionState_ge d 15
  have hK : 0 < K := by linarith only [hK6]
  let : NeZero d := ⟨by omega⟩
  let E₀ := K * cstar⁻¹
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  let a := 2 * E₀⁻¹ ^ 3
  have ha : 0 < a := by dsimp [a]; positivity
  let B := homogenizationStepConst d * E₀ ^ 2
  have hB : 0 < B := mul_pos (homogenizationStepConst_pos d) (sq_pos_of_pos hE₀)
  let D := gammaMomentConst 1 * E₀ ^ 2 + gammaMomentConst (1 / 4) * (9720 / a ^ 5)
  have hD : 0 < D := add_pos
    (mul_pos (gammaMomentConst_pos (by norm_num)) (sq_pos_of_pos hE₀))
    (mul_pos (gammaMomentConst_pos (by norm_num)) (by positivity))
  let gate := K⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp [gate]; positivity
  refine ⟨B, 2 * D, min (1 / 4) gate, hB, by positivity, lt_min (by norm_num) hgate,
    min_le_left _ _, ?_⟩
  intro γ hγ hg M hM k L q hq hqγ ε hε
  obtain ⟨hγM, hcM, _⟩ := hM
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hεB : B * γ ≤ ε :=
    le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
  have hsep' : (L : ℝ) ≤ k - homogenizationStepConst d * |Real.log ε| :=
    separated_atom_scale hJ0 hsep hε0 hε
      (le_add_of_nonneg_right (mul_nonneg hB.le hγ.le))
  have hg' : M.gamma ≤ K⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγM, hcM]
    exact hg.trans (min_le_right _ _)
  obtain ⟨E, hEval, hEγ, hall⟩ := hstate M hg'
  have hEeq : (E : ℝ) = E₀ := by rw [hEval, hcM]
  have hE := mul_cstarInv_le_of_budget M hEval hK15
  have hgateε : M.gamma ≤ (homogenizationStepConst d)⁻¹ * (E : ℝ)⁻¹ ^ 2 * ε := by
    rw [hγM, hEeq]
    calc
      γ ≤ ε / B := (le_div_iff₀ hB).2 (by simpa only [mul_comm] using hεB)
      _ = _ := by rw [div_eq_mul_inv, show B = homogenizationStepConst d * E₀ ^ 2 from rfl,
        mul_inv, inv_pow, mul_comm ε]
  obtain ⟨U, V, hψ₁, hψ₂, hA₁, hA₂, _, hUm, hVm, hdom, hU, hV⟩ :=
    homogenizationStep_spec d M k E hE hEγ (hall (k - 1)).2 ε ⟨hε0, hε⟩ hgateε
  let N := negateCutoffSample (d := d)
  have hN : MeasurePreserving N (cutoffSampleLaw M).toMeasure (cutoffSampleLaw M).toMeasure :=
    ⟨measurable_negateCutoffSample, map_negateCutoffSample_cutoffSampleLaw M⟩
  let X := fun ω : CutoffSample d ↦ max 0 (U ω) + max 0 (V ω)
  have hX0 (ω) : 0 ≤ X ω := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hXm : Measurable X := (measurable_const.max hUm).add (measurable_const.max hVm)
  have hXtail : Probability.IsTwoTermBigOWith (cutoffSampleLaw M).toMeasure
      (gammaSigma 1) (gammaSigma (1 / 4)) X
      (ε * (E : ℝ) ^ 2 * M.gamma) (ε * Real.exp (-(2 * (E : ℝ)⁻¹ ^ 3 * M.gamma⁻¹))) :=
    ⟨_, _, hψ₁, hψ₂, hA₁, hA₂, hXm, measurable_const.max hUm, measurable_const.max hVm,
      fun _ ↦ le_rfl, Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hA₁ hU,
      Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hA₂ hV⟩
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq2 : 2 ≤ q := by linarith only [hq, hd0]
  have hp : 1 ≤ q / 2 := by linarith only [hq2]
  let R := D * q * γ * ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hmajor := separated_atom_moment_majorant (B := E₀) ha hε0 hγ hq2 hqγ
  have hm := lintegral_rpow_le_of_twoTerm_of_ae_le (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) hp hX0 hXtail
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) (show _ ≤ R by
      rw [hEeq, hγM]
      exact hmajor)
  have hNm : (∫⁻ ω, ENNReal.ofReal (X (N ω)) ^ (q / 2) ∂(cutoffSampleLaw M).toMeasure) ≤
      ENNReal.ofReal R ^ (q / 2) := by
    exact (hN.lintegral_comp
      (f := fun ω ↦ ENNReal.ofReal (X ω) ^ (q / 2))
      ((ENNReal.measurable_ofReal.comp hXm).pow_const _)).trans_le hm
  have hsum := lintegral_rpow_real_add_le_of_moments hp hXm.aemeasurable
    (hXm.comp hN.measurable).aemeasurable hR hR hm hNm
  have hpoint : ∀ᵐ ω ∂(cutoffSampleLaw M).toMeasure,
      homogenizationAtom (cube 0 k) (coefficientCutoff M.nu L ω) (sigmaBar M L) ≤
        X ω + X (N ω) := by
    filter_upwards [hdom, hN.quasiMeasurePreserving.ae hdom,
      ae_forall_cutoffResponseJ_eq_literal M k L,
      hN.quasiMeasurePreserving.ae (ae_forall_cutoffResponseJ_eq_literal M k L)]
      with ω hpr hadj hprEq hadjEq
    unfold homogenizationAtom
    refine Real.sSup_le ?_ (add_nonneg (hX0 _) (hX0 _))
    rintro r ⟨b, hb | hb, e, he, rfl⟩
    all_goals
      have he' : vecNorm e = 1 := by
        rw [← vecNorm_sq_eq_vecNormSq] at he
        exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 he
      let i : {p : ℤ × {e : Vec d // vecNorm e = 1} //
          (p.1 : ℝ) ≤ (k : ℝ) - homogenizationStepConst d * |Real.log ε|} :=
        ⟨(L, ⟨e, he'⟩), hsep'⟩
      subst b
      rw [cube, zero_vadd]
    · have h := hpr i
      change cutoffResponseJ M k L e ω ≤ U ω + V ω at h
      rw [hprEq e, ResponseJ_cubeSet_originCube_eq_openCubeSet] at h
      have hx : U ω + V ω ≤ X ω := add_le_add (le_max_right _ _) (le_max_right _ _)
      exact h.trans (hx.trans (le_add_of_nonneg_right (hX0 _)))
    · have h := hadj i
      change cutoffResponseJ M k L e (N ω) ≤ U (N ω) + V (N ω) at h
      rw [hadjEq e, ResponseJ_cubeSet_originCube_eq_openCubeSet,
        show N ω = negateCutoffSample ω from rfl, coefficientCutoff_negateCutoffSample_eq_adjoint] at h
      have hx : U (N ω) + V (N ω) ≤ X (N ω) :=
        add_le_add (le_max_right _ _) (le_max_right _ _)
      exact h.trans (hx.trans (le_add_of_nonneg_left (hX0 _)))
  have hbdd := (lintegral_mono_ae (hpoint.mono fun ω h ↦
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity : 0 ≤ q / 2))).trans hsum
  have he : MeasurableEmbedding (Subtype.val : CutoffSample d → ℤ → ShellField d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  rw [← map_cutoffSampleLaw_val M, he.lintegral_map]
  have hi : (∫⁻ ω : CutoffSample d, ENNReal.ofReal (homogenizationAtom (cube 0 k)
      (coeffField M.nu L ω.1) (sigmaBar M L)) ^ (q / 2) ∂(cutoffSampleLaw M).toMeasure) =
      ∫⁻ ω : CutoffSample d, ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coefficientCutoff M.nu L ω) (sigmaBar M L)) ^ (q / 2) ∂(cutoffSampleLaw M).toMeasure := by
    exact lintegral_congr fun ω ↦ by rw [coeffField, dite_eq_left ω.2]
  rw [hi]
  rw [show 2 / q = (q / 2)⁻¹ by ring]
  refine (ENNReal.rpow_le_rpow hbdd (by positivity)).trans_eq ?_
  rw [ENNReal.rpow_rpow_inv (zero_lt_one.trans_le hp).ne']
  congr 1
  dsimp [R]
  ring

end AZCondensed
