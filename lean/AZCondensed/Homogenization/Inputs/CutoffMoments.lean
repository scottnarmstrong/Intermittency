module

public import AZCondensed.Homogenization.Inputs.CutoffObservables
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Prelim.LocalCube.Parameters
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentSplitter
import Algsuperdiff.Section4.Provider.BoundsEaL.SecondTermArithmetic

/-! # Cutoff-scale homogenization moments

Adapted from `AnomalousScaling/Prelim/HomogModel/ErrorBounds.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.IndependentSums
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Provider.BoundsEaL
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Pointwise

namespace AZCondensed

private theorem cutoff_moment_majorant {A a γ q : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 1 ≤ q) (hqγ : q ≤ 9 * γ⁻¹) :
    gammaTwoHalfMomentBound q (A * Real.sqrt γ) (Real.exp (-(a * γ⁻¹))) ≤
      (gammaMomentConst 2 * A + gammaMomentConst (1 / 2) * (486 / a ^ 3)) *
        Real.sqrt (q * γ) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hx := pow_mul_exp_neg_inv_le_mul 2 ha hγ
    (show 0 ≤ q / 9 by positivity) (show q / 9 ≤ γ⁻¹ by linarith only [hqγ])
  have hra : q ^ 2 * Real.exp (-(a * γ⁻¹)) ≤ (486 / a ^ 3) * γ := by
    calc
      _ = 81 * ((q / 9) ^ (2 : ℕ) * Real.exp (-(a * γ⁻¹))) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hx (by norm_num)).trans_eq ?_
        norm_num [Nat.factorial]
        ring
  have hs : γ ≤ Real.sqrt (q * γ) := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hγ1.trans hq) hγ.le
  have hmajor := hra.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 486 / a ^ 3))
  have hhalf := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
  unfold gammaTwoHalfMomentBound
  rw [add_mul, mul_assoc (gammaMomentConst (1 / 2)), mul_assoc (gammaMomentConst (1 / 2))]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hmajor hhalf)
  rw [Real.sqrt_mul hq0]
  ring_nf
  exact le_rfl

/-- The matching-cutoff moment estimate at a prescribed dimensional index. -/
theorem matching_cutoff_error_moment (d : ℕ) (J : ℕ) (hJ : 64 ≤ J)
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (z : Vec d) (m : ℤ) (q : ℝ), 1 ≤ q → q ≤ 9 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  obtain ⟨K, hK, hABK⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let B := 8 * (J : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBγ {γ : ℝ} (hγ : γ ≤ B⁻¹) : 8 * γ ≤ (J : ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hγ (by norm_num)).trans_eq ?_
    dsimp [B]
    rw [mul_inv]
    ring
  let A := K * cstar⁻¹ * (J : ℝ)
  let a := K⁻¹ * cstar ^ 3
  have ha : 0 < a := by dsimp [a]; positivity
  let C := max 1 (gammaMomentConst 2 * A + gammaMomentConst (1 / 2) * (486 / a ^ 3))
  let gate := K⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp [gate]; positivity
  refine ⟨C, min (1 / 4) (min gate B⁻¹), le_max_left _ _,
    lt_min (by norm_num) (lt_min hgate (inv_pos.mpr hB)), min_le_left _ _, ?_⟩
  intro γ hγ hg M hM z m q hq hqγ
  obtain ⟨hγM, hcM, _⟩ := hM
  have hg' : M.gamma ≤ K⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγM, hcM]
    exact hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ1 : γ ≤ 1 := hg.trans ((min_le_left _ _).trans (by norm_num))
  let s := (1 : ℝ) / J
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs : s ∈ Set.Icc (8 * M.gamma) 1 := by
    rw [hγM]
    have hγ8 := hBγ (hg.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by simpa only [s, one_div] using hγ8,
      (div_le_iff₀ hJ0).2 (by simpa only [one_mul] using hJ1)⟩
  have htail : Probability.IsTwoTermBigOWith (cutoffSampleLaw M).toMeasure
      (gammaSigma 2) (gammaSigma (1 / 2)) (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩)
      (A * Real.sqrt γ) (Real.exp (-(a * γ⁻¹))) := by
    simpa only [hγM, hcM, A, a, s, one_div, inv_inv] using (hABK M hg').1 m s hs
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  obtain ⟨T, hT, hcut⟩ := exists_cutoff_sample_translate M z
  have heq : ∀ᵐ ω ∂M.P.toMeasure,
      homogenizationError z m s (coeffField M.nu m ω) (sigmaBar M m) =
        Observable.cutoffHomogenizationError M m ⟨s, hs0⟩ (T ω) := by
    filter_upwards [hcut, hT.quasiMeasurePreserving.ae
      (Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M m ⟨s, hs0⟩)]
      with ω hω hobs
    rw [error_translate, hω m]
    exact (centered_cutoff_error M m m (T ω) hs0 (Annealed.sigmaBar M m)).trans hobs.symm
  have hX := Observable.measurable_cutoffHomogenizationError M m ⟨s, hs0⟩
  have heq' : (fun ω ↦ homogenizationError z m (1 / (J : ℝ))
      (coeffField M.nu m ω) (sigmaBar M m)) =ᵐ[M.P.toMeasure]
      (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩ ∘ T) := heq
  refine ⟨(hX.comp hT.measurable).aemeasurable.congr heq'.symm, ?_⟩
  have hmajor := (cutoff_moment_majorant (A := A) ha hγ hγ1 hq hqγ).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.sqrt_nonneg _))
  have hm := lintegral_rpow_le_of_twoTerm_gammaTwoHalf hq
    (Observable.cutoffHomogenizationError_nonneg M m ⟨s, hs0⟩) htail
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) hmajor
  have hmeas : Measurable (fun ω : CutoffSample d ↦ ENNReal.ofReal
      (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩ ω) ^ q) :=
    (ENNReal.measurable_ofReal.comp hX).pow measurable_const
  have hmap : (∫⁻ ω, ENNReal.ofReal (homogenizationError z m (1 / (J : ℝ))
      (coeffField M.nu m ω) (sigmaBar M m)) ^ q ∂M.P.toMeasure) =
      ∫⁻ ω, ENNReal.ofReal (Observable.cutoffHomogenizationError M m ⟨s, hs0⟩ ω) ^ q
        ∂(cutoffSampleLaw M).toMeasure :=
    (lintegral_congr_ae (heq'.mono fun _ hω ↦ congrArg
      (fun r : ℝ ↦ ENNReal.ofReal r ^ q) hω)).trans (hT.lintegral_comp hmeas)
  rw [hmap]
  simpa only [C, one_div, ENNReal.rpow_rpow_inv (zero_lt_one.trans_le hq).ne'] using
    ENNReal.rpow_le_rpow hm (by positivity : 0 ≤ 1 / q)

/-- Equation (3.16) (extended order). The dimensional index can be fixed before the shell model,
with the moment range extended up to `9 γ⁻¹`. -/
theorem exists_matching_cutoff_error_moment (d : ℕ) :
    ∃ J : ℕ, 64 ≤ J ∧ ∀ cstar : ℝ, 0 < cstar →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (z : Vec d) (m : ℤ) (q : ℝ), 1 ≤ q → q ≤ 9 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨J, hJ, _, _⟩ := Prelim.exists_homogenization_scale_separation d
  exact ⟨J, hJ, fun _ hc ↦ matching_cutoff_error_moment d J hJ hc⟩

/-- Equation (3.16).
The matching-cutoff error has moments of orders from one to three times the inverse disorder. -/
theorem homogenization_cutoff_moment_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  have _hd := hd
  intro cstar hc _
  obtain ⟨C, δ, hC, hδ, hδ4, h⟩ := matching_cutoff_error_moment d J hJ hc
  refine ⟨C, δ, hC, hδ, hδ4, fun γ hγ hγδ M hM _ z m q hq hqγ ↦ ?_⟩
  exact h γ hγ hγδ M hM z m q hq (hqγ.trans (by linarith only [inv_pos.mpr hγ]))

end AZCondensed
