module

public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Homogenization.Probability.Source.Coarse
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The local mean-value estimate for shell increments

A compactly supported radial kernel inside the unit ball gives a dimensional
pointwise bound for continuous weakly harmonic functions.
-/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Section3.Provider.Diffusivity
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector

namespace AZCondensed.Fresh.Covariance

/-- A continuous weakly harmonic function at the centre of an interior unit
ball is controlled by its integral absolute value over that ball. -/
theorem exists_abs_le_integral_of_weaklyHarmonicOn (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {u : Vec d → ℝ} {x : Vec d},
      euclideanClosedBall x 1 ⊆ U → LocallyIntegrable u volume → ContinuousOn u U →
      IsWeaklyHarmonicOn U u → |u x| ≤ C * ∫ y in euclideanBall x 1, |u y| := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  let k := annulusBump (1 / 4) (1 / 2)
  let mass := ∫ y : Vec (m + 1), k (Corrector.euclideanNorm y)
  have hk : Continuous k := continuous_annulusBump _ _
  have hk₀ (s : ℝ) (hs : s ≤ 1 / 4) : k s = 0 := annulusBump_eq_zero_of_le (by norm_num) hs
  have hk₁ (s : ℝ) (hs : 1 / 2 ≤ s) : k s = 0 := annulusBump_eq_zero_of_ge (by norm_num) hs
  have hnonneg (s : ℝ) : 0 ≤ k s := annulusBump_nonneg _ _ _
  have hbound (s : ℝ) : k s ≤ 1 := by
    dsimp only [k, annulusBump]
    exact max_le zero_le_one (by nlinarith only [sq_nonneg (s - 3 / 8)])
  have hmass (x : Vec (m + 1)) : (∫ y, k (Corrector.euclideanNorm (y - x))) = mass :=
    integral_sub_right_eq_self (fun y : Vec (m + 1) ↦ k (Corrector.euclideanNorm y)) x
  have hpos : 0 < mass := by
    rw [← hmass 0]
    exact integral_radial_pos hk hnonneg (by norm_num) hk₁ (t₀ := 3 / 8)
      (by norm_num) (annulusBump_pos (by norm_num) (by norm_num)) 0
  refine ⟨mass⁻¹, inv_pos.mpr hpos, ?_⟩
  intro U u x hU hu hcu hh
  let V := euclideanBall x (3 / 4)
  have hVo : IsOpen V := isOpen_euclideanBall _ _
  have hVU : V ⊆ U := by
    apply Set.Subset.trans _ hU
    intro y hy
    rw [mem_euclideanClosedBall_iff_euclideanNorm_le (by norm_num)]
    exact (mem_euclideanBall_iff_euclideanNorm_lt (by norm_num)).1 hy |>.le.trans (by norm_num)
  have hrad (z : Vec (m + 1)) (hz : z ∈ V) : euclideanClosedBall z (1 / 4) ⊆ U := by
    intro y hy
    apply hU
    rw [mem_euclideanClosedBall_iff_euclideanNorm_le (by norm_num)]
    have hy' := (mem_euclideanClosedBall_iff_euclideanNorm_le (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hy
    have hz' := (mem_euclideanBall_iff_euclideanNorm_lt (by norm_num : (0 : ℝ) ≤ 3 / 4)).1 hz
    change Homogenization.euclideanNorm (y - z) ≤ _ at hy'
    change Homogenization.euclideanNorm (z - x) < _ at hz'
    change Homogenization.euclideanNorm (y - x) ≤ 1
    rw [← sub_add_sub_cancel y z x]
    exact (Source.Coarse.euclideanNorm_add_le _ _).trans (by linarith only [hy', hz'])
  obtain ⟨v, hvc, hveq, hvl⟩ :=
    exists_contDiff_ae_eq_of_isWeaklyHarmonicOn hVo (by norm_num) hrad hu hh
  have heq : Set.EqOn v u V := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hVo hvc.continuous.continuousOn (hcu.mono hVU)
    filter_upwards [ae_restrict_mem hVo.measurableSet, ae_restrict_of_ae hveq] with y hy h
    exact h hy
  have hhalf : euclideanClosedBall x (1 / 2) ⊆ V := by
    intro y hy
    rw [mem_euclideanBall_iff_euclideanNorm_lt (by norm_num)]
    exact ((mem_euclideanClosedBall_iff_euclideanNorm_le (by norm_num)).1 hy).trans_lt (by norm_num)
  have hmean := integral_mul_radial_eq_mul_integral_of_harmonic
    (hvc.of_le (by simp)) hk (by norm_num) (by norm_num) hk₀ hk₁
    (radialMoment_annulusBump_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    (fun y hy ↦ hvl y (hhalf hy))
  rw [hmass, heq (center_mem_euclideanBall x (by norm_num))] at hmean
  have hcomp (y : Vec (m + 1)) (hy : y ∉ V) : k (Corrector.euclideanNorm (y - x)) = 0 :=
    hk₁ _ ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans
      (le_of_not_gt fun h ↦ hy ((mem_euclideanBall_iff_euclideanNorm_lt (by norm_num)).2 h)))
  have hi' : IntegrableOn u (euclideanClosedBall x 1) :=
    hu.integrableOn_isCompact (isCompact_euclideanClosedBall x zero_le_one)
  have hi : IntegrableOn (fun y ↦ |u y|) (euclideanBall x 1) :=
    (hi'.mono_set (by simpa only [abs_one] using
      euclideanBall_subset_euclideanClosedBall_abs x (1 : ℝ))).abs
  have hB : V ⊆ euclideanBall x 1 := euclideanBall_subset_euclideanBall (by norm_num) (by norm_num)
  have hl : |u x| * mass ≤ ∫ y in euclideanBall x 1, |u y| := by
    rw [← abs_of_pos hpos, ← abs_mul, ← hmean, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := euclideanBall x 1) (fun y hy ↦ by
      rw [hcomp y (fun h ↦ hy (hB h)), mul_zero, norm_zero])]
    apply integral_mono_ae (integrable_mul_radial hvc.continuous hk (by norm_num) hk₁ x).norm.integrableOn hi
    filter_upwards with y
    by_cases hy : y ∈ V
    · rw [Real.norm_eq_abs, abs_mul, heq hy, abs_of_nonneg (hnonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbound _)
    · rw [hcomp y hy, mul_zero, norm_zero]
      exact abs_nonneg _
  rwa [← div_eq_inv_mul, le_div_iff₀ hpos]

end AZCondensed.Fresh.Covariance
