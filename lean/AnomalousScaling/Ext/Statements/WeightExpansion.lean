module

public import Homogenization.Besov.Basic
public import Homogenization.Geometry.CubeMetric
public import Homogenization.Multiscale.NormalizedNorms
import Homogenization.Besov.Negative
import Homogenization.Besov.Poincare.Projection
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The integral of a function against a regular weight, in terms of its means

If the weight `Φ` is bounded by `K` on a triadic cube `Q` and oscillates by at most `K 3^{-n}` on
the subcubes of depth `n`, then `|(gΦ)_Q|` is at most `∑_n K 3^{-n}` times the mean of `|(g)_T|`
over the subcubes `T` of depth `n + 1`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem cubeCenter_mem (T : TriadicCube d) : cubeCenter T ∈ cubeSet T := by
  have : 0 < cubeScaleFactor T := zpow_pos (by norm_num) _
  intro i
  rw [cubeCenter]
  constructor <;> nlinarith

private theorem abs_descendantsAverage_le (Q : TriadicCube d) (n : ℕ) (F : TriadicCube d → ℝ) :
    |descendantsAverage Q n F| ≤ descendantsAverage Q n fun T ↦ |F T| := by
  simp only [descendantsAverage]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

private theorem descendantsAverage_sub (Q : TriadicCube d) (n : ℕ) (F G : TriadicCube d → ℝ) :
    descendantsAverage Q n F - descendantsAverage Q n G =
      descendantsAverage Q n fun T ↦ F T - G T := by
  simp only [descendantsAverage, Finset.sum_sub_distrib, mul_sub]

/-- One step of the expansion. -/
private theorem abs_step_le {Q : TriadicCube d} {g Φ : Vec d → ℝ} {K : ℝ}
    (hg : IntegrableOn g (cubeSet Q)) {n : ℕ}
    (hosc : ∀ T ∈ descendantsAtDepth Q n, ∀ x ∈ cubeSet T, ∀ y ∈ cubeSet T,
      |Φ x - Φ y| ≤ K * (3 ^ n)⁻¹) :
    |descendantsAverage Q (n + 1) (fun T ↦ cubeAverage T g * Φ (cubeCenter T)) -
        descendantsAverage Q n fun T ↦ cubeAverage T g * Φ (cubeCenter T)| ≤
      K * (3 ^ n)⁻¹ * descendantsAverage Q (n + 1) fun T ↦ |cubeAverage T g| := by
  rw [descendantsAverage_add_eq_descendantsAverage_descendantsAverage,
    descendantsAverage_add_eq_descendantsAverage_descendantsAverage, descendantsAverage_sub,
    ← descendantsAverage_mul_left]
  refine (abs_descendantsAverage_le _ _ _).trans
    (descendantsAverage_le_descendantsAverage Q n fun T hT ↦ ?_)
  have hgT : IntegrableOn g (cubeSet T) := hg.mono_set (cubeSet_subset_of_mem_descendantsAtDepth hT)
  have h1 : cubeAverage T g * Φ (cubeCenter T) =
      descendantsAverage T 1 fun S ↦ cubeAverage S g * Φ (cubeCenter T) := by
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn T 1 _ hgT]
    unfold descendantsAverage
    rw [mul_assoc, Finset.sum_mul]
  rw [h1, descendantsAverage_sub, ← descendantsAverage_mul_left]
  refine (abs_descendantsAverage_le _ _ _).trans
    (descendantsAverage_le_descendantsAverage T 1 fun S hS ↦ ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hosc T hT _ (cubeSet_subset_of_mem_descendantsAtDepth hS
    (cubeCenter_mem S)) _ (cubeCenter_mem T)) (abs_nonneg _)

/-- The error after `n` steps. -/
private theorem abs_error_le {Q : TriadicCube d} {g Φ : Vec d → ℝ} {K : ℝ}
    (hg : IntegrableOn g (cubeSet Q)) (hgΦ : IntegrableOn (fun x ↦ g x * Φ x) (cubeSet Q)) {n : ℕ}
    (hosc : ∀ T ∈ descendantsAtDepth Q n, ∀ x ∈ cubeSet T, ∀ y ∈ cubeSet T,
      |Φ x - Φ y| ≤ K * (3 ^ n)⁻¹) :
    |cubeAverage Q (fun x ↦ g x * Φ x) -
        descendantsAverage Q n fun T ↦ cubeAverage T g * Φ (cubeCenter T)| ≤
      K * (3 ^ n)⁻¹ * cubeAverage Q fun x ↦ |g x| := by
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n _ hgΦ,
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n _ hg.abs,
    descendantsAverage_sub, ← descendantsAverage_mul_left]
  refine (abs_descendantsAverage_le _ _ _).trans
    (descendantsAverage_le_descendantsAverage Q n fun T hT ↦ ?_)
  have hsub := cubeSet_subset_of_mem_descendantsAtDepth hT
  have h1 : IntegrableOn g (cubeSet T) := hg.mono_set hsub
  have h2 : IntegrableOn (fun x ↦ g x * Φ x) (cubeSet T) := hgΦ.mono_set hsub
  have hV : 0 ≤ (cubeVolume T)⁻¹ := inv_nonneg.2 (cubeVolume_nonneg T)
  have heq : cubeAverage T (fun x ↦ g x * Φ x) - cubeAverage T g * Φ (cubeCenter T) =
      (cubeVolume T)⁻¹ * ∫ x in cubeSet T, g x * (Φ x - Φ (cubeCenter T)) := by
    simp only [cubeAverage, mul_sub]
    rw [integral_sub h2 (h1.mul_const _), integral_mul_const]
    ring
  rw [heq, abs_mul, abs_of_nonneg hV, cubeAverage, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hV
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ (h1.abs.const_mul _)
    (measurableSet_cubeSet T) fun x hx ↦ ?_)
  · have : IntegrableOn (fun x ↦ g x * (Φ x - Φ (cubeCenter T))) (cubeSet T) := by
      simp only [mul_sub]
      exact h2.sub (h1.mul_const _)
    exact this.abs
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hosc T hT x hx _ (cubeCenter_mem T)) (abs_nonneg _)

/-- The mean of `g` against a regular weight. -/
theorem abs_cubeAverage_mul_le_tsum {Q : TriadicCube d} {g Φ : Vec d → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg : IntegrableOn g (cubeSet Q)) (hgΦ : IntegrableOn (fun x ↦ g x * Φ x) (cubeSet Q))
    (hΦ : ∀ x ∈ cubeSet Q, |Φ x| ≤ K)
    (hosc : ∀ n, 1 ≤ n → ∀ T ∈ descendantsAtDepth Q n, ∀ x ∈ cubeSet T, ∀ y ∈ cubeSet T,
      |Φ x - Φ y| ≤ K * (3 ^ n)⁻¹) :
    ENNReal.ofReal |cubeAverage Q fun x ↦ g x * Φ x| ≤
      ∑' n : ℕ, ENNReal.ofReal (K * (3 ^ n)⁻¹ *
        descendantsAverage Q (n + 1) fun T ↦ |cubeAverage T g|) := by
  set S : ℕ → ℝ := fun n ↦ descendantsAverage Q n fun T ↦ cubeAverage T g * Φ (cubeCenter T)
  set t : ℕ → ℝ := fun n ↦ K * (3 ^ n)⁻¹ *
    descendantsAverage Q (n + 1) fun T ↦ |cubeAverage T g| with ht
  have ht0 : ∀ n, 0 ≤ t n := fun n ↦
    mul_nonneg (by positivity) (descendantsAverage_nonneg _ _ _ fun _ _ ↦ abs_nonneg _)
  have hS : ∀ n, |S (n + 1)| ≤ ∑ i ∈ Finset.range (n + 1), t i := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, ht, pow_zero, inv_one, mul_one]
      rw [← descendantsAverage_mul_left]
      refine (abs_descendantsAverage_le _ _ _).trans
        (descendantsAverage_le_descendantsAverage Q 1 fun T hT ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hΦ _ (cubeSet_subset_of_mem_descendantsAtDepth hT (cubeCenter_mem T))) (abs_nonneg _)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 := abs_step_le hg (hosc (n + 1) (by omega))
      have h2 := abs_add_le (S (n + 1)) (S (n + 1 + 1) - S (n + 1))
      rw [add_sub_cancel] at h2
      exact h2.trans (add_le_add ih h1)
  set M := cubeAverage Q fun x ↦ |g x|
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ∑' i, ENNReal.ofReal (t i) +
      ENNReal.ofReal (K * (3 ^ (n + 1))⁻¹ * M)) Filter.atTop
      (nhds (∑' i, ENNReal.ofReal (t i) + ENNReal.ofReal (K * 0 * M))) := by
    refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal (Filter.Tendsto.mul_const _
      (Filter.Tendsto.const_mul _ ?_)))
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, inv_pow] using h
  rw [mul_zero, zero_mul, ENNReal.ofReal_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have h1 := abs_error_le hg hgΦ (hosc (n + 1) (by omega))
  have h2 : |cubeAverage Q fun x ↦ g x * Φ x| ≤
      ∑ i ∈ Finset.range (n + 1), t i + K * (3 ^ (n + 1))⁻¹ * M := by
    have h3 := abs_add_le (S (n + 1)) ((cubeAverage Q fun x ↦ g x * Φ x) - S (n + 1))
    rw [add_sub_cancel] at h3
    exact h3.trans (add_le_add (hS n) h1)
  refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ht0 i]
  exact ENNReal.sum_le_tsum _

end AnomalousScaling
