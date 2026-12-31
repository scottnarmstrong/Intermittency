module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
import QuenchedIntermittency.Flat.Gram.Quad
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Gram matrix of the coordinate functions on a cube (`07-flat.tex:15`, Lemma 9.1(b))

On the open cube `Q = x₀ + (-ℓ/2, ℓ/2)^d = ball x₀ (ℓ/2)` the matrix of the linear functions
`ℓ_{e_a}(x) = x_a` is `G_Q(ℓ) = (ℓ²/12) Id`. -/

public section

namespace QuenchedIntermittency.Flat

open MeasureTheory

variable {d : ℕ}

/-- Fubini on a cube: the integral of a product of functions of the coordinates. -/
theorem qigram_integral_ball_prod (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (h : Fin d → ℝ → ℝ) :
    ∫ x in Metric.ball c r, ∏ i, h i (x i) =
      ∏ i, ∫ y in Set.Ioo (c i - r) (c i + r), h i y := by
  rw [ball_pi c hr]
  simp_rw [Real.ball_eq_Ioo]
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod h

private theorem integral_ioo_sub (c r : ℝ) (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ y in Set.Ioo (c - r) (c + r), g (y - c) = ∫ y in (-r)..r, g y := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun y ↦ g y) c]
  congr 1 <;> ring

private theorem integral_centre (c r : ℝ) (hr : 0 < r) :
    ∫ y in Set.Ioo (c - r) (c + r), (y - c) = 0 := by
  rw [integral_ioo_sub c r hr (fun y ↦ y)]
  simp

private theorem integral_centre_sq (c r : ℝ) (hr : 0 < r) :
    ∫ y in Set.Ioo (c - r) (c + r), (y - c) ^ 2 = 2 * r ^ 3 / 3 := by
  rw [integral_ioo_sub c r hr (fun y ↦ y ^ 2)]
  simp
  ring

private theorem integral_one_ioo (c r : ℝ) (hr : 0 < r) :
    ∫ _y in Set.Ioo (c - r) (c + r), (1 : ℝ) = 2 * r := by
  simp
  rw [max_eq_left (by linarith)]
  ring

private theorem integral_centre_prod (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (a b : Fin d) :
    ∫ x in Metric.ball c r, (x a - c a) * (x b - c b) =
      if a = b then (2 * r) ^ d * (r ^ 2 / 3) else 0 := by
  split_ifs with hab
  · subst hab
    have e : ∀ x : Fin d → ℝ, (x a - c a) * (x a - c a) =
        ∏ i, (if i = a then (x i - c a) ^ 2 else 1) := fun x ↦ by simp [sq]
    simp_rw [e]
    rw [qigram_integral_ball_prod c hr (fun i y ↦ if i = a then (y - c a) ^ 2 else 1)]
    have : ∀ i : Fin d, ∫ y in Set.Ioo (c i - r) (c i + r), (if i = a then (y - c a) ^ 2 else 1) =
        (if i = a then r ^ 2 / 3 else 1) * (2 * r) := by
      intro i
      by_cases hi : i = a
      · subst hi
        simp only [ite_true]
        rw [integral_centre_sq _ _ hr]
        ring
      · simp only [hi, ite_false, one_mul]
        exact integral_one_ioo _ _ hr
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have e : ∀ x : Fin d → ℝ, (x a - c a) * (x b - c b) =
        ∏ i, (if i = a then (x i - c a) else if i = b then (x i - c b) else 1) := fun x ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)]
      simp only [ite_true, hab, Ne.symm hab, ite_false]
      rw [Finset.prod_eq_one]
      · ring
      · intro i hi
        simp [Finset.mem_erase] at hi
        simp [hi.2, hi.1]
    simp_rw [e]
    rw [qigram_integral_ball_prod c hr
      (fun i y ↦ if i = a then (y - c a) else if i = b then (y - c b) else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using integral_centre _ _ hr)

private theorem integral_centre_single (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (a : Fin d) :
    ∫ x in Metric.ball c r, (x a - c a) = 0 := by
  have e : ∀ x : Fin d → ℝ, x a - c a = ∏ i, (if i = a then (x i - c a) else 1) := fun x ↦ by
    simp
  simp_rw [e]
  rw [qigram_integral_ball_prod c hr (fun i y ↦ if i = a then (y - c a) else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using integral_centre _ _ hr)

/-- The volume of the cube `ball c r` is `(2r)^d`. -/
theorem qigram_cube_volume (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball c r)).toReal = (2 * r) ^ d := by
  rw [Real.volume_pi_ball c hr, ENNReal.toReal_ofReal (by positivity)]
  simp

/-- The cube `ball c r` has finite volume. -/
theorem qigram_cube_volume_ne_top (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) ≠ ⊤ := by
  rw [Real.volume_pi_ball c hr]; exact ENNReal.ofReal_ne_top

/-- The coordinate functions are in `L²` of the cube `ball c r`. -/
theorem qigram_cube_memLp (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (a : Fin d) :
    MemLp (fun x : Fin d → ℝ ↦ x a) 2 (volume.restrict (Metric.ball c r)) := by
  have := qigram_isFinite (qigram_cube_volume_ne_top c hr)
  refine MemLp.of_bound (measurable_pi_apply a).aestronglyMeasurable (r + ‖c a‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h1 := dist_le_pi_dist x c a
  rw [Metric.mem_ball] at hx
  rw [Real.dist_eq] at h1
  rw [Real.norm_eq_abs]
  calc |x a| = |(x a - c a) + c a| := by simp
    _ ≤ |x a - c a| + |c a| := abs_add_le _ _
    _ ≤ r + ‖c a‖ := by rw [Real.norm_eq_abs]; linarith

/-- The mean of the coordinate `x_a` over the cube `ball c r` is `c_a`. -/
theorem qigram_cube_average (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (a : Fin d) :
    ⨍ y in Metric.ball c r, y a = c a := by
  have hm := qigram_cube_volume c hr
  have hm0 : (volume (Metric.ball c r)).toReal ≠ 0 := by rw [hm]; positivity
  have := qigram_isFinite (qigram_cube_volume_ne_top c hr)
  have : ∫ y in Metric.ball c r, y a = (volume (Metric.ball c r)).toReal * c a := by
    have h1 : ∫ y in Metric.ball c r, y a =
        ∫ y in Metric.ball c r, ((y a - c a) + c a) := by simp
    have hi : Integrable (fun y : Fin d → ℝ ↦ y a) (volume.restrict (Metric.ball c r)) :=
      (qigram_cube_memLp c hr a).integrable one_le_two
    have hi' : Integrable (fun y : Fin d → ℝ ↦ y a - c a) (volume.restrict (Metric.ball c r)) :=
      hi.sub (integrable_const _)
    rw [h1, integral_add hi' (integrable_const _), integral_centre_single c hr a]
    simp [Measure.real]
  rw [setAverage_eq, this]
  simp [Measure.real, hm0]

/-- Lemma 9.1(b): on the cube `ball x₀ (ℓ/2)`, the Gram matrix of the coordinates `ℓ_{e_a}(x) = x_a`
is `(ℓ²/12) Id`. -/
theorem qigram_cube_matrix (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    qigramMatrix (Metric.ball x₀ (ℓ / 2)) (fun a x ↦ x a) = (ℓ ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hr : 0 < ℓ / 2 := by positivity
  have hm := qigram_cube_volume x₀ hr
  ext a b
  rw [qigram_apply, hm]
  have e : ∀ x : Fin d → ℝ, qigramOsc (Metric.ball x₀ (ℓ / 2)) (fun a x ↦ x a) a x * 
      qigramOsc (Metric.ball x₀ (ℓ / 2)) (fun a x ↦ x a) b x = (x a - x₀ a) * (x b - x₀ b) := by
    intro x
    simp [qigramOsc, qigram_cube_average x₀ hr]
  simp_rw [e]
  rw [integral_centre_prod x₀ hr]
  have h2 : (2 * (ℓ / 2)) = ℓ := by ring
  rw [h2]
  by_cases hab : a = b
  · simp [hab]
    field_simp
    ring
  · simp [hab]

end QuenchedIntermittency.Flat
