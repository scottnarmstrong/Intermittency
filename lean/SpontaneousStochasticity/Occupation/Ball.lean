module

public import Homogenization.Ambient.Euclidean
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SpontaneousStochasticity.Classical.CubeInterpolation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The maximum bound for nonnegative zero-trace functions on cubes -/

public section

namespace SpontaneousStochasticity.Occupation

open Homogenization MeasureTheory Real Set
open SpontaneousStochasticity.Classical
open scoped ENNReal

/-- Zero boundary values and a Hölder bound control the maximum by the integral.
The constant is uniform in the side of the triadic cube. -/
theorem occupation_max_le_integral {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℤ) (y : Vec d) (w : Vec d → ℝ) (H A : ℝ),
      0 ≤ H → 0 ≤ A →
      let Q := openCube y ((3 : ℝ) ^ M)
      ContinuousOn w (closure Q) →
      (∀ x ∈ closure Q, 0 ≤ w x) →
      (∀ x ∈ closure Q \ Q, w x = 0) →
      (∀ x ∈ closure Q, ∀ z ∈ closure Q, |w x - w z| ≤ H * euclideanDist x z ^ α) →
      (∫ x in Q, w x) ≤ A →
      ∀ x ∈ closure Q, w x ≤ C * H ^ ((d : ℝ) / (d + α)) * A ^ (α / (d + α)) := by
  obtain ⟨C₀, hC₀⟩ := cube_interpolation d
  let θ : ℝ := α / (d + α)
  let D : ℝ := (d : ℝ) ^ α
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hD : 1 ≤ D := one_le_rpow hd hα.le
  let C := (max 1 C₀) * D ^ (1 - θ)
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (rpow_pos_of_pos (zero_lt_one.trans_le hD) _)
  refine ⟨C, hC, ?_⟩
  intro M y w H A hH hA Q hw hw₀ hzero hhold hmass x hx
  let R : ℝ := (3 : ℝ) ^ M
  have hR : 0 < R := zpow_pos zero_lt_three _
  let b : Vec d := fun i => y i + R / 2
  have hb : b ∈ closure Q \ Q := by
    constructor
    · change b ∈ closure (openCube y R)
      rw [closure_openCube_eq_supClosedBall y hR, Metric.mem_closedBall,
        dist_pi_le_iff (half_pos hR).le]
      intro i
      change |y i + R / 2 - y i| ≤ R / 2
      rw [add_sub_cancel_left, abs_of_nonneg (half_pos hR).le]
    · intro hb
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      exact (hb i (mem_univ i)).2.ne (by rfl)
  have hbound (z : Vec d) (hz : z ∈ closure Q) : w z ≤ H * (D * R ^ α) := by
    have hz' : dist z y ≤ R / 2 := Metric.mem_closedBall.mp
      ((closure_openCube_eq_supClosedBall y hR) ▸ hz)
    have hb' : dist b y ≤ R / 2 := Metric.mem_closedBall.mp
      ((closure_openCube_eq_supClosedBall y hR) ▸ hb.1)
    have hdist : dist z b ≤ R := by
      have ht := dist_triangle z y b
      rw [dist_comm y b] at ht
      linarith only [ht, hz', hb']
    have hE : euclideanDist z b ≤ (d : ℝ) * R := by
      calc
        euclideanDist z b = ‖HilbertVec.ofVec (z - b)‖ := euclideanNorm_eq_norm_ofVec _
        _ ≤ (d : ℝ) * ‖z - b‖ := HilbertVec.norm_ofVec_le_mul_norm _
        _ ≤ (d : ℝ) * R := by rw [← dist_eq_norm]; gcongr
    have hh := (hhold z hz b hb.1).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (euclideanDist_nonneg _ _) hE hα.le) hH)
    rw [hzero b hb, sub_zero, abs_of_nonneg (hw₀ z hz), mul_rpow (zero_le_one.trans hd) hR.le] at hh
    exact hh
  have ho : IsOpen Q := by
    change IsOpen (openCube y R)
    rw [openCube_eq_supBall y hR]
    exact Metric.isOpen_ball
  let W := (eLpNormEssSup w (volume.restrict Q)).toReal
  have hWtop : eLpNormEssSup w (volume.restrict Q) ≤ ENNReal.ofReal (H * (D * R ^ α)) := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ z (subset_closure hz))]
    exact hbound z (subset_closure hz)
  have hWle : W ≤ H * (D * R ^ α) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hWtop).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hxW : w x ≤ W := by
    have ha : (fun z => min (w z) W) =ᵐ[volume.restrict Q] w := by
      filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict Q),
        ae_restrict_mem (μ := volume) ho.measurableSet] with z hz hQ
      apply min_eq_left
      have hm := ENNReal.toReal_mono (hWtop.trans_lt ENNReal.ofReal_lt_top).ne hz
      simpa only [W, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (hw₀ z (subset_closure hQ)), ENNReal.toReal_ofReal (hw₀ z (subset_closure hQ))]
        using hm
    have he := Measure.eqOn_open_of_ae_eq ha ho
      ((hw.inf' continuousOn_const).mono subset_closure) (hw.mono subset_closure)
    exact min_eq_left_iff.mp
      (he.of_subset_closure (hw.inf' continuousOn_const) hw subset_closure
        (Subset.rfl : closure Q ⊆ closure Q) hx)
  have hscale : (3 : ℝ) ^ (-α * (M : ℝ)) * W ≤ H * D := by
    have he : (3 : ℝ) ^ (-α * (M : ℝ)) = (R ^ α)⁻¹ := by
      rw [show -α * (M : ℝ) = -((M : ℝ) * α) by ring, rpow_neg (by norm_num),
        rpow_mul (by norm_num : (0 : ℝ) ≤ 3), rpow_intCast]
    rw [he, ← div_eq_inv_mul, div_le_iff₀ (rpow_pos_of_pos hR _)]
    simpa only [mul_assoc] using hWle
  have hW := hC₀ M y 1 α le_rfl hα hα' w hw (H * D)
    (fun z hz u hu => (hhold z hz u hu).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH hD) (rpow_nonneg
        (euclideanDist_nonneg _ _) _))) hscale
  have he : (∫ z in Q, |w z|) = ∫ z in Q, w z :=
    setIntegral_congr_fun ho.measurableSet fun z hz => abs_of_nonneg (hw₀ z (subset_closure hz))
  have hθ : 0 < θ := div_pos hα (by positivity)
  have hθ' : 1 - θ = (d : ℝ) / (d + α) := by
    dsimp [θ]
    have hn : (d : ℝ) + α ≠ 0 := by positivity
    field_simp
    ring
  change W ≤ C₀ * ((∫ z in Q, |w z| ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹) ^
    (1 * α / (d + 1 * α)) * (H * D) ^ (1 - 1 * α / (d + 1 * α)) at hW
  simp only [one_mul, inv_one, rpow_one, he] at hW
  have hm₀ : 0 ≤ ∫ z in Q, w z :=
    integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) ho.measurableSet).mono
      fun z hz => hw₀ z (subset_closure hz))
  apply hxW.trans (hW.trans ?_)
  rw [← hθ', mul_rpow hH (zero_le_one.trans hD)]
  calc
    _ ≤ max 1 C₀ * A ^ θ * (H ^ (1 - θ) * D ^ (1 - θ)) := by
      have hAθ := rpow_le_rpow hm₀ hmass hθ.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right ..) hAθ (rpow_nonneg hm₀ _) (le_max_left .. |>.trans' zero_le_one))
        (by positivity)
    _ = _ := by dsimp [C]; ring

end SpontaneousStochasticity.Occupation
