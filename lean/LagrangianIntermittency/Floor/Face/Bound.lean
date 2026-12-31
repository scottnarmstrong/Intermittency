module

public import LagrangianIntermittency.Floor.Face.Limit
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells

/-! # A bounded function has small cell gradients (`sections/06-floor.tex:36-40`)

Steps 2 and 3 of the proof of `g_{m,n}(ξ) ≤ d`, for a function `u` on an open set `V` with a weak
derivative `g`: if `|u| ≤ B` a.e. on `V` and the closed cube `closure (y + □_n)` lies in `V`, then
`|(g)_{y + □_n}| ≤ 2B / 3^n`. -/

public section

open MeasureTheory Set Metric Homogenization AnomalousScaling

namespace LagrangianIntermittency

variable {d : ℕ}

/-- From the integral over the cube to its average: `|∫_{y+□_n} g| ≤ K (3^n)^{d-1}` gives
`|(g)_{y+□_n}| ≤ K / 3^n`. -/
theorem liface_abs_average_le_of_integral {g : Vec d → ℝ} {y : Vec d} {n : ℤ} {K : ℝ} (hd : 1 ≤ d)
    (h : |∫ x in ball y ((3 : ℝ) ^ n / 2), g x| ≤ K * (2 * ((3 : ℝ) ^ n / 2)) ^ (d - 1)) :
    |volumeAverage (cube y n) g| ≤ K / (3 : ℝ) ^ n := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hpow : (2 * ((3 : ℝ) ^ n / 2)) ^ (d - 1) * (3 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ d := by
    rw [mul_div_cancel₀ _ two_ne_zero, ← pow_succ, Nat.sub_add_cancel hd]
  have hvol : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  rw [volumeAverage, TwoLevel.chain_volume_cube, abs_mul, abs_inv, abs_of_pos hvol,
    IntermittentField.Dimension.cube_eq_ball,
    inv_mul_eq_div, div_le_div_iff₀ hvol h3]
  calc |∫ x in ball y ((3 : ℝ) ^ n / 2), g x| * (3 : ℝ) ^ n
      ≤ K * (2 * ((3 : ℝ) ^ n / 2)) ^ (d - 1) * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_right h h3.le
    _ = K * ((3 : ℝ) ^ n) ^ d := by rw [mul_assoc, hpow]

/-- A point of the lower slab of `closedBall y (r + δ)` is carried into `closedBall y (r + δ)` by the
shift `(2r + δ) eᵢ`. -/
theorem liface_shift_mem {y x : Vec d} {r δ : ℝ} {i : Fin d} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hx : x ∈ closedBall y (r + δ)) (hxi : x i ≤ y i - r) :
    x + (2 * r + δ) • basisVec i ∈ closedBall y (r + δ) := by
  rw [mem_closedBall, dist_pi_le_iff (by linarith)] at hx ⊢
  intro k
  by_cases hk : k = i
  · subst hk
    have := hx k
    rw [Real.dist_eq, abs_le] at this ⊢
    simp only [basisVec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    constructor <;> linarith [this.1, this.2]
  · simpa [basisVec, hk] using hx k

/-- **Bounded functions have small cell gradients.** -/
theorem liface_abs_average_le {V : Set (Vec d)} (hV : IsOpen V) {u g : Vec d → ℝ} {i : Fin d}
    (hw : HasWeakPartialDerivOn V i u g) (hg : IntegrableOn g V) (hu : IntegrableOn u V)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᵐ x ∂volume, x ∈ V → |u x| ≤ B) {y : Vec d} {n : ℤ}
    (hQ : closedBall y ((3 : ℝ) ^ n / 2) ⊆ V) :
    |volumeAverage (cube y n) g| ≤ 2 * B / (3 : ℝ) ^ n := by
  have hr : (0 : ℝ) < (3 : ℝ) ^ n / 2 := by positivity
  refine liface_abs_average_le_of_integral (Fin.pos_iff_nonempty.2 ⟨i⟩) ?_
  refine liface_abs_integral_le hV hw hg hu hr hQ (K := fun _ ↦ 2 * B) continuous_const
    (fun _ _ ↦ by linarith) fun δ hδ hsub ↦ ?_
  have hB' : ∀ᵐ x ∂volume, x + (2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i ∈ V →
      |u (x + (2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i)| ≤ B :=
    (measurePreserving_add_right volume ((2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i)
      ).quasiMeasurePreserving.ae hB
  filter_upwards [hB, hB'] with x h1 h2 hx hxi
  have hx2 : x ∈ V := hsub hx
  have hx3 : x + (2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i ∈ V :=
    hsub (liface_shift_mem hr.le hδ.le hx hxi)
  linarith [abs_sub (u x) (u (x + (2 * ((3 : ℝ) ^ n / 2) + δ) • basisVec i)), h1 hx2, h2 hx3]

end LagrangianIntermittency
