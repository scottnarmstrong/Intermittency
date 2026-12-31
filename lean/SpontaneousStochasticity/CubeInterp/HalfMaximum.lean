module

public import SpontaneousStochasticity.Classical.CubeGeometry
public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-! # The maximizing point and half-maximum subcube of the interpolation proof -/

public section

open Homogenization MeasureTheory Set Real
open scoped ENNReal

namespace SpontaneousStochasticity.CubeInterp

/-- The essential supremum of the absolute value on the open cube is attained
on the closed cube. -/
theorem cube_interpolation_max_abs {d : ℕ} {y : Vec d} {r : ℝ} (hr : 0 < r)
    {w : Vec d → ℝ} (hw : ContinuousOn w (closure (openCube y r))) :
    ∃ x ∈ closure (openCube y r),
      |w x| = (eLpNormEssSup w (volume.restrict (openCube y r))).toReal ∧
        ∀ z ∈ closure (openCube y r), |w z| ≤ |w x| := by
  let Q := openCube y r
  have ho : IsOpen Q := by
    change IsOpen (openCube y r)
    rw [Classical.openCube_eq_supBall y hr]
    exact Metric.isOpen_ball
  have hK : IsCompact (closure Q) := by
    change IsCompact (closure (openCube y r))
    rw [Classical.closure_openCube_eq_supClosedBall y hr]
    exact isCompact_closedBall _ _
  have hy : y ∈ Q := by
    change y ∈ openCube y r
    rw [Classical.openCube_eq_supBall y hr]
    exact Metric.mem_ball_self (half_pos hr)
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn ⟨y, subset_closure hy⟩ hw.abs
  have hmax {z : Vec d} (hz : z ∈ closure Q) : |w z| ≤ |w x| := hm hz
  let W := (eLpNormEssSup w (volume.restrict Q)).toReal
  have hupperE : eLpNormEssSup w (volume.restrict Q) ≤ ENNReal.ofReal |w x| := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using hmax (subset_closure hz)
  have hlt := hupperE.trans_lt ENNReal.ofReal_lt_top
  have hupper : W ≤ |w x| :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupperE).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  have hae : (fun z ↦ min |w z| W) =ᵐ[volume.restrict Q] fun z ↦ |w z| := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict Q)] with z hz
    apply min_eq_left
    have hh := ENNReal.toReal_mono hlt.ne hz
    simpa only [W, ← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hh
  have heq : EqOn (fun z ↦ min |w z| W) (fun z ↦ |w z|) Q :=
    Measure.eqOn_open_of_ae_eq hae ho ((hw.abs.inf' continuousOn_const).mono subset_closure)
      (hw.abs.mono subset_closure)
  have hxW := heq.of_subset_closure (hw.abs.inf' continuousOn_const) hw.abs
    subset_closure (Subset.rfl : closure Q ⊆ closure Q) hx
  exact ⟨x, hx, le_antisymm (min_eq_left_iff.mp hxW) hupper, fun _ hz ↦ hmax hz⟩

private theorem euclideanDist_le_sqrt_mul {d : ℕ} (x z : Vec d) :
    euclideanDist x z ≤ √(d : ℝ) * dist x z := by
  rw [euclideanDist, euclideanNorm, ← Real.sqrt_sq (dist_nonneg : 0 ≤ dist x z),
    ← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  unfold vecNormSq vecDot
  calc
    _ ≤ ∑ _i : Fin d, (dist x z) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := dist_le_pi_dist x z i
      rw [Real.dist_eq] at hi
      change (x i - z i) * (x i - z i) ≤ (dist x z) ^ 2
      rw [← sq, ← sq_abs (x i - z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = _ := by simp

/-- For positive essential supremum, the appendix's cube of side
`d^(-1/2) * (W / (2 * H))^(1/α)` lies inside the original cube and has
absolute value at least `W / 2` throughout. -/
theorem cube_interpolation_half_maximum {d : ℕ} (hd : 0 < d)
    (j : ℤ) (y : Vec d) (p α : ℝ) (_hp : 1 ≤ p) (hα : 0 < α) (_hα' : α ≤ 1)
    (w : Vec d → ℝ) (hw : ContinuousOn w (closure (openCube y (3 ^ j))))
    (H : ℝ)
    (hholder : ∀ x ∈ closure (openCube y (3 ^ j)), ∀ z ∈ closure (openCube y (3 ^ j)),
      |w x - w z| ≤ H * euclideanDist x z ^ α) :
    let Q := openCube y (3 ^ j)
    let W := (eLpNormEssSup w (volume.restrict Q)).toReal
    (3 : ℝ) ^ (-α * (j : ℝ)) * W ≤ H → 0 < W →
    let ρ := (d : ℝ) ^ (-(1 / 2 : ℝ)) * (W / (2 * H)) ^ (1 / α)
    ∃ x ∈ closure Q, |w x| = W ∧ ∃ z, openCube z ρ ⊆ Q ∧
      x ∈ closure (openCube z ρ) ∧ ∀ v ∈ openCube z ρ, W / 2 ≤ |w v| := by
  intro Q W hH hW ρ
  let R : ℝ := 3 ^ j
  have hR : 0 < R := by dsimp [R]; positivity
  have hHpos : 0 < H := (mul_pos (rpow_pos_of_pos (by norm_num) _) hW).trans_le hH
  have hscale : W ≤ R ^ α * H := by
    have he : (3 : ℝ) ^ (-α * (j : ℝ)) = (R ^ α)⁻¹ := by
      rw [show -α * (j : ℝ) = -((j : ℝ) * α) by ring, rpow_neg (by norm_num),
        rpow_mul (by norm_num : (0 : ℝ) ≤ 3), rpow_intCast]
    rwa [he, ← div_eq_inv_mul, div_le_iff₀ (rpow_pos_of_pos hR _), mul_comm H] at hH
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd₁ : 1 ≤ √(d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
  have hbase : 0 < W / (2 * H) := by positivity
  have hρ : 0 < ρ := mul_pos (rpow_pos_of_pos hd' _) (rpow_pos_of_pos hbase _)
  have hpow : (√(d : ℝ) * ρ) ^ α = W / (2 * H) := by
    have he : √(d : ℝ) * ρ = (W / (2 * H)) ^ α⁻¹ := by
      dsimp only [ρ]
      rw [Real.sqrt_eq_rpow, rpow_neg hd'.le, ← mul_assoc,
        mul_inv_cancel₀ (rpow_pos_of_pos hd' _).ne', one_mul, one_div]
    rw [he, rpow_inv_rpow hbase.le hα.ne']
  have hρR : ρ ≤ R := by
    have hb : √(d : ℝ) * ρ ≤ R := by
      rw [← rpow_le_rpow_iff (mul_nonneg (Real.sqrt_nonneg _) hρ.le) hR.le hα, hpow,
        div_le_iff₀ (mul_pos (by norm_num) hHpos)]
      exact hscale.trans (by nlinarith only [rpow_pos_of_pos hR α, hHpos])
    exact (le_mul_of_one_le_left hρ.le hd₁).trans hb
  obtain ⟨x, hx, hxW, _⟩ := cube_interpolation_max_abs hR hw
  obtain ⟨z, hzQ, hxz⟩ := Classical.exists_openCube_subset_with_mem_closure hρ hρR hx
  refine ⟨x, hx, hxW, z, hzQ, hxz, fun v hv ↦ ?_⟩
  have hzv : dist v z < ρ / 2 := by
    rwa [Classical.openCube_eq_supBall z hρ, Metric.mem_ball] at hv
  have hxz' : dist x z ≤ ρ / 2 := by
    rwa [Classical.closure_openCube_eq_supClosedBall z hρ, Metric.mem_closedBall] at hxz
  have hdist : dist x v ≤ ρ := by
    have ht := dist_triangle x z v
    rw [dist_comm z v] at ht
    linarith only [ht, hxz', hzv]
  have hdist' := (euclideanDist_le_sqrt_mul x v).trans
    (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _))
  have hc := (hholder x hx v (subset_closure (hzQ hv))).trans
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (euclideanDist_nonneg _ _) hdist' hα.le) hHpos.le)
  rw [hpow, show H * (W / (2 * H)) = W / 2 by field_simp] at hc
  have ht := abs_sub_abs_le_abs_sub (w x) (w v)
  change |w x| = W at hxW
  rw [hxW] at ht
  linarith only [hc, ht]

end SpontaneousStochasticity.CubeInterp
