module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The strong limit of positive resolvent products -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Filter
open scoped NNReal Ring Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A positive operator shifted by a positive scalar is invertible. -/
theorem current_positive_add_smul_one_isUnit {B : H →L[ℝ] H} (hB : B.IsPositive)
    {delta : ℝ} (hd : 0 < delta) : IsUnit (B + delta • 1) := by
  let c : ℝ≥0 := ⟨delta, hd.le⟩
  refine isUnit_of_forall_le_norm_inner_map _ (c := c) hd fun x => ?_
  calc
    ‖x‖ ^ 2 * (c : ℝ) ≤ inner ℝ ((B + delta • 1) x) x := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_comm (‖x‖ ^ 2)]
      exact le_add_of_nonneg_left (hB.inner_nonneg_left x)
    _ ≤ ‖inner ℝ ((B + delta • 1) x) x‖ := le_abs_self _

/-- The regularizer `B(B + δI)⁻¹` is a contraction for positive `δ`. -/
theorem current_positive_resolventProduct_norm_le {B : H →L[ℝ] H} (hB : B.IsPositive)
    {delta : ℝ} (hd : 0 < delta) :
    ‖B * (B + delta • 1)⁻¹ʳ‖ ≤ 1 := by
  let A := B + delta • (1 : H →L[ℝ] H)
  have hA := current_positive_add_smul_one_isUnit hB hd
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  let y := A⁻¹ʳ x
  have hy : B y + delta • y = x := congrArg (fun T : H →L[ℝ] H => T x)
    (Ring.mul_inverse_cancel A hA)
  change ‖B y‖ ≤ 1 * ‖x‖
  rw [one_mul, ← hy, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
    real_inner_smul_right]
  have hcross : 0 ≤ 2 * (delta * inner ℝ (B y) y) :=
    mul_nonneg (by norm_num) (mul_nonneg hd.le (hB.inner_nonneg_left y))
  linarith only [hcross, sq_nonneg ‖delta • y‖]

private theorem current_resolventProduct_apply_range {B : H →L[ℝ] H} (hB : B.IsPositive)
    {delta : ℝ} (hd : 0 < delta) (z : H) :
    (B * (B + delta • 1)⁻¹ʳ) (B z) = B z - delta • (B * (B + delta • 1)⁻¹ʳ) z := by
  let A := B + delta • (1 : H →L[ℝ] H)
  have hA := current_positive_add_smul_one_isUnit hB hd
  have hz : A⁻¹ʳ (B z) + delta • A⁻¹ʳ z = z := by
    have := congrArg (fun T : H →L[ℝ] H => T z) (Ring.inverse_mul_cancel A hA)
    change A⁻¹ʳ (B z + delta • z) = z at this
    simpa only [map_add, map_smul] using this
  have h := congrArg B hz
  change B (A⁻¹ʳ (B z)) = B z - delta • B (A⁻¹ʳ z)
  refine eq_sub_of_add_eq ?_
  simpa only [map_add, map_smul] using h

/-- `B(B + δI)⁻¹` tends strongly to the identity on the orthogonal complement
of the kernel as `δ` decreases to zero (`sections/10-currents.tex:284`). -/
theorem current_positive_resolventProduct_tendsto {B : H →L[ℝ] H} (hB : B.IsPositive)
    {Y : H} (hY : Y ∈ B.kerᗮ) :
    Tendsto (fun delta : ℝ => (B * (B + delta • 1)⁻¹ʳ) Y) (𝓝[>] 0) (𝓝 Y) := by
  have hclosure : Y ∈ closure (B.range : Set H) := by
    rw [← Submodule.topologicalClosure_coe, ← hB.isSelfAdjoint.adjoint_eq, ← B.orthogonal_ker]
    exact hY
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hclosure (eps / 3) (by positivity)
  change dist Y (B z) < eps / 3 at hz
  have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta * ‖z‖ < eps / 3 := by
    have hlim : Tendsto (fun delta : ℝ => delta * ‖z‖) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun delta : ℝ => delta) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [zero_mul] using hid.mul_const ‖z‖
    exact hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with delta hd hdelta
  let T := B * (B + delta • 1)⁻¹ʳ
  have hT := current_positive_resolventProduct_norm_le hB hd
  have hcontraction (x : H) : ‖T x‖ ≤ ‖x‖ := by
    calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖x‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg x)
  have hbetween : dist (T Y) (T (B z)) ≤ dist Y (B z) := by
    simpa only [dist_eq_norm, map_sub] using hcontraction (Y - B z)
  have hrange : dist (T (B z)) (B z) ≤ delta * ‖z‖ := by
    rw [current_resolventProduct_apply_range hB hd, dist_eq_norm, sub_right_comm, sub_self,
      zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hcontraction z) hd.le
  calc
    dist (T Y) Y ≤ dist (T Y) (T (B z)) + dist (T (B z)) Y := dist_triangle _ _ _
    _ ≤ dist Y (B z) + (dist (T (B z)) (B z) + dist (B z) Y) :=
      add_le_add hbetween (dist_triangle _ _ _)
    _ < eps := by rw [dist_comm (B z) Y]; linarith only [hz, hrange, hdelta]

end SpontaneousStochasticity.Current
