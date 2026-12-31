module

public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import IntermittentField.Exponents.Dimension.Kernel
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Process.Markov.Killed
import SpontaneousStochasticity.Brown.StoppingGeometry

/-! # The covering cubes of Proposition `p.clt` and the displacement over a short time

`sections/10-clt.tex:66` and `:84-88`: every point of `y + □_M` lies in `z + □̄_{h−1}` for a point
`z` of the lattice `3^{h−1}ℤ^d ∩ (y + □_M + □_h)`; a path from such a point which has not left
`z + □_h` is within `√d 3^h` of it. -/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Pointwise

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- **The cover** (`10:66`): every `w ∈ y + □_M` lies in `z + □̄_{h−1}` for some
`z ∈ 3^{h−1}ℤ^d ∩ (y + □_M + □_h)`. -/
theorem llclt2_cover {y w : Vec d} {M h : ℤ} (hw : w ∈ cube y M) :
    ∃ z : Vec d, (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ (h - 1)) ∧
      z ∈ cube y M + cube (0 : Vec d) h ∧ w ∈ closure (cube z (h - 1)) := by
  set s : ℝ := 3 ^ (h - 1) with hs
  have hs0 : 0 < s := zpow_pos (by norm_num) _
  set z : Vec d := fun i ↦ (round (w i / s) : ℝ) * s with hz
  have hclose' (i : Fin d) : |w i - z i| ≤ s / 2 := by
    have h1 := abs_sub_round (w i / s)
    have e : w i - z i = (w i / s - round (w i / s)) * s := by
      simp only [hz]
      field_simp
    rw [e, abs_mul, abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_right h1 hs0.le).trans_eq (by ring)
  have hclose : ‖w - z‖ ≤ s / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hclose'
  refine ⟨z, ⟨fun i ↦ round (w i / s), rfl⟩, ?_, ?_⟩
  swap
  · rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm]
    exact hclose
  have hzw : z - w ∈ cube (0 : Vec d) h := by
    have h3 : (3 : ℝ) ^ h = 3 * s := by
      rw [hs, zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
      ring
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_sub_rev, h3]
    exact hclose.trans_lt (by linarith)
  have := Set.add_mem_add hw hzw
  rwa [add_sub_cancel] at this

/-- `|v − w| ≤ √d 3^h` for `w ∈ z + □̄_{h−1}` and `v ∈ z + □_h`. -/
theorem llclt2_vecNorm_sub_le {z v w : Vec d} {h : ℤ} (hw : w ∈ closure (cube z (h - 1)))
    (hv : v ∈ cube z h) : Book.Ch02.vecNorm (v - w) ≤ Real.sqrt d * 3 ^ h := by
  refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm,
    zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hw
  rw [mem_cube_iff_norm_sub_lt] at hv
  have h3 : (0 : ℝ) < 3 ^ h := zpow_pos (by norm_num) _
  have h4 := norm_sub_le_norm_sub_add_norm_sub v z w
  rw [norm_sub_rev z] at h4
  linarith

/-- **Displacement over a short time** (`10:84-88`): if the diffusion from `w ∈ z + □̄_{h−1}` leaves
`z + □_h` before time `r` with probability at most `p`, then
`𝔼^w_ω[min(2, a |X_r − w|)] ≤ 2p + a √d 3^h`. -/
theorem llclt2_displacement (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {z w : Vec d} {h : ℤ}
    (hw : w ∈ closure (cube z (h - 1))) (r : ℝ≥0) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hexit : (cutoffDiffusion hd hγ ν m ω w).toMeasure
      {v | ContinuousPath.exitTime (cube z h) v ≤ (r : ℝ≥0∞)} ≤ ENNReal.ofReal p) :
    ∫⁻ v, ENNReal.ofReal (min 2 (a * Book.Ch02.vecNorm (v r - w)))
        ∂(cutoffDiffusion hd hγ ν m ω w).toMeasure ≤
      ENNReal.ofReal (2 * p + a * (Real.sqrt d * 3 ^ h)) := by
  have := (cutoffDiffusion hd hγ ν m ω w).2
  set L := (cutoffDiffusion hd hγ ν m ω w).toMeasure with hL
  have hU : IsOpen (cube z h) := by
    have e : cube z h = Metric.ball z ((3 : ℝ) ^ h / 2) :=
      Set.ext fun v ↦ by rw [mem_cube_iff_norm_sub_lt, mem_ball_iff_norm]
    rw [e]
    exact Metric.isOpen_ball
  set E : Set (ContinuousPath (Vec d)) :=
    {v | ContinuousPath.exitTime (cube z h) v ≤ (r : ℝ≥0∞)}
  have hEm : MeasurableSet E := by
    have e : E = {v | (r : ℝ≥0∞) < ContinuousPath.exitTime (cube z h) v}ᶜ := by
      ext v
      simp [E]
    rw [e]
    exact (Process.llmarkov_measurableSet_alive hU r).compl
  have h3 : (0 : ℝ) ≤ a * (Real.sqrt d * 3 ^ h) :=
    mul_nonneg ha (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (by norm_num) _))
  have hpt (v : ContinuousPath (Vec d)) :
      ENNReal.ofReal (min 2 (a * Book.Ch02.vecNorm (v r - w))) ≤
        E.indicator (fun _ ↦ ENNReal.ofReal 2) v +
          ENNReal.ofReal (a * (Real.sqrt d * 3 ^ h)) := by
    by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans le_self_add
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hmem : v r ∈ cube z h :=
        ContinuousPath.mem_of_lt_exitTime _ v r (not_le.1 hv)
      exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (llclt2_vecNorm_sub_le hw hmem) ha))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hEm, lintegral_const,
    measure_univ, mul_one, ENNReal.ofReal_add (mul_nonneg zero_le_two hp) h3,
    ENNReal.ofReal_mul zero_le_two]
  exact add_le_add (mul_le_mul_right hexit _) le_rfl

end LagrangianIntermittency.Invariance
