module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Frozen.Defs.inviscidSolution
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
public import ScalarMultifractal.Paths.Rate.Selection

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.PathMoments.LowerCell.Cell
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Peclet.Upper.Cover
import ScalarMultifractal.Increments.Upper
import ScalarMultifractal.Paths.Rate.CellIncrement

/-!
# The structure function of the path for one sample

`sections/12-paths.tex:36-48`. The average over the starting points in `□_{m-2}` is the average over its cells of
scale `l`; summing the bound for one cell and replacing the viscous by the inviscid solution gives the mean of
`|u⁰(z+w) - u⁰(z)|^p` over `z ∈ □_{m-2}`, `w ∈ □_{l+2}`, the selection supremum, and the exit probabilities.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- `⨍_{z ∈ □_k} ⨍_{w ∈ □_l} |u(z+w) - u(z)|^p`. -/
@[expose] noncomputable def incAvg (u : Vec d → ℝ) (p : ℝ) (k l : ℤ) : ℝ≥0∞ :=
  (volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ z in cube 0 k,
    (volume (cube (0 : Vec d) l))⁻¹ * ∫⁻ w in cube 0 l, ENNReal.ofReal (|u (z + w) - u z| ^ p)

/-- The mean over `□_k` as the mean over the cells of scale `l` of the means over the cells. -/
private theorem avg_eq [NeZero d] {l k : ℤ} (hk : l ≤ k) (f : Vec d → ℝ≥0∞) :
    (volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ z in cube 0 k, f z =
      ((cellIndex d l k).ncard : ℝ≥0∞)⁻¹ * ∑ y ∈ (finite_cellIndex d l k).toFinset,
        ((volume (cube (latticePt l y) l))⁻¹ * ∫⁻ z in cube (latticePt l y) l, f z) := by
  have := (finite_cellIndex d l k).fintype
  have e (y : Fin d → ℤ) : (0 : Vec d) + (3 : ℝ) ^ l • (fun i ↦ (y i : ℝ)) = latticePt l y := by
    funext i; simp [latticePt]
  have h := lipeu_avg_cube_eq hk (0 : Vec d) f
  simp only [e] at h
  rw [h, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  congr 1
  exact (Finset.sum_subtype _ (fun y ↦ (finite_cellIndex d l k).mem_toFinset)
    fun y ↦ (volume (cube (latticePt l y) l))⁻¹ * ∫⁻ z in cube (latticePt l y) l, f z).symm

/-- For `z ∈ y + □_l`, an integral over `y + □_{l+1}` is at most the integral over the displacements in `□_{l+2}`. -/
private theorem setLIntegral_cube_le {y z : Vec d} {l : ℤ} (hz : z ∈ cube y l) (f : Vec d → ℝ≥0∞) :
    ∫⁻ x in cube y (l + 1), f x ≤ ∫⁻ w in cube 0 (l + 2), f (z + w) := by
  have hsub : (fun w ↦ z + w) ⁻¹' cube y (l + 1) ⊆ cube 0 (l + 2) := fun w hw ↦ by
    rw [Set.mem_preimage, Dimension.cube_eq_ball, mem_ball_iff_norm] at hw
    rw [Dimension.cube_eq_ball, mem_ball_iff_norm] at hz
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff]
    have h1 := norm_sub_le (z + w - y) (z - y)
    rw [sub_sub_sub_cancel_right, add_sub_cancel_left] at h1
    rw [zpow_add_one₀ (by norm_num)] at hw
    rw [show l + 2 = l + 1 + 1 by ring, zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num)]
    have : (0 : ℝ) < 3 ^ l := by positivity
    linarith
  rw [← (measurePreserving_add_left volume z).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft z) f]
  exact lintegral_mono_set hsub

/-- The viscous increments in terms of the inviscid ones and of the selection supremum. -/
private theorem incAvg_continuousSolution_le (M : ABKModel d) [NeZero d] {m l : ℤ} (hl : l + 3 ≤ m) {ξ : Vec d}
    {ω : ℤ → ShellField d} (hu : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω)) {p : ℝ} (hp : 0 < p) :
    incAvg (continuousSolution M m ξ ω) p (m - 2) (l + 2) ≤ ENNReal.ofReal (2 ^ p) *
      (incAvg (inviscidSolution m ξ ω) p (m - 2) (l + 2) + (2 * ivlim_osc m ξ ω M.nu) ^ p) := by
  set S := ivlim_osc m ξ ω M.nu with hS
  have hd (x : Vec d) (hx : x ∈ cube (0 : Vec d) m) : ‖continuousSolution M m ξ ω x - inviscidSolution m ξ ω x‖ₑ ≤ S :=
    enorm_continuousSolution_sub_inviscid_le M hu (t := ⟨M.nu, M.nu_pos⟩) le_rfl (subset_closure hx)
  set u := continuousSolution M m ξ ω
  set v := inviscidSolution m ξ ω
  have h2 : ENNReal.ofReal (2 ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ z ∈ cube (0 : Vec d) (m - 2), ∀ w ∈ cube (0 : Vec d) (l + 2), ENNReal.ofReal (|u (z + w) - u z| ^ p) ≤
      ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (|v (z + w) - v z| ^ p) + (2 * S) ^ p) := by
    intro z hz w hw
    have h3 : (3 : ℝ) ^ (l + 2) ≤ 3 ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff] at hz hw
    have e1 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
      rw [show m = m - 2 + 2 by ring, zpow_add₀ (by norm_num), add_sub_cancel_right]; norm_num; ring
    have e2 : (3 : ℝ) ^ (m - 1) = 3 * 3 ^ (m - 2) := by
      rw [show m - 1 = m - 2 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    have hpos : (0 : ℝ) < 3 ^ (m - 2) := by positivity
    have hz' : z ∈ cube (0 : Vec d) m := by
      rw [Dimension.cube_eq_ball, mem_ball_zero_iff]; linarith
    have hzw : z + w ∈ cube (0 : Vec d) m := by
      rw [Dimension.cube_eq_ball, mem_ball_zero_iff]
      have := norm_add_le z w
      linarith
    have h := ofReal_abs_sub_rpow_le (u (z + w) - u z) 0 (v (z + w) - v z) hp
    rw [sub_zero, zero_sub, abs_neg, add_comm (ENNReal.ofReal _)] at h
    refine h.trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.enorm_eq_ofReal_abs, sub_sub_sub_comm, two_mul]
    exact ENNReal.rpow_le_rpow ((enorm_sub_le).trans (add_le_add (hd _ hzw) (hd _ hz'))) hp.le
  have hk0 (k : ℤ) : (volume (cube (0 : Vec d) k))⁻¹ * volume (cube (0 : Vec d) k) = 1 :=
    ENNReal.inv_mul_cancel (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  have hi (k : ℤ) : (volume (cube (0 : Vec d) k))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne'
  have havg (k : ℤ) (F G : Vec d → ℝ≥0∞) (h : ∀ x ∈ cube (0 : Vec d) k, F x ≤ ENNReal.ofReal (2 ^ p) * (G x + (2 * S) ^ p)) :
      (volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ x in cube 0 k, F x ≤ ENNReal.ofReal (2 ^ p) *
        ((volume (cube (0 : Vec d) k))⁻¹ * (∫⁻ x in cube 0 k, G x) + (2 * S) ^ p) := by
    refine (mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_cube _ _) h)).trans_eq ?_
    rw [lintegral_const_mul' _ _ h2, lintegral_add_right _ measurable_const, setLIntegral_const, mul_left_comm,
      mul_add, mul_comm ((2 * S) ^ p), ← mul_assoc _ _ ((2 * S) ^ p), hk0, one_mul]
  refine (havg _ _ _ fun z hz ↦ havg _ _ _ (hpt z hz))

/-- The weights of the average over the cells have the sum one. -/
theorem inv_ncard_mul_card {l k : ℤ} (h : l ≤ k) :
    ((cellIndex d l k).ncard : ℝ≥0∞)⁻¹ * ((finite_cellIndex d l k).toFinset.card : ℝ≥0∞) = 1 := by
  rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d l k)]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Increments.ncard_cellIndex_ne_zero h)) (ENNReal.natCast_ne_top _)

/-- **One sample.** The moment of the increment of the path up to the time `t`, averaged over the starting points in
`□_{m-2}`, when the particles started in the cells `y + □_l`, `y ∉ Y`, leave `y + □_{l+1}` before `t` with probability at
most `ε`. -/
theorem startAverage_increment_le (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m l : ℤ}
    (hl : l + 3 ≤ m) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    (hu : haveI : NeZero d := ⟨by omega⟩; IsInviscidLimit m ξ ω (inviscidSolution m ξ ω)) {p : ℝ} (hp : 0 < p)
    {t : ℝ≥0} {ε : ℝ≥0∞} (e : (Fin d → ℤ) → ℝ≥0∞)
    (hexit : ∀ y ∈ cellIndex d l (m - 2), ∀ x ∈ cube (latticePt l y) l,
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube (latticePt l y) (l + 1)) w ≤ t} ≤ ε + e y) :
    haveI : NeZero d := ⟨by omega⟩
    startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) (cube 0 (m - 2)) (fun w ↦
        ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w| ^ p)) ≤
      ENNReal.ofReal (2 ^ p) * 2 * 9 ^ d * ENNReal.ofReal (2 ^ p) *
          (incAvg (inviscidSolution m ξ ω) p (m - 2) (l + 2) + (2 * ivlim_osc m ξ ω M.nu) ^ p) +
        ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ m) ^ p) *
          (ε + ((cellIndex d l (m - 2)).ncard : ℝ≥0∞)⁻¹ * ∑ y ∈ (finite_cellIndex d l (m - 2)).toFinset, e y) := by
  have : NeZero d := ⟨by omega⟩
  set u := continuousSolution M m ξ ω with hud
  set B : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ m) ^ p) with hB
  set c : ℝ≥0∞ := ENNReal.ofReal (2 ^ p) * 2 with hc
  have hct : c ≠ ⊤ := by finiteness
  set I := (finite_cellIndex d l (m - 2)).toFinset with hI
  set K : ℝ≥0∞ := ((cellIndex d l (m - 2)).ncard : ℝ≥0∞) with hK
  have hK1 : K⁻¹ * (I.card : ℝ≥0∞) = 1 := inv_ncard_mul_card (by omega)
  set g : Vec d → ℝ≥0∞ := fun z ↦ (volume (cube (0 : Vec d) (l + 2)))⁻¹ *
    ∫⁻ w in cube 0 (l + 2), ENNReal.ofReal (|u (z + w) - u z| ^ p) with hg
  have hv : volume (cube (0 : Vec d) (l + 2)) = 9 ^ d * volume (cube (0 : Vec d) l) := by
    rw [show l + 2 = l + 1 + 1 by ring, Increments.volume_cube_succ _ 0, Increments.volume_cube_succ _ 0, ← mul_assoc,
      ← mul_pow]
    norm_num
  have h9 : (9 : ℝ≥0∞) ^ d ≠ 0 := by positivity
  have h9' : (9 : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  have hcell : ∀ y ∈ I, (volume (cube (latticePt l y) l))⁻¹ * ∫⁻ x in cube (latticePt l y) l,
      ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) u t w| ^ p)
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure ≤
      c * 9 ^ d * ((volume (cube (latticePt l y) l))⁻¹ * ∫⁻ z in cube (latticePt l y) l, g z) + (ε + e y) * B := by
    intro y hy
    have hy' := (finite_cellIndex d l (m - 2)).mem_toFinset.1 hy
    set P := cube (latticePt l y) l with hP
    have hP0 : volume P ≠ 0 := (volume_cube_pos _ _).ne'
    have hPt : volume P ≠ ⊤ := (volume_cube_lt_top _ _).ne
    have h1 := lintegral_cell_increment_le M hd hγ hω hξ
      (PathMoments.ljlowA_cube_succ_subset (by omega : l + 2 ≤ m) hy') hp (hexit y hy')
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [mul_add, mul_comm _ (volume P), ← mul_assoc _ (volume P), ENNReal.inv_mul_cancel hP0 hPt, one_mul]
    refine add_le_add ?_ le_rfl
    have h2 : (volume P)⁻¹ * ∫⁻ z in P, ∫⁻ x in cube (latticePt l y) (l + 1), ENNReal.ofReal (|u x - u z| ^ p) ≤
        9 ^ d * ∫⁻ z in P, g z := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hP0), ← lintegral_const_mul' _ _ h9']
      refine setLIntegral_mono' (measurableSet_cube _ _) fun z hz ↦ ?_
      rw [hg, hv, ENNReal.mul_inv (.inl h9) (.inl h9'), ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel h9 h9',
        one_mul, hP, Increments.volume_cube_eq _ 0]
      exact mul_le_mul' le_rfl (setLIntegral_cube_le hz fun x ↦ ENNReal.ofReal (|u x - u z| ^ p))
    calc _ ≤ (volume P)⁻¹ * (c * (9 ^ d * ∫⁻ z in P, g z)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
      _ = _ := by ring
  rw [startAverage, avg_eq (by omega : l ≤ m - 2)]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum hcell)).trans ?_
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm, ← avg_eq (by omega : l ≤ m - 2) g]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [mul_assoc (c * 9 ^ d)]
    exact mul_le_mul' le_rfl (incAvg_continuousSolution_le M hl hu hp)
  · rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_add, ← mul_assoc,
      hK1, one_mul, mul_comm]

end ScalarMultifractal.Paths.Rate
