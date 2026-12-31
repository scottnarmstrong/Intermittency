module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Variance.Main.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Moments.Scales.Near.Geometry
import QuenchedIntermittency.Moments.Second.PairGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The oscillations of one level

`sections/12-order.tex`, Step 8.1 (iii), (iv): the windows of scale `-s` with centres
`x_w ∈ 3 ^ (-s - 2) ℤ^d ∩ □_{-2}` are grouped by the point of `3 ^ (-s) ℤ^d` to which the centre is rounded.
At most `27 ^ d` windows have the same point, so the average over the windows of the moments of the
oscillation on the cubes `U_{*,w}` is a sum as in (e.ord1.osc), with the constant `27 ^ d`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The number of the cells of scale `n` of the partition of `□_l`. -/
theorem order_card_cells {n l : ℤ} (h : n ≤ l) [Fintype (cellIndex d n l)] :
    Fintype.card (cellIndex d n l) = 3 ^ (d * (l - n).toNat) := by
  rw [← TwoLevel.ncard_cellIndex_eq_pow h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The cubes `U_{*,w}` of the windows of scale at most `-(j_d + 10)` are contained in `□_0` and in the
ball of radius `1/4`. -/
theorem order_level_cubes {jd s : ℕ} (hs : jd + 10 ≤ s) (a : cellIndex d (-(s : ℤ) - 2) (-2))
    (z : Fin d → ℤ) (hz : ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) z‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2) :
    closure (cube (latticePt (-(s : ℤ)) z) (-(s : ℤ) + jd + 4)) ⊆ cube 0 0 ∧
      cube (latticePt (-(s : ℤ)) z) (-(s : ℤ) + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) := by
  have ha : latticePt (-(s : ℤ) - 2) a.1 ∈ cube (0 : Vec d) (-2) := ivcells_mem_cellIndex.mp a.2
  refine ⟨(Moments.qiscaleB_window_cubes (m := 0) (by omega) (by simpa using ha) hz).1, fun y hy ↦ ?_⟩
  have h₁ := mem_cube_iff_norm_sub_lt.mp ha
  have h₂ := mem_cube_iff_norm_sub_lt.mp hy
  rw [sub_zero] at h₁
  have h₃ : (3 : ℝ) ^ (-(s : ℤ)) ≤ 3 ^ (-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h₄ : (3 : ℝ) ^ (-(s : ℤ) + jd + 4) ≤ 3 ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h₅ : ‖y‖ ≤ ‖y - latticePt (-(s : ℤ)) z‖ + ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) z‖ +
      ‖latticePt (-(s : ℤ) - 2) a.1‖ := by
    rw [norm_sub_rev (latticePt (-(s : ℤ) - 2) a.1)]
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    congr 1
    abel
  rw [mem_ball_zero_iff]
  rw [show (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 by norm_num] at h₁
  rw [show (3 : ℝ) ^ (-10 : ℤ) = 1 / 59049 by norm_num] at h₃
  rw [show (3 : ℝ) ^ (-6 : ℤ) = 1 / 729 by norm_num] at h₄
  linarith only [h₁, h₂, h₃, h₄, h₅, hz]

/-- The cubes of the windows of scale at most `-(j_d + 10)` are contained in `□_0`. -/
theorem order_level_window {jd s : ℕ} (hs : jd + 10 ≤ s) (a : cellIndex d (-(s : ℤ) - 2) (-2)) :
    cube (latticePt (-(s : ℤ) - 2) a.1) (-(s : ℤ)) ⊆ cube 0 0 := by
  have ha := mem_cube_iff_norm_sub_lt.mp (ivcells_mem_cellIndex.mp a.2)
  intro y hy
  have hy := mem_cube_iff_norm_sub_lt.mp hy
  have h : (3 : ℝ) ^ (-(s : ℤ)) ≤ 3 ^ (-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine mem_cube_iff_norm_sub_lt.mpr ?_
  rw [sub_zero] at ha ⊢
  have h' := norm_add_le (y - latticePt (-(s : ℤ) - 2) a.1) (latticePt (-(s : ℤ) - 2) a.1)
  rw [sub_add_cancel] at h'
  rw [show (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 by norm_num] at ha
  rw [show (3 : ℝ) ^ (-10 : ℤ) = 1 / 59049 by norm_num] at h
  rw [zpow_zero]
  linarith only [ha, hy, h, h']

/-- **The average over the windows of a level.** The hypothesis `hO` is the bound of (e.ord1.osc) for the
cubes of scale `j_d + 4 - s` and the weights at most `27 ^ d 3 ^ (-s d)`. -/
theorem order_level_average [NeZero d] {μ : Measure (ℤ → ShellField d)} {jd s : ℕ} (hs : jd + 10 ≤ s) {v : ℝ}
    (ξ : Vec d)
    (hmeas : ∀ (c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 →
      AEMeasurable (fun ω ↦ cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω)) μ) {B : ℝ≥0∞}
    (hO : ∀ (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
      (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ (27 : ℝ) ^ d * (3 : ℝ) ^ (-(s * d : ℤ)) ∧
        cube (latticePt (-(s : ℤ)) m) (((jd + 4 : ℕ) : ℤ) - s) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
      ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
        (cube (latticePt (-(s : ℤ)) m) (((jd + 4 : ℕ) : ℤ) - s)) (((jd + 4 : ℕ) : ℤ) - s)
        (inviscidSolution 0 ξ ω) ^ v) ∂μ ≤ B)
    [Fintype (cellIndex d (-(s : ℤ) - 2) (-2))]
    (z : cellIndex d (-(s : ℤ) - 2) (-2) → Fin d → ℤ)
    (hz : ∀ a, ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) (z a)‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2) :
    (Fintype.card (cellIndex d (-(s : ℤ) - 2) (-2)) : ℝ≥0∞)⁻¹ * ∑ a, ∫⁻ ω, ENNReal.ofReal
      (cubeOscillation (cube (latticePt (-(s : ℤ)) (z a)) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
        (inviscidSolution 0 ξ ω) ^ v) ∂μ ≤ B := by
  classical
  let I := cellIndex d (-(s : ℤ) - 2) (-2)
  have hI : Nonempty I := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  have hidx : ((jd + 4 : ℕ) : ℤ) - (s : ℤ) = -(s : ℤ) + jd + 4 := by push_cast; ring
  have hcard : Fintype.card I = 3 ^ (d * s) := by
    rw [order_card_cells (by omega)]
    congr 2
    omega
  have hc : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let X (m : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
    cubeOscillation (cube (latticePt (-(s : ℤ)) m) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
      (inviscidSolution 0 ξ ω) ^ v
  have hX₀ (m ω) : 0 ≤ X m ω := Real.rpow_nonneg (exosc_cubeOscillation_nonneg ..) v
  let w (m : Fin d → ℤ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ((Finset.univ.filter fun a ↦ z a = m).card : ℝ)
  have hw (m : Fin d → ℤ) : w m ≤ (27 : ℝ) ^ d * (3 : ℝ) ^ (-(s * d : ℤ)) := by
    have h₁ : (Finset.univ.filter fun a : I ↦ z a = m).card ≤ 3 ^ (d * 3) := by
      refine le_trans (Finset.card_le_card fun a ha ↦ ?_)
        (qisecond_lattice_degree (S := cellIndex d (-(s : ℤ) - 2) (-2)) (-(s : ℤ) - 2) 3 ((3 : ℤ) ^ 2 • m))
      have ha' := (Finset.mem_filter.1 ha).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h := hz a
      have h₂ : latticePt (-(s : ℤ) - 2) ((3 : ℤ) ^ 2 • m) = latticePt (-(s : ℤ)) m := by
        have := crvar2_latticePt_smul (show -(s : ℤ) - 2 ≤ -(s : ℤ) by omega) m
        rwa [show (-(s : ℤ) - (-(s : ℤ) - 2)).toNat = 2 by omega] at this
      rw [ha'] at h
      rw [h₂, norm_sub_rev]
      refine h.trans_lt ?_
      rw [show -(s : ℤ) - 2 + ((3 : ℕ) : ℤ) = -(s : ℤ) + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]
      linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) (-(s : ℤ))]
    have h₂ : ((Finset.univ.filter fun a : I ↦ z a = m).card : ℝ) ≤ (27 : ℝ) ^ d := by
      refine (Nat.cast_le.2 h₁).trans_eq ?_
      rw [mul_comm, pow_mul]
      norm_num
    have h₃ : (Fintype.card I : ℝ)⁻¹ = (3 : ℝ) ^ (-(s * d : ℤ)) := by
      rw [hcard, zpow_neg, Nat.cast_pow, mul_comm d s]
      norm_cast
    calc w m ≤ (Fintype.card I : ℝ)⁻¹ * (27 : ℝ) ^ d := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.2 hc.le)
      _ = _ := by rw [h₃, mul_comm]
  have h := hO (Finset.univ.image z) w fun m hm ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hm
    rw [hidx]
    exact ⟨mul_nonneg (inv_nonneg.2 hc.le) (Nat.cast_nonneg _), hw _, (order_level_cubes hs a _ (hz a)).2⟩
  rw [hidx] at h
  refine le_trans (le_of_eq ?_) h
  have hsum (ω : ℤ → ShellField d) : ∑ m ∈ Finset.univ.image z, w m * X m ω =
      (Fintype.card I : ℝ)⁻¹ * ∑ a, X (z a) ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := Finset.univ.image z)
      (fun a _ ↦ Finset.mem_image_of_mem z (Finset.mem_univ a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const, nsmul_eq_mul]
    ring
  have hint : (∫⁻ ω, ENNReal.ofReal (∑ m ∈ Finset.univ.image z, w m * X m ω) ∂μ) =
      ∫⁻ ω, (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a, ENNReal.ofReal (X (z a) ω) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [hsum, ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hX₀ _ ω]
  refine Eq.trans ?_ hint.symm
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)),
    lintegral_finsetSum' _ fun a _ ↦ ((hmeas _ _ (subset_closure.trans
      (order_level_cubes hs a _ (hz a)).1)).pow_const v).ennreal_ofReal]

end QuenchedIntermittency
