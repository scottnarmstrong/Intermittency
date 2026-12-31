module

public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Interior cube geometry

In Step 1 of Theorem 3.1, the interior region leaves a full cell side
between its points and the frontier of the parent cube. -/

public section

open Homogenization AnomalousScaling AnomalousScaling.Block

namespace QuenchedIntermittency

/-- A cube centred in the retained interior lies, with its closure, inside
the parent whenever its side is at most that of the cells defining the interior. -/
theorem qilowC_closure_cube_subset_of_mem_interior {d : ℕ} {U : Set (Vec d)}
    (hU : U ≠ Set.univ) {s r : ℤ} (hrs : r ≤ s) {x : Vec d}
    (hx : x ∈ lowInteriorRegion U s) : closure (cube x r) ⊆ U := by
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hc, hd, hxz⟩ := Set.mem_iUnion₂.1 hz
  have side (y : Vec d) (hy : y ∈ U)
      (h : ∀ w ∈ frontier U, (3 : ℝ) ^ s ≤ dist y w) :
      (3 : ℝ) ^ s ≤ Metric.infDist y Uᶜ := by
    obtain ⟨w, hw, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hU
    rw [hdist]
    exact h w hw
  have hcentre := TwoLevel.twoRem_centre_mem_cube (latticePt s z) s
  have hsz := side _ hc (hd _ hcentre)
  have hxU : x ∈ U := by
    apply Metric.ball_infDist_compl_subset
    rw [blk_cube_eq_ball, Metric.mem_ball] at hxz
    exact hxz.trans_le ((half_le_self (zpow_nonneg (by norm_num) _)).trans hsz)
  have hsx := side x hxU (hd x hxz)
  rw [blk_cube_eq_ball]
  refine (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans ?_
  intro y hy
  apply Metric.ball_infDist_compl_subset
  have hpow : (3 : ℝ) ^ r ≤ 3 ^ s := zpow_le_zpow_right₀ (by norm_num) hrs
  exact (Metric.mem_closedBall.1 hy).trans_lt
    (lt_of_lt_of_le ((div_le_div_of_nonneg_right hpow (by norm_num)).trans_lt
      (half_lt_self (zpow_pos (by norm_num) _))) hsx)

/-- The base indices of the retained interior of an aligned cube form a finite
set, and their spatial cubes lie inside the parent. -/
theorem qilowC_interior_base_cells {d : ℕ} [NeZero d] {L s m' : ℤ} (hLs : L ≤ s)
    (hsm : s ≤ m') (y : Fin d → ℤ) :
    let U := cube (latticePt m' y) m'
    let Ω₀ := lowInteriorRegion U s
    {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite ∧
      ∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U := by
  intro U Ω₀
  have hU : U ≠ Set.univ := by
    have hc : IsCompact (closure U) := (cube_isDomain (latticePt m' y) m').2.1.isCompact_closure
    intro he
    rw [he, closure_univ] at hc
    exact hc.ne_univ rfl
  have hsub z (hz : latticePt L z ∈ Ω₀) : cube (latticePt L z) L ⊆ U :=
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior hU hLs hz)
  refine ⟨(lowCellsOf_finite (hLs.trans hsm) y).subset ?_, hsub⟩
  exact fun z hz ↦ hsub z hz (TwoLevel.twoRem_centre_mem_cube _ _)

end QuenchedIntermittency
