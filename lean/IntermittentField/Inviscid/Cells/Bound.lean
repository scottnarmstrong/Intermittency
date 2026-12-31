module

public import IntermittentField.Inviscid.Cells.Diff
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Inviscid.PreA.Affine
import AnomalousScaling.Prelim.Shared.OrthogonalHaar

/-!
# Deterministic bounds on the inviscid cell matrices (07:307)

The maximum principle `‖u^ν_0[ξ]‖_{L^∞(□_0)} ≤ ½√d|ξ|` passes to the limit: `|u⁰_0[ξ]| ≤ ½√d|ξ|` on `□̄_0`. By the face
formula the entries of `𝔹^{(0,0)}_Q`, `Q = c + □_n ⊆ □_0`, are at most `3^{-n}√d`, and so is every `|𝔹^T e'|` up to
the factor `d²`. Hence the structure function is finite.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The maximum principle for the inviscid solution at `m = 0`. -/
theorem ivcells_sup_le {ω : ℤ → ShellField d} {ξ : Vec d}
    (hu : IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) :
    ∀ x ∈ closure (cube (0 : Vec d) 0), |inviscidSolution 0 ξ ω x| ≤ 1 / 2 * Real.sqrt d * vecNorm ξ := by
  have hB0 : 0 ≤ 1 / 2 * Real.sqrt d * vecNorm ξ := mul_nonneg (by positivity) (vecNorm_nonneg _)
  obtain ⟨huc, -, h3⟩ := ivlim_isInviscidLimit_iff.1 hu
  have := ivlim_neBot
  refine ivlim_abs_le_of_linf huc.continuousOn hB0 ?_
  have hb := h3.add (tendsto_const_nhds (x := ENNReal.ofReal (1 / 2 * Real.sqrt d * vecNorm ξ)))
  rw [zero_add] at hb
  refine ge_of_tendsto hb (Eventually.of_forall fun ν ↦ ?_)
  have hm : MemLp (ivlim_sol 0 ξ ω ν) ⊤ (volume.restrict (cube (0 : Vec d) 0)) ∧
      lpNorm (ivlim_sol 0 ξ ω ν) ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 / 2 * Real.sqrt d * vecNorm ξ :=
    ivpre_maxPrinciple ν ω ξ
  have h1 : eLpNorm (ivlim_sol 0 ξ ω ν) ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤
      ENNReal.ofReal (1 / 2 * Real.sqrt d * vecNorm ξ) := by
    rw [← ofReal_lpNorm hm.1]
    exact ENNReal.ofReal_le_ofReal hm.2
  calc eLpNorm (inviscidSolution 0 ξ ω) ⊤ (volume.restrict (cube (0 : Vec d) 0))
      = eLpNorm (fun x ↦ ivlim_sol 0 ξ ω ν x - (ivlim_sol 0 ξ ω ν x - inviscidSolution 0 ξ ω x)) ⊤
        (volume.restrict (cube (0 : Vec d) 0)) := by
        congr 1; funext x; ring
    _ ≤ eLpNorm (ivlim_sol 0 ξ ω ν) ⊤ (volume.restrict (cube (0 : Vec d) 0)) +
        eLpNorm (fun x ↦ ivlim_sol 0 ξ ω ν x - inviscidSolution 0 ξ ω x) ⊤
          (volume.restrict (cube (0 : Vec d) 0)) := eLpNorm_sub_le le_top
    _ ≤ ENNReal.ofReal (1 / 2 * Real.sqrt d * vecNorm ξ) +
        eLpNorm (fun x ↦ ivlim_sol 0 ξ ω ν x - inviscidSolution 0 ξ ω x) ⊤
          (volume.restrict (cube (0 : Vec d) 0)) := add_le_add_left h1 _
    _ = _ := add_comm _ _

omit [NeZero d] in
/-- A pointwise bound `C ≥ 0` bounds the average over a (possibly infinite or empty) index set. -/
theorem ivcells_cellAvg_le {s : Set (Fin d → ℤ)} {f : s → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, f y ≤ C) :
    cellAvg s f ≤ C := by
  unfold cellAvg
  by_cases hfin : Finite s
  · have := Fintype.ofFinite s
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Fintype.card s) with h0 | h0
    · simp [h0, hC]
    · rw [div_le_iff₀ (by exact_mod_cast h0)]
      calc ∑ y, f y ≤ ∑ _y : s, C := Finset.sum_le_sum fun y _ ↦ hf y
        _ = _ := by simp [mul_comm]
  · have : Infinite s := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero]
    exact hC

/-- The entries of `𝔹^{(0,0)}_Q`, `Q ⊆ □_0`, are at most `3^{-n}√d`. -/
theorem ivcells_entry_bound {ω : ℤ → ShellField d}
    (hinv : ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) {c : Vec d} {n : ℤ}
    (hQ : cube c n ⊆ cube 0 0) (i k : Fin d) :
    |inviscidCellMatrix 0 c n ω i k| ≤ ((3 : ℝ) ^ n)⁻¹ * Real.sqrt d := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hmem := ivcells_update_mem_closure hQ i
  have hn1 : vecNorm (Pi.single k 1 : Vec d) = 1 := by
    unfold vecNorm
    exact (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) k (1 : ℝ)).trans (by simp)
  have hs := ivcells_sup_le (hinv (Pi.single k 1))
  simp only [inviscidCellMatrix, Matrix.of_apply]
  rw [abs_mul, abs_inv, abs_of_pos h3]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h3.le)
  refine ivcells_abs_volumeAverage_le (cube_isDomain c n).2.1 (by positivity) fun x hx ↦ ?_
  have h1 := hs _ (hmem x hx _ ⟨by linarith, le_rfl⟩)
  have h2 := hs _ (hmem x hx _ ⟨le_rfl, by linarith⟩)
  rw [hn1] at h1 h2
  refine (abs_sub _ _).trans ?_
  linarith

/-- `|(𝔹^{(0,0)}_Q)^T e'| ≤ d² 3^{-n}√d` for a unit vector `e'`. -/
theorem ivcells_vec_bound {ω : ℤ → ShellField d}
    (hinv : ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω)) {c : Vec d} {n : ℤ}
    (hQ : cube c n ⊆ cube 0 0) {e' : Vec d} (he : vecNorm e' = 1) :
    vecNorm (matVecMul (matTranspose (inviscidCellMatrix 0 c n ω)) e') ≤
      d * d * (((3 : ℝ) ^ n)⁻¹ * Real.sqrt d) := by
  have h1 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (inviscidCellMatrix 0 c n ω)) e'
  rw [he, mul_one] at h1
  refine h1.trans ((matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_))
  calc ∑ i, ∑ j, |matTranspose (inviscidCellMatrix 0 c n ω) i j|
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((3 : ℝ) ^ n)⁻¹ * Real.sqrt d :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ivcells_entry_bound hinv hQ j i
    _ = _ := by simp [Finset.sum_const, mul_assoc]

end IntermittentField
