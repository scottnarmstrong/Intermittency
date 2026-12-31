module

public import SpontaneousStochasticity.Blocks.Fields
import Algsuperdiff.Assumptions.ShellField.J2Observable
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Derivative gauges on windows covered by fine cubes -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

private theorem localBlock_range_bddAbove_onCube {d : ℕ} (f : Vec d → ℝ)
    (hf : Continuous f) (z : Vec d) (r : ℝ) (hr : 0 < r) :
    BddAbove (Set.range fun x : openCube z r => f x.1) := by
  have hc : IsCompact (closure (openCube z r)) := by
    rw [Classical.closure_openCube_eq_supClosedBall _ hr]
    exact isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans (hC x.1 (subset_closure x.2))

private theorem localBlock_nonempty_cube {d : ℕ} (z : Vec d) (r : ℝ) (hr : 0 < r) :
    Nonempty (openCube z r) := by
  have hz : z ∈ openCube z r := by
    rw [Classical.openCube_eq_supBall z hr]
    exact Metric.mem_ball_self (half_pos hr)
  exact ⟨⟨z, hz⟩⟩

/-- A fine covering bounds both derivatives on the target window with
the two exact ratios of side lengths. This also applies when the fine
centers lie on the neighboring coarser lattice of line 456. -/
theorem localBlock_coverDerivativeSize {d : ℕ} (f : Vec d → Mat d)
    (hf : ContDiff ℝ 2 f) (j r : ℤ) (z : Vec d) (S : Finset (Vec d))
    {M : ℝ} (hM : ∀ y ∈ S, Blocks.blockDerivativeSize j y f ≤ M)
    (hcover : ∀ x ∈ openCube z ((3 : ℝ) ^ r), ∃ y ∈ S, x ∈ openCube y ((3 : ℝ) ^ j)) :
    Blocks.blockDerivativeSize r z f ≤
      ((3 : ℝ) ^ (r - j) + (3 : ℝ) ^ (2 * (r - j))) * M := by
  let a := (3 : ℝ) ^ j
  let b := (3 : ℝ) ^ r
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (fderiv ℝ f x)
  let G (x : Vec d) := ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hF : Continuous F :=
    ShellField.matrixDerivativeNorm_continuous.comp (hf.continuous_fderiv (by norm_num))
  have hG : Continuous G :=
    ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hpt (x : Vec d) (hx : x ∈ openCube z b) : F x ≤ M / a ∧ G x ≤ M / a ^ 2 := by
    obtain ⟨y, hy, hx'⟩ := hcover x hx
    let V := openCube y a
    have hV : Nonempty V := localBlock_nonempty_cube y a ha
    have hF' := localBlock_range_bddAbove_onCube F hF y a ha
    have hG' := localBlock_range_bddAbove_onCube G hG y a ha
    have hFy : F x ≤ ⨆ w : V, F w.1 :=
      le_ciSup hF' ⟨x, hx'⟩
    have hGy : G x ≤ ⨆ w : V, G w.1 :=
      le_ciSup hG' ⟨x, hx'⟩
    have hF₀ : 0 ≤ ⨆ w : V, F w.1 :=
      (ShellField.matrixDerivativeNorm_nonneg _).trans hFy
    have hG₀ : 0 ≤ ⨆ w : V, G w.1 :=
      (ShellField.matrixSecondDerivativeNorm_nonneg _).trans hGy
    have hh := hM y hy
    change a * (⨆ w : V, F w.1) + (3 : ℝ) ^ (2 * j) * (⨆ w : V, G w.1) ≤ M at hh
    rw [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← pow_two] at hh
    constructor
    · apply (le_div_iff₀ ha).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hFy ha.le).trans (le_trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hG₀)) hh)
    · apply (le_div_iff₀ (sq_pos_of_pos ha)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hGy (sq_nonneg _)).trans (le_trans
        (le_add_of_nonneg_left (mul_nonneg ha.le hF₀)) hh)
  have hQ : Nonempty (openCube z b) := localBlock_nonempty_cube z b hb
  have hsF : (⨆ x : openCube z b, F x.1) ≤ M / a := ciSup_le fun x => (hpt x x.2).1
  have hsG : (⨆ x : openCube z b, G x.1) ≤ M / a ^ 2 := ciSup_le fun x => (hpt x x.2).2
  change b * (⨆ x : openCube z b, F x.1) + (3 : ℝ) ^ (2 * r) *
    (⨆ x : openCube z b, G x.1) ≤ _
  rw [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← pow_two]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsF hb.le)
    (mul_le_mul_of_nonneg_left hsG (sq_nonneg _))).trans_eq ?_
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), two_mul,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    ← pow_two]
  change b * (M / a) + b ^ 2 * (M / a ^ 2) = (b / a + (b / a) ^ 2) * M
  field_simp

end SpontaneousStochasticity.LocalBlock
