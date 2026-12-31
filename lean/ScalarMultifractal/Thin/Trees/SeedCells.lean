module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Cells.Cover

/-! # The candidate seeds of a cell (Lemma 9.9, Step 1)

Source: `sections/09-thin.tex:104-106`. In a cell `A = 3^l a + □_l` the candidate seeds are the cells of
scale `l - b - 4` with the centres `x_A ± 3^{l-1} e₁`; the windows of scale `l - 2` around these centres
lie in `A`. The window of the candidate farther from a point `z` of `closure A` is at distance at least
`√d 3^{l-Δ+2}` from the points at distance at most `3^{l-Δ}` from `z`, for `Δ` large. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ} [NeZero d]

/-- The index of the seed of scale `l - b - 4` with the centre `x_A + σ 3^{l-1} e₁`. -/
@[expose] def seedIndex (b : ℕ) (a : Fin d → ℤ) (σ : ℤ) : Fin d → ℤ :=
  fun i ↦ 3 ^ (b + 4) * a i + if i = 0 then σ * 3 ^ (b + 3) else 0

/-- The sign of the candidate seed farther from `z`. -/
@[expose] noncomputable def seedSign (l : ℤ) (a : Fin d → ℤ) (z : Vec d) : ℤ :=
  open Classical in if z 0 ≤ latticePt l a 0 then 1 else -1

omit [NeZero d] in
private theorem latticePt_apply (n : ℤ) (y : Fin d → ℤ) (i : Fin d) :
    latticePt n y i = 3 ^ n * (y i : ℝ) := by
  simp [latticePt]

theorem latticePt_seedIndex (b : ℕ) (l : ℤ) (a : Fin d → ℤ) (σ : ℤ) (i : Fin d) :
    latticePt (l - b - 4) (seedIndex b a σ) i =
      latticePt l a i + if i = 0 then (σ : ℝ) * 3 ^ (l - 1) else 0 := by
  have h1 : (3 : ℝ) ^ (l - b - 4) * 3 ^ (b + 4) = 3 ^ l := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have h2 : (3 : ℝ) ^ (l - b - 4) * 3 ^ (b + 3) = 3 ^ (l - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [latticePt_apply, latticePt_apply, seedIndex]
  split_ifs
  · push_cast
    linear_combination (a i : ℝ) * h1 + (σ : ℝ) * h2
  · push_cast
    linear_combination (a i : ℝ) * h1

/-- The window of scale `l - 2` around a candidate seed lies in the cell. -/
theorem closure_seed_window_subset (b : ℕ) (l : ℤ) (a : Fin d → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    closure (cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - 2)) ⊆ cube (latticePt l a) l := by
  have h3 : (0 : ℝ) < 3 ^ l := by positivity
  have e₁ : (3 : ℝ) ^ (l - 1) = 3 ^ l / 3 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have e₂ : (3 : ℝ) ^ (l - 2) = 3 ^ l / 9 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hσ' : |(σ : ℝ)| = 1 := by obtain rfl | rfl := hσ <;> simp
  intro p hp
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hp
  rw [mem_cube_iff_norm_sub_lt]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ (3 : ℝ) ^ l * (7 / 18) by positivity)).2
    fun i ↦ ?_) (by linarith)
  have h1 := (norm_le_pi_norm _ i).trans hp
  rw [Pi.sub_apply, latticePt_seedIndex, Real.norm_eq_abs, e₂] at h1
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h2 : |if i = 0 then (σ : ℝ) * 3 ^ (l - 1) else 0| ≤ 3 ^ l / 3 := by
    split_ifs
    · rw [abs_mul, hσ', one_mul, abs_of_pos (by positivity), e₁]
    · rw [abs_zero]; positivity
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith only [h4.1, h5.1], by linarith only [h4.2, h5.2]⟩

/-- **The separation of the chosen seed from the points near `z`.** -/
theorem seed_window_separated {b Δ : ℕ} (hΔ : 1 + 9 * √d ≤ 5 / 18 * 3 ^ Δ) {l : ℤ} {a : Fin d → ℤ}
    {z x x' : Vec d} (hx : x ∈ Metric.closedBall z ((3 : ℝ) ^ (l - Δ)))
    (hx' : x' ∈ closure (cube (latticePt (l - b - 4) (seedIndex b a (seedSign l a z))) (l - 2))) :
    √d * (3 : ℝ) ^ (l - Δ + 2) ≤ vecNorm (x - x') := by
  have h3 : (0 : ℝ) < 3 ^ (l - Δ) := by positivity
  have e₀ : (3 : ℝ) ^ l = 3 ^ (l - Δ) * 3 ^ Δ := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have e₁ : (3 : ℝ) ^ (l - 1) = 3 ^ l / 3 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have e₂ : (3 : ℝ) ^ (l - 2) = 3 ^ l / 9 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have e₃ : (3 : ℝ) ^ (l - Δ + 2) = 3 ^ (l - Δ) * 9 := by rw [zpow_add₀ (by norm_num)]; norm_num
  have key := mul_le_mul_of_nonneg_left hΔ h3.le
  refine le_trans ?_ (compare_abs_le_vecNorm (x - x') 0)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hx'
  have h1 := abs_le.1 ((norm_le_pi_norm _ (0 : Fin d)).trans hx)
  have h2 := (norm_le_pi_norm _ (0 : Fin d)).trans hx'
  rw [Pi.sub_apply, latticePt_seedIndex, Real.norm_eq_abs, e₂, ite_eq_left rfl, e₁] at h2
  have h2 := abs_le.1 h2
  rw [Pi.sub_apply] at h1 ⊢
  rw [e₃]
  unfold seedSign at h2
  split_ifs at h2 with h
  · push_cast at h2
    refine le_trans ?_ (neg_le_abs _)
    linarith only [h1.2, h2.1, h, key, e₀]
  · push_cast at h2
    refine le_trans ?_ (le_abs_self _)
    linarith only [h1.1, h2.2, h, key, e₀]

end ScalarMultifractal.Thin.Trees
