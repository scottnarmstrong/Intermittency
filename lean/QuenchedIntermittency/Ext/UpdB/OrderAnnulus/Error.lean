module

public import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Block.Defect12.Indicator

/-!
# Transfer of the homogenization error for annulus decoupling

This supplies the local error bounds in Step 7 of the proof of Theorem 3.19
(`sections/12-order.tex:414`).
-/

public section

open Homogenization AnomalousScaling
open Algsuperdiff.Section4.Provider.ExcessDecay (offGridStabilityConst)

namespace QuenchedIntermittency

/-- Error bounds transfer from the outer cube to each nearby cube used in the
annulus comparisons, with a constant uniform in the centre and scales. -/
theorem qordAnnulus_local_error (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x y : Vec d) (i r : ℤ),
      i - 3 ≤ r → r ≤ i + 3 → ‖y - x‖ ≤ (60 / 27 : ℝ) * (3 : ℝ) ^ i →
      ∀ (a : CoeffField d), IsUniformlyElliptic (cube x (i + 4)) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 1 / 64 ≤ s →
      homogErrorS s 1 y r a σ ≤ K * homogErrorS (1 / 128) 1 x (i + 4) a σ := by
  let A := Real.sqrt (offGridStabilityConst d (1 / 64) (1 / 128))
  let B := (3 : ℝ) ^ (7 / 128 : ℝ)
  refine ⟨max 1 (A * B), le_max_left .., ?_⟩
  intro x y i r hlo hhi hdist a ha σ hσ s hs
  have hsub : cube y r ⊆ cube x (i + 4) := by
    rw [Block.blk_cube_eq_ball, Block.blk_cube_eq_ball]
    apply Metric.ball_subset_ball'
    rw [dist_eq_norm, zpow_add₀ three_ne_zero]
    have hr := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hhi
    rw [zpow_add₀ three_ne_zero] at hr
    norm_num at hr ⊢
    linarith only [hr, hdist, zpow_pos (three_pos : (0 : ℝ) < 3) i]
  have htransfer := compare_homogErrorS_offGrid (w := y - x) ha hσ
    (by norm_num : (0 : ℝ) < 1 / 128)
    (by norm_num : (1 / 128 : ℝ) < 1 / 64) (by norm_num)
    (by omega : r ≤ i + 4) (by simpa only [add_sub_cancel] using hsub)
  rw [add_sub_cancel] at htransfer
  have hscale : (3 : ℝ) ^ ((1 / 128 : ℝ) * (((i + 4 : ℤ) : ℝ) - r)) ≤ B := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [show (i : ℝ) - 3 ≤ (r : ℝ) by exact_mod_cast hlo]
  have herr := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 128) 1 x (i + 4) a σ
  calc
    homogErrorS s 1 y r a σ ≤ homogErrorS (1 / 64) 1 y r a σ :=
      homogErrorS_antitone (by norm_num) hs 1 y r a σ
    _ ≤ A * ((3 : ℝ) ^ ((1 / 128 : ℝ) * (((i + 4 : ℤ) : ℝ) - r)) *
        homogErrorS (1 / 128) 1 x (i + 4) a σ) := htransfer
    _ ≤ A * (B * homogErrorS (1 / 128) 1 x (i + 4) a σ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale herr) (Real.sqrt_nonneg _)
    _ ≤ max 1 (A * B) * homogErrorS (1 / 128) 1 x (i + 4) a σ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) herr

end QuenchedIntermittency
