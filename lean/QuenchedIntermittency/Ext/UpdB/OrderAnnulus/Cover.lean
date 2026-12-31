module

public import IntermittentField.Exponents.Replacement.Setup
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Block.Defect12.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interior patches for the annulus comparison

The patches in `sections/12-order.tex:418` cover the annulus up to a null
set. Their enlargements avoid the cube on which the coefficient changes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- Cover the annulus by cubes of scale `i-3`. Their concentric enlargements
of scale `i-1` stay inside the local comparison cube and off the changed cube. -/
theorem qordAnnulus_patch_cover {d : ℕ} (x : Vec d) (i : ℤ) :
    ∃ (y : Fin (3 ^ (d * 5)) → Vec d) (J : Finset (Fin (3 ^ (d * 5)))),
      (∀ j ∈ J, ‖y j - x‖ ≤ (60 / 27 : ℝ) * (3 : ℝ) ^ i ∧
        cube (y j) (i - 1) ⊆ cube x (i + 2) \ closure (cube x i)) ∧
      (∀ᵐ p ∂volume.restrict (exreplAnnulus x i), ∃ j ∈ J, p ∈ cube (y j) (i - 3)) := by
  classical
  have hdepth : (i + 2 - (i - 3)).toNat = 5 := by omega
  have hcover := Root.exists_countA_cube_cover x (i + 2) (i - 3)
  rw [hdepth] at hcover
  obtain ⟨y, hy⟩ := hcover
  let J := Finset.univ.filter fun j ↦ (exreplAnnulus x i ∩ closure (cube (y j) (i - 3))).Nonempty
  have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hsmall : (3 : ℝ) ^ (i - 3) = (3 : ℝ) ^ i / 27 := by
    rw [zpow_sub₀ three_ne_zero]
    norm_num
  have hlarge : (3 : ℝ) ^ (i - 1) = (3 : ℝ) ^ i / 3 := by
    rw [zpow_sub₀ three_ne_zero, zpow_one]
  have houter : (3 : ℝ) ^ (i + 2) = (3 : ℝ) ^ i * 9 := by
    rw [zpow_add₀ three_ne_zero]
    norm_num
  have hclosure (z : Vec d) (l : ℤ) :
      closure (cube z l) ⊆ Metric.closedBall z ((3 : ℝ) ^ l / 2) := by
    rw [Block.blk_cube_eq_ball]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨y, J, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, hpA, hpB⟩ := (Finset.mem_filter.mp hj).2
    have hpdist := hclosure _ _ hpB
    rw [Metric.mem_closedBall, dist_eq_norm, hsmall] at hpdist
    obtain ⟨hpmin, hpmax⟩ : 9 / 10 * (3 : ℝ) ^ i < ‖p - x‖ ∧
        ‖p - x‖ < 21 / 10 * (3 : ℝ) ^ i := hpA
    have hup := norm_sub_le_norm_sub_add_norm_sub (y j) p x
    rw [norm_sub_rev (y j) p] at hup
    have hlo := norm_sub_le_norm_sub_add_norm_sub p (y j) x
    refine ⟨by linarith only [hup, hpdist, hpmax, h3], ?_⟩
    intro q hq
    rw [mem_cube_iff_norm_sub_lt, hlarge] at hq
    refine ⟨?_, ?_⟩
    · rw [mem_cube_iff_norm_sub_lt, houter]
      have h := norm_sub_le_norm_sub_add_norm_sub q (y j) x
      linarith only [h, hup, hpdist, hpmax, hq, h3]
    · intro hmem
      have hmem' := hclosure _ _ hmem
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem'
      have h := norm_sub_le_norm_sub_add_norm_sub (y j) q x
      rw [norm_sub_rev (y j) q] at h
      linarith only [h, hlo, hpdist, hpmin, hq, hmem', h3]
  · have hsphere : ∀ᵐ p : Vec d ∂volume, ∀ j, p ∉
        Metric.sphere (y j) ((3 : ℝ) ^ (i - 3) / 2) := by
      apply ae_all_iff.mpr
      intro j
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere_of_ne_zero volume (y j) (by positivity :
          (3 : ℝ) ^ (i - 3) / 2 ≠ 0)
    filter_upwards [ae_restrict_mem (isOpen_exreplAnnulus x i).measurableSet,
        ae_restrict_of_ae hsphere] with p hp hpSphere
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hy (exreplAnnulus_subset x i hp))
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp, hj⟩⟩, ?_⟩
    rw [Block.blk_cube_eq_ball, Metric.mem_ball]
    exact lt_of_le_of_ne (hclosure _ _ hj) (fun h ↦ hpSphere j h)

end QuenchedIntermittency
