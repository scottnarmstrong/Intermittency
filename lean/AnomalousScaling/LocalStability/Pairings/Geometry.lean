module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.LocalStability.Whitney.Packing
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# Geometry of the Whitney cubes inside the child

AZ `sections/12-local-stability.tex:301-305`: the cubes `81Q` of the patch of the grandchild
`W' = z' + □_{L'}` lie in the child `W = z + □_L`; and the bounded overlap of the dilates of the
Whitney cubes (`12:71`), as used in Step 2 of Lemma `l.loc.pairings` (`12:286`).
-/

public section

open MeasureTheory Homogenization Metric
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

theorem pairings_dilatedCube_eq_ball (a : ℝ) (Q : TriadicCube d) :
    dilatedCube a Q = ball (cubeCenter Q) (a * (3 : ℝ) ^ Q.scale / 2) := by
  rw [dilatedCube, cubeRadius, cubeScaleFactor]
  ring_nf

/-- `81Q ⊆ W` for the Whitney cubes of the patch of `W' = z' + □_{L'}`. -/
theorem pairings_cube_subset_child [NeZero d] {z z' : Vec d} {L L' : ℤ}
    (hz : z' ∈ cube z (L - 2)) (hL : farOffset d + 3 ≤ L - L') {Q : TriadicCube d}
    (hQ : Q ∈ whitneyCubes (cube z' L') L') :
    cube (cubeCenter Q) (Q.scale + 4) ⊆ cube z L := by
  have hcube : cube z' L' = translateSet z' (openCubeSet (originCube d L')) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  have hball : ∀ (x : Vec d) (k : ℤ), cube x k = ball x ((3 : ℝ) ^ k / 2) := fun x k ↦
    TwoLevel.azDipole_cube_eq_ball x k
  have hcQ : cubeCenter Q ∈ patch (cube z' L') L' := by
    refine (whitney_partition_b hQ).2.2.2.2 ?_
    rw [pairings_dilatedCube_eq_ball]
    exact mem_ball_self (by positivity)
  have hcz : dist (cubeCenter Q) z' < (1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L' := by
    have h := patch_subset_grandchild_ball z' L' (hcube ▸ hcQ)
    exact mem_ball.1 h
  have hzz : dist z' z < (3 : ℝ) ^ (L - 2) / 2 := mem_ball.1 (hball z (L - 2) ▸ hz)
  have hsd : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast NeZero.one_le
  have h9 : (3 : ℝ) ^ (9 : ℤ) * Real.sqrt d * (3 : ℝ) ^ L' ≤ (3 : ℝ) ^ L := by
    have h1 : Real.sqrt d ≤ (3 : ℝ) ^ ⌈Real.logb 3 (Real.sqrt d)⌉ := by
      rw [← Real.rpow_intCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 (Int.le_ceil _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)).trans ?_
    rw [← zpow_add₀ (three_ne_zero' ℝ), ← zpow_add₀ (three_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by unfold farOffset at hL; omega)
  have hl : (3 : ℝ) ^ (Q.scale + 4) ≤ 27 * (3 : ℝ) ^ L' := by
    refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show Q.scale + 4 ≤ L' + 3 by have := whitney_scale_le hQ; omega)).trans_eq ?_
    rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
    norm_num
  have hL2 : (3 : ℝ) ^ (L - 2) = (3 : ℝ) ^ L / 9 := by
    rw [zpow_sub₀ (three_ne_zero' ℝ)]
    norm_num
  intro x hx
  rw [hball, mem_ball] at hx
  rw [hball, mem_ball]
  have h3 := dist_triangle4 x (cubeCenter Q) z' z
  have hp : (0 : ℝ) < (3 : ℝ) ^ L' := by positivity
  have h4 : (3 : ℝ) ^ (9 : ℤ) = 19683 := by norm_num
  rw [h4] at h9
  have h5 : 19683 * (3 : ℝ) ^ L' ≤ 19683 * Real.sqrt d * (3 : ℝ) ^ L' :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hsd) hp.le
  have h6 : Real.sqrt d * (3 : ℝ) ^ L' ≤ (3 : ℝ) ^ L / 19683 := by linarith only [h9]
  rw [hL2] at hzz
  linarith only [h3, hx, hcz, hzz, hl, h5, h9, h6, hp]

/-- Bounded overlap: `∑_Q ∫_{aQ} h ≤ C ∫_{N_δ} h` for `a ≤ 27`. -/
theorem pairings_exists_tsum_lintegral_le (d : ℕ) [NeZero d] :
    ∃ C : ℕ, ∀ (W : Set (Vec d)) (L : ℤ) (a : ℝ), a ≤ 27 → ∀ h : Vec d → ℝ≥0∞,
      AEMeasurable h (volume.restrict (patch W L)) →
      ∑' Q : whitneyCubes W L, ∫⁻ x in dilatedCube a Q.1, h x ≤
        C * ∫⁻ x in patch W L, h x := by
  obtain ⟨C, hC⟩ := whitney_partition_c d
  refine ⟨C, fun W L a ha h hh ↦ ?_⟩
  have hsub : ∀ Q : whitneyCubes W L, dilatedCube a Q.1 ⊆ patch W L := fun Q ↦
    (dilatedCube_mono Q.1 ha).trans (whitney_partition_b Q.2).2.2.2.2
  have hm : ∀ Q : whitneyCubes W L, MeasurableSet (dilatedCube a Q.1) := fun Q ↦
    measurableSet_ball
  have heq : ∀ Q : whitneyCubes W L, ∫⁻ x in dilatedCube a Q.1, h x =
      ∫⁻ x in patch W L, (dilatedCube a Q.1).indicator h x := fun Q ↦ by
    rw [setLIntegral_indicator (hm Q), Set.inter_eq_left.2 (hsub Q)]
  simp only [heq]
  rw [← lintegral_tsum fun Q ↦ hh.indicator (hm Q), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x ↦ ?_
  have hcount : ∑' Q : whitneyCubes W L, (dilatedCube a Q.1).indicator h x ≤
      ∑' Q : whitneyCubes W L,
        ({Q : whitneyCubes W L | x ∈ dilatedCube 27 Q.1}).indicator (fun _ ↦ h x) Q := by
    refine ENNReal.tsum_le_tsum fun Q ↦ ?_
    by_cases hx : x ∈ dilatedCube a Q.1
    · have hx27 : Q ∈ {Q : whitneyCubes W L | x ∈ dilatedCube 27 Q.1} :=
        dilatedCube_mono Q.1 ha hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx27]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  refine hcount.trans ?_
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  refine mul_le_mul_left ?_ _
  have himage : (Subtype.val '' {Q : whitneyCubes W L | x ∈ dilatedCube 27 Q.1}) ⊆
      {Q ∈ whitneyCubes W L | x ∈ dilatedCube 27 Q} := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact ⟨Q.2, hQ⟩
  have h2 := (Set.encard_le_encard himage).trans ((hC W L).2 x)
  rw [Subtype.val_injective.encard_image] at h2
  exact_mod_cast h2

end AnomalousScaling.LocalStability
