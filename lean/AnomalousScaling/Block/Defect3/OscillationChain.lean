module

public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# Oscillation along a chain of interior cubes

This is the oscillation consequence of the excess and affine-slope chain
used at sections/10-block.tex:149.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc)
open InnerProductSpace

namespace AnomalousScaling.Block

open AnomalousScaling.TwoLevel

private theorem blk_oscillation_affine_fit {d : ℕ} [NeZero d] (z : Vec d) (i : ℤ)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict (cube z i))) :
    ∃ c : ℝ, IsAffineMinimizer (cube z i) F c
      (affineSlope (cube z i) (isBox_cube z i).affineDomain (hF.toLp F)) := by
  have hd (c : ℝ) (g : Vec d) :
      affineDistOn (cube z i) (hF.toLp F) c g = affineDistOn (cube z i) F c g := by
    unfold affineDistOn normalizedL2On volumeAverage
    congr 2
    exact integral_congr_ae (hF.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have he : affineExcessRaw (cube z i) (hF.toLp F) = affineExcessRaw (cube z i) F := by
    unfold affineExcessRaw affineDistSet
    simp only [hd]
  obtain ⟨c, hc⟩ := (eq_affineSlope_iff (cube z i) (isBox_cube z i).affineDomain
    (hF.toLp F) _).1 rfl
  exact ⟨c, (hd _ _).symm.trans (hc.trans he)⟩

/-- The oscillation at the lower end of a concentric chain is bounded by the
oscillation at its upper end plus the sum of the harmonic approximation errors. -/
theorem blk_exists_oscillation_chain_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) (l t : ℤ), l ≤ t →
      ∀ (F : Vec d → ℝ), MemLp F 2 (volume.restrict (cube z t)) →
      ∀ (v : ℤ → Vec d → ℝ),
        (∀ i ∈ Finset.Ioc l t, HarmonicOnNhd (v i ∘ toEuc.symm) (toEuc '' cube z i)) →
        (∀ i ∈ Finset.Ioc l t, MemLp (fun x ↦ F x - v i x) 2 (volume.restrict (cube z i))) →
        cubeOscillation (cube z l) l F ≤ C *
          (cubeOscillation (cube z t) t F +
            ∑ i ∈ Finset.Ioc l t, (3 : ℝ) ^ (-i) * normalizedL2On (cube z i) (fun x ↦ F x - v i x)) := by
  obtain ⟨K, hK, hchain⟩ := exists_cube_chain_bound_real d
  refine ⟨K + 14, by linarith only [hK], ?_⟩
  intro z l t hlt F hF v hv hvm
  rcases hlt.eq_or_lt with rfl | hlt
  · rw [Finset.Ioc_self, Finset.sum_empty, add_zero]
    exact le_mul_of_one_le_left (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)) (by linarith only [hK])
  let E i := affineExcessScaled i (cube z i) F
  let M i := cubeOscillation (cube z i) i F
  let R := ∑ i ∈ Finset.Ioc l t, (3 : ℝ) ^ (-i) * normalizedL2On (cube z i) (fun x ↦ F x - v i x)
  have hE i : 0 ≤ E i := mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hM i : 0 ≤ M i := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  let hf := hF.mono_measure (Measure.restrict_mono (chainA_cube_subset z hlt.le) le_rfl)
  let g := affineSlope (cube z l) (isBox_cube z l).affineDomain (hf.toLp F)
  let h := affineSlope (cube z t) (isBox_cube z t).affineDomain (hF.toLp F)
  obtain ⟨c, hc⟩ := blk_oscillation_affine_fit z l hf
  obtain ⟨b, hb⟩ := blk_oscillation_affine_fit z t hF
  have h₀ : E l ^ 2 + vecNorm g ^ 2 / 12 ≥ M l ^ 2 := by
    simpa only [E, M, g, vecNorm_sq_eq_vecNormSq] using (two_pyth (isBox_cube z l) hf hc).2
  have h₁ : E t ^ 2 + vecNorm h ^ 2 / 192 ≤ M t ^ 2 := by
    simpa only [E, M, h, vecNorm_sq_eq_vecNormSq] using (two_pyth (isBox_cube z t) hF hb).1
  have hM₀ : M l ≤ E l + vecNorm g := by
    refine (sq_le_sq₀ (hM _) (add_nonneg (hE _) (vecNorm_nonneg _))).1 ?_
    nlinarith only [h₀, mul_nonneg (hE l) (vecNorm_nonneg g), sq_nonneg (vecNorm g)]
  have hEt : E t ≤ M t := by
    refine (sq_le_sq₀ (hE _) (hM _)).1 ?_
    nlinarith only [h₁, sq_nonneg (vecNorm h)]
  have hh : vecNorm h ≤ 14 * M t := by
    refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (by norm_num) (hM _))).1 ?_
    nlinarith only [h₁, sq_nonneg (E t), sq_nonneg (M t)]
  have htri : vecNorm g ≤ vecNorm (g - h) + vecNorm h := by
    have := chain_vecNorm_add_le (g - h) h
    rwa [sub_add_cancel] at this
  have hchain' : (∑ i ∈ Finset.Icc l t, E i) + vecNorm (g - h) ≤ K * (E t + R) :=
    hchain z l t hlt F hF v hv hvm
  have ht := mul_le_mul_of_nonneg_left (add_le_add hEt (le_refl R)) (zero_le_one.trans hK)
  have hl : E l ≤ ∑ i ∈ Finset.Icc l t, E i :=
    Finset.single_le_sum (fun i _ ↦ hE i) (Finset.left_mem_Icc.2 hlt.le)
  change M l ≤ (K + 14) * (M t + R)
  calc
    _ ≤ K * (M t + R) + 14 * M t := by linarith only [hM₀, htri, hl, hchain', ht, hh]
    _ ≤ _ := by linarith only [show 0 ≤ 14 * R by positivity]

end AnomalousScaling.Block
