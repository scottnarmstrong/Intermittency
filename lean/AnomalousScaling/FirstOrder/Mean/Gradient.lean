module

public import AnomalousScaling.FirstOrder.Mean.Moment
public import AnomalousScaling.FirstOrder.Mean.InnerGradient
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.LocalStability.Pair.Dual
import AnomalousScaling.Prelim.Compare.OffGrid
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Mean gradient over the inner cube at the matching cutoff

AZ Lemma l.fo.mean, with separate constants for the pointwise estimate and the moment
and with the forcing index in the range of Appendix A.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- At the matching cutoff the mean gradient on the central inner cube is bounded by the
normalized size times a factor with uniformly bounded second moment. -/
theorem mean_gradient_inner (d : ℕ) [NeZero d] {cstar s : ℝ}
    (hcstar : 0 < cstar) (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C B γ₀ : ℝ, 0 < C ∧ 0 < B ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → 64 * γ ≤ s →
      ∀ (l : ℤ) (x : Vec d),
        let Θ := fun ω ↦ C * (1 + homogErrorS (s / 8) 1 x l
          (coeffField M.nu l ω).toFun (sigmaBar M l)) ^ 7
        (∀ Cδ : ℝ, 1 ≤ Cδ → ∀ (ω : ℤ → ShellField d) (g : Vec d → Vec d)
          (u : H1Function (cube x l)), IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube x l) u g →
          ENNReal.ofReal (vecNorm (volumeAverageVec (cube x (l - 2)) u.grad)) ≤
            ENNReal.ofReal (Θ ω) * normalizedSize (sigmaBar M) Cδ l (cube x l) u.toFun g) ∧
        MemLp Θ 2 M.P.toMeasure ∧ eLpNorm Θ 2 M.P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, hpoint⟩ := exists_mean_gradient_inner_le d hs hs8
  obtain ⟨B, γ₀, hB, hγ₀, hmoment⟩ := exists_inner_gradient_factor_moment d hcstar hs hs8
  refine ⟨C, C * B, γ₀, hC, mul_pos hC hB, hγ₀, fun γ M hM hR hγ h64 l x ↦ ?_⟩
  have hσ := (Annealed.sigmaBar M l).2
  obtain ⟨hLp, hnorm⟩ := hmoment γ M hM hR hγ h64 l x
  dsimp only
  refine ⟨?_, hLp.const_mul C, ?_⟩
  · intro Cδ hδ ω g u hu
    by_cases hfin : holderHalfSeminorm (cube x l) g = ∞
    · have hsize : normalizedSize (sigmaBar M) Cδ l (cube x l) u.toFun g = ∞ := by
        rw [normalizedSize, sizeDelta, hfin, ENNReal.mul_top, ENNReal.mul_top, add_top]
        · exact (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hδ)).ne'
        · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [hsize, ENNReal.mul_top]
      · exact le_top
      · have hE := homogErrorS_nonneg (d := d) (show 0 < s / 8 by positivity)
            1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hL2 : MemVectorL2 (cube x l) g := by
      have hlt : holderHalfSeminorm (cube x l) g < ∞ := lt_top_iff_ne_top.2 hfin
      rw [holderHalfSeminorm, iInf_lt_iff] at hlt
      obtain ⟨g', hg'⟩ := hlt
      rw [iInf_lt_iff] at hg'
      obtain ⟨hae, hsup⟩ := hg'
      refine (LocalStability.memVectorL2_cube_of_holderHalf
        (H := (holderHalfSup (cube x l) g').toReal) ?_).ae_eq hae
      intro y hy z hz
      rcases eq_or_ne y z with rfl | hyz
      · have hzero : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
        rw [sub_self, sub_self, hzero, Real.zero_rpow (by norm_num), mul_zero]
      have hpos : 0 < vecNorm (y - z) := by
        refine (vecNorm_nonneg _).lt_of_ne fun he ↦ hyz (sub_eq_zero.1 ?_)
        have hsq : vecNormSq (y - z) = 0 := by rw [← vecNorm_sq_eq_vecNormSq, ← he, zero_pow (by decide)]
        exact (dotProduct_self_eq_zero).1 hsq
      have hle : ENNReal.ofReal (vecNorm (g' y - g' z) / vecNorm (y - z) ^ (1 / 2 : ℝ)) ≤
          holderHalfSup (cube x l) g' := le_iSup₂_of_le y hy (le_iSup₂_of_le z hz le_rfl)
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).1 ((ENNReal.ofReal_le_iff_le_toReal hsup.ne).1 hle)
    have ha : IsUniformlyElliptic (rotCube (1 : Mat d) x l) (coeffField M.nu l ω).toFun :=
      coeffField_isUniformlyElliptic M.nu_pos l ω (rotCube_isDomain (one_mem _) x l).2.1
    have H (W I : Set (Vec d)) (hW : W = rotCube 1 x l) (hI : I = rotCube 1 x (l - 2))
        (hg : MemVectorL2 W g) (f : H1Function W)
        (hf : IsDivFormWeakSolutionOn (coeffField M.nu l ω) W f g) :
        ENNReal.ofReal (vecNorm (volumeAverageVec I f.grad)) ≤ ENNReal.ofReal
          (C * (1 + homogErrorS (s / 8) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)) ^ 7) *
            normalizedSize (sigmaBar M) Cδ l W f.toFun g := by
      subst W I
      exact hpoint 1 (one_mem _) x l (coeffField M.nu l ω) ha M.nu M.nu_pos
        (.of_forall fun y ↦ osa_symmPart_coeffField M.nu l ω y) (sigmaBar M) hσ Cδ hδ g hg f hf
    exact H _ _ (compare_rotCube_one x l).symm (compare_rotCube_one x (l - 2)).symm hL2 u hu
  · change eLpNorm (C • _) 2 M.P.toMeasure ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC.le, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' le_rfl hnorm

end AnomalousScaling.FirstOrder
