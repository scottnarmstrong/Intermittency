module

public import IntermittentField.Exponents.Replacement.Setup
import IntermittentField.Exponents.Replacement.Bilinear.Main
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Error
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The bilinear estimate with a small error on the outer cube

In Step 7 of the proof of Theorem 3.19 (`sections/12-order.tex:414`) the maximum `Z` of the errors over the
cubes of the annulus is at most two, since the error of the outer cube is small.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace QuenchedIntermittency

/-- The bilinear estimate on the annulus with a dimensional constant, when the error of index `1/128` on
`x + □_{i+4}` is at most a dimensional constant. -/
theorem qordAnnulus_bilinear (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 < ε ∧ ∀ (x : Vec d) (i : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ → ∀ a : CoeffField d,
      IsUniformlyElliptic (cube x (i + 4)) a →
      (∀ᵐ p ∂volume.restrict (cube x (i + 4)), symmPart (a p) = ν • (1 : Mat d)) →
      homogErrorS (1 / 128) 1 x (i + 4) a σ ≤ ε →
      ∀ f g : H1Function (exreplAnnulus x i),
        IsDivFormWeakSolutionOn a (exreplAnnulus x i) f 0 →
        IsDivFormWeakSolutionOn a (exreplAnnulus x i) g 0 →
        ∃ c : ℝ, |∫ p in exreplAnnulus x i, vecDot (exreplGrad (exreplCutoff x i) p)
            (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
          A * (√(∫ p in exreplAnnulus x i, ν * vecNormSq (f.grad p)) *
            √(∫ p in exreplAnnulus x i, ν * vecNormSq (g.grad p))) := by
  obtain ⟨K, hK, HK⟩ := qordAnnulus_local_error d
  obtain ⟨C, hC, HC⟩ := exrepl_bilinear d hd
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨max 1 (C * 2 ^ 2), K⁻¹, le_max_left _ _, inv_pos.2 hK0, ?_⟩
  intro x i ν σ hν hσ a ha hsym herr f g hf hg
  have hAU : exreplAnnulus x i ⊆ cube x (i + 4) :=
    (exreplAnnulus_subset x i).trans (compare_cube_mono x (by omega))
  obtain ⟨c, hc⟩ := HC x i ν a σ 2 hν hσ (compare_isUniformlyElliptic_mono ha hAU)
    (ae_restrict_of_ae_restrict_of_subset hAU hsym) (fun k hk ↦ by
      have hdist : ‖exreplCentre x i k - x‖ ≤ (60 / 27 : ℝ) * (3 : ℝ) ^ i := by
        have h3 : (3 : ℝ) ^ (i - 3) = (3 : ℝ) ^ i / 27 := by
          rw [zpow_sub₀ three_ne_zero]
          norm_num
        rw [exreplCentre, add_sub_cancel_left, norm_smul, h3, Real.norm_of_nonneg (by positivity)]
        have h := mul_le_mul_of_nonneg_left hk.2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ i / 27)
        linarith only [h, zpow_pos (three_pos : (0 : ℝ) < 3) i]
      have h := (HK x _ i (i - 2) (by omega) (by omega) hdist a ha σ hσ (1 / 32) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left herr hK0.le)
      rw [mul_inv_cancel₀ hK0.ne'] at h
      linarith only [h]) f g hf hg
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))⟩

end QuenchedIntermittency
