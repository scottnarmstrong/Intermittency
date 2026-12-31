module

public import AnomalousScaling.TwoLevel.A1.FreshMoments
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.Fresh.Fresh.Concentration
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Common.SubGaussian.Moments

/-!
# The fresh datum in the intermediate band

Changing a shell at or below the child scale leaves the fresh matrix
unchanged. Its fluctuations have size (sqrt{gamma(m-L)}), which is
needed for the scaled fresh-matrix factor in AZ 13:406.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The child datum in AZ 13:358 is the same in each copy for (kle L). -/
theorem oneShell_blockFresh_update_of_le {d : ℕ} (M : ABKModel d) {n L' L m k : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hk : k ≤ L) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (J : ShellField d) :
    blockFresh M hs i (Function.update ω k J) = blockFresh M hs i ω := by
  let : NeZero d := neZero_of_model M
  let g := (m - L).toNat
  have hg : m - (g : ℤ) = L := by dsimp [g]; omega
  change freshMatrix M _ m g _ _ (Function.update ω k J) = freshMatrix M _ m g _ _ ω
  rw [Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M (Block.blk_lowerTailGood_update hω k J),
    Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω]
  refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
  rw [Function.update_of_ne (ne_of_gt (hk.trans_lt (hg ▸ (Finset.mem_Ioc.1 hl).1)))]

/-- The scaled fresh matrix has the moment bound from the first part of the
fresh-field theorem used at AZ 13:406. -/
theorem exists_eLpNorm_blockFresh_band_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        γ * ((m - L : ℤ) : ℝ) ≤ 1 → ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun ω ↦ matrixOperatorNorm (blockFresh M hs i ω))
          (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * √q * √(γ * ((m - L : ℤ) : ℝ))) := by
  obtain ⟨K, γ₀, hK, hγ₀, hRatio⟩ := Fresh.exists_freshMatrix_shell_ratio d (B := 1) hc
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  refine ⟨2 * (d : ℝ) ^ 2 * Real.sqrt 48 * K, γ₀, by positivity, hγ₀, ?_⟩
  intro γ hγ hsmall M hM n L' L m hs i hband q hq
  let g := (m - L).toNat
  have hg : (g : ℤ) = m - L := Int.toNat_of_nonneg (sub_nonneg.2 hs.2.2)
  have hgR : (g : ℝ) = ((m - L : ℤ) : ℝ) := by exact_mod_cast hg
  have hD := subcube_subset_cube (x := (0 : Fin d → ℤ)) (k := L) (k' := L - 2)
    (by omega) hs.2.2 (by simpa using i.2.1)
  let A (ω : ℤ → ShellField d) := matrixOperatorNorm (blockFresh M hs i ω)
  have hψ : psi2Norm A M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * (Real.sqrt (48 * g) * (K * Real.sqrt γ))) :=
    Fresh.psi2Norm_freshMatrix_le_of_shells M hM (latticePt n 0) m g _ hD
      (by positivity) fun k hk ↦
        (hRatio γ hγ hsmall M hM m g (hgR ▸ hband) k hk).2 _ _ hD.1 hD.2.1 hD.2.2
  have hm := ShellField.continuous_matrixOperatorNorm.measurable.comp (measurable_blockFresh M hs i)
  have hAm : AEStronglyMeasurable A M.P.toMeasure :=
    (NullMeasurable.aemeasurable (hm.mono (Root.completion_le_completedSigma M
      (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl)).aestronglyMeasurable
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hAm, ENNReal.toReal_ofReal (zero_le_one.trans hq)]
  refine ((eLpNorm'_le_psi2Norm (X := A) (μ := M.P.toMeasure) hq).trans
    (mul_le_mul_right hψ _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← hgR,
    Real.sqrt_mul hγ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48)]
  congr 1
  ring

end AnomalousScaling.FirstOrder
