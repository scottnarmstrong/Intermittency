module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Root.CountA.ShellDerivatives
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # Bounds for the band above a cell

The derivative terms of `sections/10-bounded.tex:46–49` are damped by the
ratio of the cell scale to the shell scale. The mean is bounded by the
number of shells in the band.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- After normalization at the lower end of the band, its two derivative bounds
do not grow with the number of shells. -/
theorem band_skewSize_le (V : Window d) {m : ℤ} (hm : V.scale ≤ m)
    {σ γ M₀ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4) (hM₀ : 0 ≤ M₀)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hsub : U ⊆ V.nbhd (rhoC d + 1))
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω)
    (hbound : ∀ k : ℤ, shellSize γ k Set.univ (ω k) ≤ ENNReal.ofReal M₀) :
    skewSize σ V.scale U (shellBand ω V.scale m) ≤
      ENNReal.ofReal (2 * σ⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ)) * M₀) := by
  have hb := countA_skewSize_shellBand_le hσ hγ V (i := V.scale) (l₁ := V.scale)
    le_rfl le_rfl hm hU hsub ω hω
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcol : countA_shellColumn γ V V.scale m ω ≤ Real.sqrt γ * M₀ := by
    unfold countA_shellColumn
    gcongr
    have hsum : ∑ k ∈ Finset.Ioc V.scale m,
        (3 : ℝ) ^ (-(1 - γ) * max ((k - V.scale : ℤ) : ℝ) 0) *
          (shellSize γ k (V.nbhd (rhoC d + 1)) (ω k)).toReal ≤
        ∑ k ∈ Finset.Ioc V.scale m, (3 : ℝ) ^ (-((1 - γ) * (k - (V.scale : ℝ)))) * M₀ := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk₀ := (Finset.mem_Ioc.1 hk).1.le
      rw [max_eq_left (by exact_mod_cast sub_nonneg.2 hk₀), Int.cast_sub, neg_mul]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hM₀
        ((mul_le_mul_right (biSup_mono (Set.subset_univ _)) _).trans (hbound k))) (by positivity)
    rw [← Finset.sum_mul] at hsum
    exact hsum.trans (mul_le_of_le_one_left hM₀ (shellWeights_sum_le_one hγ₁ _ _))
  calc
    _ ≤ 2 * σ⁻¹ * (3 : ℝ) ^ ((V.scale : ℝ) - V.scale + γ * V.scale) *
        (Real.sqrt γ)⁻¹ * (Real.sqrt γ * M₀) := by gcongr
    _ = _ := by
      rw [sub_self, zero_add]
      field_simp [(Real.sqrt_pos.2 hγ).ne']

/-- The operator norm of the band average on any test cube. -/
theorem band_average_le {k m : ℤ} (hkm : k ≤ m) {γ M₀ : ℝ} (hγ : 0 ≤ γ)
    (hM₀ : 0 ≤ M₀) (x : Vec d) (ω : ℤ → ShellField d)
    (hbound : ∀ l : ℤ, shellSize γ l Set.univ (ω l) ≤ ENNReal.ofReal M₀) :
    matrixOperatorNorm (volumeAverageMat (cube x k) (shellBand ω k m)) ≤
      ((m - k : ℤ) : ℝ) * (3 : ℝ) ^ (γ * (m : ℝ)) * M₀ := by
  let : NormedAddCommGroup (Mat d) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Mat d) := Matrix.normedSpace
  rw [← sub_zero (volumeAverageMat _ _)]
  have hc := (compare_cube_domain x k).1
  have hcont : Continuous (shellBand ω k m) :=
    continuous_matrix fun i j ↦ (contDiff_shellBand ω k m i j).continuous
  refine matrixOperatorNorm_average_sub_le ?_ 0 (fun y hy ↦ ?_)
  · exact (hcont.continuousOn.integrableOn_compact hc.isBoundedDomain.isBounded.isCompact_closure).mono_set
      subset_closure
  rw [sub_zero]
  rcases shellBand_eq_sum ω hkm with ⟨_, hband⟩ | hband
  · rw [hband]
    have hnorm (l : ℤ) (hl : l ∈ Finset.Ioc k m) :
        matrixOperatorNorm (ω l y) ≤ (3 : ℝ) ^ (γ * (m : ℝ)) * M₀ := by
      let S := cube x k
      have hS := chain_shellWeight_le l (ω l) hc.isBoundedDomain.isBounded hy
      have hop : matrixOperatorNorm (ω l y) ≤ shellWeight l (ω l) y := by
        unfold shellWeight
        exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (ShellField.matrixDerivativeNorm_nonneg _))).trans
            (le_add_of_nonneg_right (mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _)))
      have hscale : shellSize 0 l S (ω l) =
          ENNReal.ofReal ((3 : ℝ) ^ (γ * (l : ℝ))) * shellSize γ l S (ω l) := by
        unfold shellSize
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
          add_neg_cancel, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hS
      refine (hop.trans hS).trans ?_
      have hle : (shellSize γ l S (ω l)).toReal ≤ M₀ := ENNReal.toReal_le_of_le_ofReal hM₀
        ((mul_le_mul_right (biSup_mono (Set.subset_univ S)) _).trans (hbound l))
      have hlm : (l : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.1 hl).2
      gcongr
      norm_num
    calc
      _ = ‖countOpCLM d (∑ l ∈ Finset.Ioc k m, ω l y)‖ := matrixOperatorNorm_eq_norm_countOpCLM _
      _ ≤ ∑ l ∈ Finset.Ioc k m, matrixOperatorNorm (ω l y) := by
        rw [map_sum]
        simpa only [matrixOperatorNorm_eq_norm_countOpCLM] using norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.Ioc k m, (3 : ℝ) ^ (γ * (m : ℝ)) * M₀ := Finset.sum_le_sum hnorm
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Int.cast_natCast, Int.card_Ioc_of_le k m hkm]
  · rw [hband, matrixOperatorNorm_zero]
    positivity

end QuenchedIntermittency
