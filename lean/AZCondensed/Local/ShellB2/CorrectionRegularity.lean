module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
import AZCondensed.Local.ShellB.PoissonRealization
import AZCondensed.Local.ShellB.ForcingNorm
import AZCondensed.Prelim.Necas3.SkewPoisson
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! Fractional regularity of the correction, using only square-integrable flux data. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem fresh_poisson_budget_finite (z : Vec d) (k L : ℤ)
    (hL : L ≤ k) (F : Vec d → Vec d) (hF : MemVectorL2 (cube z k) F) :
    Necas.poissonBesovBudget z k L F < ⊤ := by
  obtain ⟨C, _, hC⟩ := Prelim.besovNegNorm_sub_le_l2 d
  unfold Necas.poissonBesovBudget descendantsENNAverage
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  refine ENNReal.mul_ne_top (by
    simpa using (descendantsAtDepth_nonempty (originCube d k) (k - L).toNat).ne_empty)
    (ENNReal.sum_ne_top.2 fun R hR ↦ ?_)
  have hs := scale_eq_sub_of_mem_descendantsAtDepth hR
  change R.scale = k - (↑(k - L).toNat : ℤ) at hs
  have hs' : R.scale = L := by omega
  have hU : cube (triadicCubeShift R + z) L = translateSet z (openCubeSet R) := by
    change cubeSetAt (triadicCubeShift R + z) L = _
    rw [cubeSetAt_eq_translateSet, ← hs', ← translateSet_translateSet,
      ← openCubeSet_eq_translateSet_originCube_of_triadicCube]
  have hsub : cube (triadicCubeShift R + z) L ⊆ cube z k := by
    rw [hU, show cube z k = translateSet z (openCubeSet (originCube d k)) from cubeSetAt_eq_translateSet z k]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, openCubeSet_subset_of_mem_descendantsAtDepth hR hx, rfl⟩
  have hbound := hC (triadicCubeShift R + z) L F 0
    (hF.mono_measure (Measure.restrict_mono_set _ hsub)) MemLp.zero
  rw [sub_zero] at hbound
  exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)

/-- The fresh-shell correction gradient has finite mixed fractional norm on
the Poisson window. -/
theorem fresh_correction_fracFullNorm_lt_top (M : ABKModel d) (z x : Vec d) (m i L : ℤ)
    (hi : L ≤ i) (hm : i ≤ m) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η : Vec d) :
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let φ := freshComparisonCorrection M z x m i L hx ω η
    Prelim.fracFullNorm L Q (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) < ⊤ := by
  intro q Q φ
  let : NeZero d := neZero_of_model M
  have hLq : L ≤ q.2 := by dsimp [q, freshComparisonWindow]; split_ifs <;> omega
  obtain ⟨_, F, v, w, _, _, _, _, _, hwgrad, hv, hw⟩ :=
    fresh_poisson_realizations M z x m i L hx ω η
  let K := ShellField.sum (Finset.Ioc L m) ω
  let D := localCubeDerivNorm m (ShellField.translate z K)
  have hsub := freshComparisonWindow_subset z x m i hx
  have hlip : ∃ c : NNReal, LipschitzOnWith c K Q := by
    let C := (d : ℝ) * D
    have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (localCubeDerivNorm_nonneg _ _)
    refine ⟨Real.toNNReal C, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy ↦ (K.hasFDerivAt y).hasFDerivWithinAt) (fun y hy ↦ ?_)
      (isOpenBoundedConvexDomain_cubeSetAt q.1 q.2).convex⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC]
    exact (norm_le_dim_mul_matrixDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left
        (matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z m K (hsub hy)) (Nat.cast_nonneg _))
  obtain ⟨c, hc⟩ := hlip
  have hcoord (i j : Fin d) : ∃ b : ℝ≥0, LipschitzOnWith b (fun y ↦ K y i j) Q := by
    have hr : LipschitzWith 1 (fun P : Mat d ↦ P i) := LipschitzWith.eval i
    have hc' : LipschitzWith 1 (fun r : Fin d → ℝ ↦ r j) := LipschitzWith.eval j
    exact ⟨c, by
      simpa only [one_mul, Function.comp_def] using
        hc'.comp_lipschitzOnWith (hr.comp_lipschitzOnWith hc)⟩
  have hone (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := Matrix.one_mulVec ξ
  obtain ⟨_, _, H⟩ := Necas.exists_fracFullNorm_skew_poisson_le d
  have h :=
    H q.1 q.2 L hLq F v (Lp.memLp F) (fun ψ ↦ by
      simpa only [hone, Pi.zero_apply, Pi.neg_apply, vecDot_neg_left,
        integral_neg, neg_neg] using hv ψ)
      K hcoord (fun y _ ↦ K.skew y) w (fun ψ ↦ by
        simpa only [hone, vecDot_neg_left, integral_neg, neg_neg] using hw ψ)
  rw [fracFullNorm_congr_ae L hwgrad] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (fresh_poisson_budget_finite q.1 q.2 L hLq F (Lp.memLp F)))

end AZCondensed.Local
