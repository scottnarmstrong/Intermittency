module

public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceEquation
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceSigma
import SpontaneousStochasticity.Compare.Discharged
import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The sharp comparison inverse in the interface's admissible CZ bounds -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization MeasureTheory EuclideanProjection
open scoped ENNReal

/-- An admissible Euclidean bound also bounds the comparison inverse,
including its locality on every invariant σ-algebra containing the upper block. -/
theorem comparisonFieldIStmt_holds : Interfaces.Compare.comparisonFieldIStmt := by
  intro d gamma cstar c1 P hP ν m h0 _ C hC ψ hψ h
  let hd := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
  obtain ⟨φ, L, heq, _, hL⟩ := comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => heq ht ▸ hψ.2.1 t ht
  have hzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (heq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  rw [clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq]
  intro adjoint p hp hp64 H hH
  let sign : ℝ := if adjoint then -1 else 1
  have hs : |sign| = 1 := by cases adjoint <;> norm_num [sign]
  obtain ⟨V, hV, hVp, hnorm, huniq, hmeas⟩ :=
    existsUnique_comparison_inverse hP ν m h h0 hd hL.continuous hrange hzero sign hs p hp hp64 H hH
  have hiff (W : ShellGradientL2 P) :=
    comparisonStationarySolution_iff_signed hP ν m h h0 hd hL.continuous hrange hzero adjoint H W
  refine ⟨⟨V, (hiff V).2 hV, fun W hW => huniq W ((hiff W).1 hW)⟩, ?_⟩
  intro W hW
  rw [huniq W ((hiff W).1 hW)]
  refine ⟨hVp, ?_, ?_⟩
  · have hpos := (hC.2 p hp hp64).1
    have hc : Riesz.euclideanGradientProjectionLpNorm d (ENNReal.ofReal p) ≤ ENNReal.ofReal (C p) :=
      Riesz.euclideanGradientProjectionLpNorm_le fun f hf => ((hC.2 p hp hp64).2.2 f hf).2
    have hreal : (Riesz.euclideanGradientProjectionLpNorm d (ENNReal.ofReal p)).toReal ≤ C p :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal hpos.le)
    change lpNorm (⇑V) (ENNReal.ofReal p) P.toMeasure ≤
      (4 / 3) * (Riesz.euclideanGradientProjectionLpNorm d (ENNReal.ofReal p)).toReal *
        lpNorm (⇑H) (ENNReal.ofReal p) P.toMeasure at hnorm
    rw [← ofReal_lpNorm hVp, ← ofReal_lpNorm hH, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hreal (by norm_num)) lpNorm_nonneg))
  · dsimp only
    intro G hG hupper hshift hHm
    have he : Interfaces.Compare.comparisonUpperSigma d m h h0 =
        Algsuperdiff.Section3.Cutoff.shellIndexSigma (Set.Ioc (m + h0) (m + h)) :=
      comparison_restrictionSigma_univ_eq_indexSigma _
    rw [he] at hupper
    exact hmeas ⟨G, hG⟩ hshift hupper hHm

end SpontaneousStochasticity.Compare
