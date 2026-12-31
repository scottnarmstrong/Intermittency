module

public import SpontaneousStochasticity.Cellprob.Factors
public import Algsuperdiff.Section4.Support.ErrorAtoms
import SpontaneousStochasticity.Gauge.Recentered
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The finite and infinite recentered coefficients on a cell -/

public section

namespace SpontaneousStochasticity.Cellprob

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open Gauge
open scoped Matrix.Norms.Elementwise Topology

private theorem cellprob_integrableOn_of_continuous {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : Continuous f) : IntegrableOn f (openCubeSet Q) volume :=
  (hf.continuousOn.integrableOn_compact
    ((isBoundedDomain_openCubeSet Q).isBounded.isCompact_closure)).mono_set subset_closure

private theorem norm_volumeAverageMat_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → Mat d} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ openCubeSet Q, ‖f x‖ ≤ C) :
    ‖volumeAverageMat (openCubeSet Q) f‖ ≤ C := by
  apply (Matrix.norm_le_iff hC).2
  intro i j
  change ‖(volume (openCubeSet Q)).toReal⁻¹ * ∫ x in openCubeSet Q, f x i j‖ ≤ C
  rw [norm_mul, Real.norm_eq_abs ((volume (openCubeSet Q)).toReal⁻¹),
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  have he := norm_setIntegral_le_of_norm_le_const (volume_openCubeSet_lt_top Q)
    (f := fun x => f x i j) (fun x hx =>
      (Matrix.norm_entry_le_entrywise_sup_norm (f x)).trans (h x hx))
  rw [Measure.real] at he
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
  have hV : (volume (openCubeSet Q)).toReal ≠ 0 := by
    rw [volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ hV, one_mul]

private theorem volumeAverageMat_sub_of_continuous {d : ℕ}
    (Q : Homogenization.TriadicCube d) {f g : Vec d → Mat d}
    (hf : Continuous f) (hg : Continuous g) :
    volumeAverageMat (openCubeSet Q) (fun x => f x - g x) =
      volumeAverageMat (openCubeSet Q) f - volumeAverageMat (openCubeSet Q) g := by
  ext i j
  exact volumeAverage_sub (cellprob_integrableOn_of_continuous Q (hf.matrix_elem i j))
    (cellprob_integrableOn_of_continuous Q (hg.matrix_elem i j))

/-- Uniform convergence of the ABK recentered coefficients to the anchored
coefficient with its own mean gauge removed. The finite fields use
`fluxCorrectedField`, the coefficient of ABK Lemma 4.14. -/
theorem tendstoUniformlyOn_cellRecenteredCoeff {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (A : ABKModel d)
    (j : OmegaReg d gamma) (Q : Homogenization.TriadicCube d) :
    TendstoUniformlyOn
      (fun L : ℤ => fluxCorrectedField A L Q.scale Q (cutoffSampleOfOmegaReg hg.1 j))
      (fun x => A.nu • (1 : Mat d) + anchoredStream hg j x - cellGauge hg j Q)
      atTop (closure (openCubeSet Q)) := by
  let U := openCubeSet Q
  let omega := cutoffSampleOfOmegaReg hg.1 j
  let c (L : ℤ) := finiteShellIncrement j.1 0 L 0
  let f (L : ℤ) (x : Vec d) := cutoff L omega x - c L
  let k := anchoredStream hg j
  let q (x : Vec d) := cutoff Q.scale omega x
  let avg := volumeAverageMat U
  have hcut (L : ℤ) : Continuous (fun x => cutoff L omega x) :=
    continuous_matrix fun i j => continuous_cutoff_entry L omega i j
  have hf (L : ℤ) : Continuous (f L) := (hcut L).sub continuous_const
  have hk : Continuous k := Viscous.anchoredStream_continuous hg j
  have hq : Continuous q := hcut Q.scale
  have ha (L : ℤ) :
      fluxIncrementAverage A L Q.scale Q omega =
        avg (fun x => f L x - q x) + c L := by
    let : IsFiniteMeasure (volumeMeasureOn U) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    have hV : (volume U).toReal ≠ 0 := by
      change (volume (openCubeSet Q)).toReal ≠ 0
      rw [volume_openCubeSet_toReal]
      exact (cubeVolume_pos Q).ne'
    have hfun : (fun x => cutoff L omega x - cutoff Q.scale omega x) =
        (fun x => (f L x - q x) + c L) := by
      funext x
      dsimp only [f, q]
      abel
    unfold fluxIncrementAverage
    simp_rw [coefficientCutoff_sub_coefficientCutoff, hfun]
    ext i j
    change volumeAverage (openCubeSet Q) ((fun x => (f L x - q x) i j) +
      (fun _ => c L i j)) = volumeAverage (openCubeSet Q) (fun x => (f L x - q x) i j) + c L i j
    have h := volumeAverage_add (cellprob_integrableOn_of_continuous Q
      (((hf L).sub hq).matrix_elem i j)) (integrable_const (c L i j) :
        Integrable (fun _ : Vec d => c L i j) (volumeMeasureOn U))
    exact h.trans (congrArg (_ + ·) (volumeAverage_const hV))

  have hlim : TendstoUniformlyOn f k atTop (closure U) :=
    recenteredCutoff_tendstoUniformlyOn_bounded hg j (isBoundedDomain_openCubeSet Q).isBounded.closure
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (eps / 3) (by linarith only [heps])] with L hL x hx
  have hdiff (y : Vec d) (hy : y ∈ closure U) : ‖f L y - k y‖ ≤ eps / 3 := by
    rw [← dist_eq_norm, dist_comm]
    exact (hL y hy).le
  have ham : avg (fun y => f L y - q y) - avg (fun y => k y - q y) =
      avg (fun y => f L y - k y) := by
    dsimp only [avg, U]
    rw [volumeAverageMat_sub_of_continuous Q (hf L) hq,
      volumeAverageMat_sub_of_continuous Q hk hq, volumeAverageMat_sub_of_continuous Q (hf L) hk]
    abel
  have hval : fluxCorrectedField A L Q.scale Q omega x -
        (A.nu • (1 : Mat d) + anchoredStream hg j x - cellGauge hg j Q) =
      (f L x - k x) - avg (fun y => f L y - k y) := by
    change fluxCorrectedField A L Q.scale Q omega x -
        (A.nu • (1 : Mat d) + k x - avg (fun y => k y - q y)) = _
    rw [← ham, fluxCorrectedField_apply, coefficientCutoff_apply, ha]
    dsimp only [f]
    abel
  rw [dist_comm, dist_eq_norm, hval]
  exact ((norm_sub_le _ _).trans (add_le_add (hdiff x hx)
    (norm_volumeAverageMat_le Q (by linarith only [heps]) (fun y hy => hdiff y (subset_closure hy))))).trans_lt
      (by linarith only [heps])

end SpontaneousStochasticity.Cellprob
