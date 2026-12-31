module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Oscillation

/-! # Large-cube energy estimate for the shift direction

The forcing in Lemma 10.2 of *Quenched intermittency* is supported on the smaller cube. The
normalized energy bound therefore includes the square root of the ratio of the two volumes.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- A zero-trace solution forced by a bounded shell supported in a smaller cube has
normalized oscillation bounded by the square root of the volume fraction times the forcing size. -/
theorem qidirC_energy {r L : ℤ} (hrL : r ≤ L) {B : ℝ} (hB : 0 ≤ B)
    (f : ShellField d) (hf : ∀ x, shellWeight 0 f x ≤ B)
    (hs : ∀ x ∉ cube (0 : Vec d) r, f x = 0) (ξ : Vec d)
    (w : H10Function (cube (0 : Vec d) L))
    (hw : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
      w.toH1Function (fun x ↦ matVecMul (f x) ξ)) :
    cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
      (schauderDirichletPoincareConst d * d) * B *
        (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r) / 2)) * vecNorm ξ := by
  let U := cube (0 : Vec d) L
  let V := cube (0 : Vec d) r
  let g (x : Vec d) := matVecMul (f x) ξ
  have hU := isBox_cube (0 : Vec d) L
  have hV := isBox_cube (0 : Vec d) r
  have hg : MemVectorL2 U g := memVectorL2_oneShellForcing hU.isBounded f ξ
  have hg₂ : MemLp (fun x ↦ vecNorm (g x)) 2 (volume.restrict U) :=
    (memHilbertVectorL2_hilbertifyVecField hg).norm
  have hbound (x : Vec d) : vecNorm (g x) ≤ B * vecNorm ξ := by
    refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _))
    exact (show matrixOperatorNorm (f x) ≤ shellWeight 0 f x by
      unfold shellWeight
      exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (ShellField.matrixDerivativeNorm_nonneg _))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (ShellField.matrixSecondDerivativeNorm_nonneg _)))).trans (hf x)
  have hVs : V ⊆ U := chainA_cube_subset _ hrL
  have hgV : (∫ x in U, vecNorm (g x) ^ 2) = ∫ x in V, vecNorm (g x) ^ 2 := by
    calc
      _ = ∫ x in U, V.indicator (fun x ↦ vecNorm (g x) ^ 2) x := by
        apply integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ V
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          simp [g, hs x hx, matVecMul, vecNorm]
      _ = _ := by
        rw [integral_indicator hV.measurableSet, Measure.restrict_restrict hV.measurableSet,
          Set.inter_eq_left.mpr hVs]
  have hsq : (∫ x in U, vecNorm (g x) ^ 2) ≤ (volume V).toReal * (B * vecNorm ξ) ^ 2 := by
    rw [hgV, ← measureReal_def, ← smul_eq_mul, ← setIntegral_const]
    have : IsFiniteMeasure (volume.restrict V) :=
      isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
    refine integral_mono ((hg₂.mono_measure (Measure.restrict_mono hVs le_rfl)).integrable_sq)
      (integrable_const _) (fun x ↦ pow_le_pow_left₀ (vecNorm_nonneg _) (hbound x) 2)
  have hratio : Real.sqrt ((volume V).toReal / (volume U).toReal) =
      (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r) / 2)) := by
    rw [show V = cube (0 : Vec d) r from rfl, show U = cube (0 : Vec d) L from rfl,
      chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ three_ne_zero,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le,
      ← Real.rpow_mul three_pos.le]
    congr 1
    push_cast
    ring
  have hnorm : normalizedL2On U (fun x ↦ vecNorm (g x)) ≤
      (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r) / 2)) * (B * vecNorm ξ) := by
    rw [← hratio, normalizedL2On, volumeAverage]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq ?_
    rw [← mul_assoc, ← div_eq_inv_mul, Real.sqrt_mul (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      Real.sqrt_sq (mul_nonneg hB (vecNorm_nonneg _))]
  have he := dirichlet_grad_bound (σ := 1) one_pos hg w (by simpa only [one_smul] using hw)
  simp only [inv_one, one_mul] at he
  have hp := cube_dirichlet_value_bound w
  have hM : normalizedL2On U (fun x ↦ w.toH1Function.toFun x -
      volumeAverage U w.toH1Function.toFun) ≤ normalizedL2On U w.toH1Function.toFun := by
    apply le_of_sq_le_sq _ (normalizedL2On_nonneg _ _)
    rw [normalizedL2On_sq, normalizedL2On_sq]
    have h := chain_sq_split hU.isBounded.measure_lt_top.ne hU.volume_toReal_pos
      w.toH1Function.memL2 0
    simp only [sub_zero] at h
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  change (3 : ℝ) ^ (-L) * normalizedL2On U
    (fun x ↦ w.toH1Function.toFun x - volumeAverage U w.toH1Function.toFun) ≤ _
  refine ((mul_le_mul_of_nonneg_left hM (by positivity)).trans hp).trans ?_
  have hP := schauderDirichletPoincareConst_nonneg d
  exact (mul_le_mul_of_nonneg_left (he.trans hnorm) (by positivity)).trans_eq (by ring)

end QuenchedIntermittency.Separation
