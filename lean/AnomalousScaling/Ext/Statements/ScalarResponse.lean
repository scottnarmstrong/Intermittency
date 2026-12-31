module

public import AnomalousScaling.Frozen.Defs.rotCube
public import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.LocalStability.Modified12.Pointwise
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# The one-cube error of a scalar matrix

AZ, Lemma 5.3(a) (`l.pre.perturb`, `sections/05-preliminaries.tex:145`): the identity
`𝔍(Q; σ' Id, σ) = (σ' - σ)² / (2 σ σ') ≤ (2/3) ϑ²`. The upper bound is the pointwise bound of the response,
and the lower bound is [ABK26, (2.16)] for an affine function.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling

variable {d : ℕ}

private theorem scalar_matVecMul (s : ℝ) (v : Vec d) :
    matVecMul (s • (1 : Mat d)) v = s • v := by
  change (s • (1 : Mat d)).mulVec v = s • v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem scalar_isUniformlyElliptic {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    {s : ℝ} (hs : 0 < s) : IsUniformlyElliptic U fun _ ↦ s • (1 : Mat d) :=
  ⟨fun _ _ ↦ memLp_const _, s, hs, ae_of_all _ fun _ ζ ↦ by
    rw [scalar_matVecMul, vecDot_smul_right, vecNormSq]⟩

/-- **AZ Lemma 5.3(a), the last identity**: for every rotated cube `Q` and `σ, σ' > 0`,
`𝔍(Q; σ' Id, σ) = (σ' - σ)² / (2 σ σ')`, and this is at most `(2/3) ϑ²` when
`|σ'/σ - 1| ≤ ϑ ≤ 1/4`. -/
theorem coarseJ_rotCube_scalar [NeZero d] {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (k : ℤ) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    coarseJ (rotCube R x k) (fun _ ↦ σ' • (1 : Mat d)) σ = (σ' - σ) ^ 2 / (2 * σ * σ') ∧
      ∀ ϑ : ℝ, |σ' / σ - 1| ≤ ϑ → ϑ ≤ 1 / 4 →
        (σ' - σ) ^ 2 / (2 * σ * σ') ≤ 2 / 3 * ϑ ^ 2 := by
  refine ⟨le_antisymm ?_ ?_, fun ϑ hϑ hϑ1 ↦ ?_⟩
  · have hU := rotCube_isDomain hR x k
    have : IsFiniteMeasure (volume.restrict (rotCube R x k)) :=
      isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
    refine LocalStability.modified_coarseJ_le_of_scalar_add_skew hU.1.measurableSet
      (ENNReal.toReal_pos (hU.1.measure_pos volume hU.2.2).ne' hU.2.1.measure_lt_top.ne).ne' hσ
      (scalar_isUniformlyElliptic hσ') (α := fun _ ↦ σ') (K := fun _ ↦ 0) (fun _ _ ↦ hσ')
      (fun _ _ ↦ by rw [neg_zero]; exact Matrix.transpose_zero) (fun _ _ ↦ (add_zero _).symm)
      fun _ _ ↦ ?_
    rw [show matrixNorm (0 : Mat d) = 0 by simp [matrixNorm], zero_pow two_ne_zero, add_zero,
      sub_sq_comm]
  · have hconv := isOpenBoundedConvexDomain_rotCube hR x k
    have hfin : IsFiniteMeasure (volumeMeasureOn (rotCube R x k)) :=
      hconv.isBoundedDomain.isFiniteMeasure_restrict_volume
    set U := rotCube R x k
    have hvol : (volume U).toReal ≠ 0 := (ENNReal.toReal_pos
      (hconv.isOpen.measure_pos volume (rotCube_isDomain hR x k).2.2).ne'
      (rotCube_isDomain hR x k).2.1.measure_lt_top.ne).ne'
    let e : Vec d := Pi.single 0 1
    have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot, Pi.single_apply]
    have he' : vecNorm e = 1 := by
      rw [← Real.sqrt_sq (vecNorm_nonneg e), vecNorm_sq_eq_vecNormSq, he, Real.sqrt_one]
    set w := H1Function.affineOnIsSobolevRegularDomain hconv.isSobolevRegularDomain e
    have hw : w.grad = fun _ ↦ e := funext fun y ↦
      H1Function.affineOnIsSobolevRegularDomain_grad hconv.isSobolevRegularDomain e y
    have havg (c : ℝ) : volumeAverage U (fun _ ↦ c) = c := by
      rw [volumeAverage, setIntegral_const, smul_eq_mul, Measure.real, inv_mul_cancel_left₀ hvol]
    have h := compare_vecNorm_fluxDefect_le (scalar_isUniformlyElliptic (U := U) hσ') hσ w
      fun φ ↦ by
        simp only [hw, scalar_matVecMul, Pi.zero_apply]
        rw [Algsuperdiff.Section4.Provider.Schauder.integral_vecDot_const_h10_eq_zero (σ' • e) φ,
          Algsuperdiff.Section4.Provider.Schauder.integral_vecDot_const_h10_eq_zero 0 φ, neg_zero]
    simp only [hw, scalar_matVecMul, ← sub_smul, vecDot_smul_right] at h
    rw [show volumeAverageVec U (fun _ ↦ (σ' - σ) • e) = (σ' - σ) • e from
      funext fun i ↦ havg _, TwoLevel.chain_vecNorm_smul, he', mul_one, havg,
      show vecDot e e = 1 from he, mul_one,
      ← Real.sqrt_mul (by have := coarseJ_nonneg U (fun _ ↦ σ' • (1 : Mat d)) σ; positivity)] at h
    rw [div_le_iff₀ (by positivity), ← sq_abs]
    calc
      _ ≤ √(2 * σ * coarseJ U (fun _ ↦ σ' • (1 : Mat d)) σ * σ') ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by
        rw [Real.sq_sqrt (by have := coarseJ_nonneg U (fun _ ↦ σ' • (1 : Mat d)) σ; positivity)]
        ring
  · obtain ⟨h1, h2⟩ := abs_le.1 hϑ
    set r := σ' / σ
    have hr : σ' = r * σ := (div_mul_cancel₀ σ' hσ.ne').symm
    have hr0 : 3 / 4 ≤ r := by linarith only [h1, hϑ1]
    have hsq : (r - 1) ^ 2 ≤ ϑ ^ 2 := sq_le_sq' h1 h2
    rw [show (σ' - σ) ^ 2 / (2 * σ * σ') = (r - 1) ^ 2 / (2 * r) by rw [hr]; field_simp,
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 / 3 * ϑ ^ 2 * (2 * (3 / 4)) := hsq.trans_eq (by ring)
      _ ≤ _ := by gcongr

end AnomalousScaling
