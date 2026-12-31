module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Exports.IndicatorTest
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Local.Base.Comparison

/-! Proof of `IntermittentField.localComparison_harmonic`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(3): harmonic approximation. -/
theorem localComparison_harmonic (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (x : Vec d) (k : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x k) a →
    ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d)) →
    ∀ σ : ℝ, 0 < σ →
    ∀ w : H1Function (cube x k), IsDivFormWeakSolutionOn a (cube x k) w 0 →
    ∀ v : H1Function (cube x k), IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x k) v 0 →
      (∃ w₀ : H10Function (cube x k), w₀.toH1Function.toFun =ᵐ[volume.restrict (cube x k)]
        fun p ↦ v.toFun p - w.toFun p) →
    ∀ x' : Vec d, cube x' (k - 3) ⊆ cube x k →
      haveI : NeZero d := ⟨by omega⟩
      (3 : ℝ) ^ (-k) * normalizedL2On (cube x k) (fun p ↦ w.toFun p - v.toFun p) +
          Book.Ch02.vecNorm (volumeAverageVec (cube x' (k - 3)) w.grad -
            volumeAverageVec (cube x' (k - 3)) v.grad) ≤
        C * homogErrorS (1 / 16) 1 x k a σ *
          ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x k)
            fun p ↦ vecNormSq (w.grad p)))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, hcompare⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  obtain ⟨J, hJ, htest⟩ := Exports.exists_indicator_test_subcube d
  refine ⟨(1 + J) * K, ?_⟩
  intro x k a ha ν hν hsym σ hσ w hw v hv htrace x' hQV
  let V := cube x k
  let Q := cube x' (k - 3)
  change Q ⊆ V at hQV
  let E := homogErrorS (1 / 16) 1 x k a σ
  let X := (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage V
    fun p ↦ vecNormSq (w.grad p)))
  let B := K * E * X
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hK.le
    (homogErrorS_nonneg (by norm_num) 1 x k a σ)) (by dsimp [X]; positivity)
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hc := hcompare 1 hR x k a
  generalize hrot : rotCube (1 : Mat d) x k = W at hc
  have hW : W = cube x k := hrot.symm.trans (compare_rotCube_one x k)
  clear hrot
  subst W
  obtain ⟨z, hz⟩ := htrace
  have hz' : (-z).toH1Function.toFun =ᵐ[volume.restrict V] (fun p ↦ w.toFun p - v.toFun p) := by
    filter_upwards [hz] with p hp
    change (-1 : ℝ) * z.toH1Function.toFun p = _
    rw [hp, neg_one_mul, neg_sub]
  have hzero := FirstOrder.foGood_fracSeminorm_zero (d := d) (1 / 8) V
  obtain ⟨hL2, hpair⟩ := hc ha ν hν hsym σ hσ 0 MemLp.zero
    (hzero ▸ ENNReal.zero_ne_top) w v hw ((localBase_isDivFormWeakSolutionOn_smul_iff hσ v).2 hv)
    ⟨-z, hz'⟩ B (by
      rw [hzero, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero]
      dsimp [B, X, E]
      ring)
  -- Choose the test direction parallel to the difference of the mean gradients.
  let D := volumeAverageVec Q w.grad - volumeAverageVec Q v.grad
  suffices hD : Book.Ch02.vecNorm D ≤ B * J by
    exact (add_le_add hL2 hD).trans_eq (by dsimp [B, E, X]; ring)
  by_cases hD0 : Book.Ch02.vecNorm D = 0
  · rw [hD0]
    exact mul_nonneg hB hJ.le
  let η := (Book.Ch02.vecNorm D)⁻¹ • D
  have hDpos : 0 < Book.Ch02.vecNorm D :=
    lt_of_le_of_ne (Book.Ch02.vecNorm_nonneg _) (Ne.symm hD0)
  have hη : Book.Ch02.vecNorm η ≤ 1 := by
    change Book.Ch02.vecNorm ((Book.Ch02.vecNorm D)⁻¹ • D) ≤ 1
    rw [TwoLevel.twoRem_vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr hDpos.le),
      inv_mul_cancel₀ hD0]
  have hdot : vecDot D η = Book.Ch02.vecNorm D := by
    change vecDot D ((Book.Ch02.vecNorm D)⁻¹ • D) = _
    rw [vecDot_smul_right, ← show vecNormSq D = vecDot D D from rfl,
      ← Book.Ch02.vecNorm_sq_eq_vecNormSq]
    field_simp
  let M : ℝ := 3 ^ (3 * d)
  let ψ : Vec d → Vec d := fun p ↦ (Q.indicator (fun _ ↦ M) p - 1) • η
  obtain ⟨hψL2, hψfin, hψnorm⟩ := htest x x' k hQV η hη
  have hpairη := hpair ψ hψL2 hψfin
  have hbound : |volumeAverage V (fun p ↦ vecDot (w.grad p - v.grad p) (ψ p))| ≤ B * J := by
    refine (hpairη.trans (mul_le_mul_of_nonneg_left hψnorm (by positivity))).trans_eq ?_
    have hscale : (3 : ℝ) ^ ((k : ℝ) / 4) * (3 : ℝ) ^ (-((k : ℝ) / 4)) = 1 := by
      rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
    calc
      _ = B * J * ((3 : ℝ) ^ ((k : ℝ) / 4) * (3 : ℝ) ^ (-((k : ℝ) / 4))) := by ring
      _ = B * J := by rw [hscale, mul_one]
  have hVdom := (compare_cube_domain x k).1
  have hQm : MeasurableSet Q := (compare_cube_domain x' (k - 3)).1.isOpen.measurableSet
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x k).2.2.1
  have hVvol : 0 < (volume V).toReal := by
    change 0 < (volume (cube x k)).toReal
    rw [(compare_cube_domain x k).2.2.2]
    positivity
  have hvol : M * (volume Q).toReal = (volume V).toReal := by
    change M * (volume (cube x' (k - 3))).toReal = (volume (cube x k)).toReal
    rw [(compare_cube_domain x' (k - 3)).2.2.2, (compare_cube_domain x k).2.2.2,
      (compare_three_zpow k).2.2.1, div_pow]
    dsimp [M]
    rw [pow_mul, show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num]
    field_simp
  let G : Vec d → Vec d := fun p ↦ w.grad p - v.grad p
  let f : Vec d → ℝ := fun p ↦ vecDot (G p) η
  have hG : MemVectorL2 V G := w.grad_memVectorL2.sub v.grad_memVectorL2
  have hfi : IntegrableOn f V := integrableOn_vecDot_of_memVectorL2 hG (memLp_const η)
  have hcoord (i : Fin d) : IntegrableOn (fun p ↦ G p i) V :=
    (memScalarL2_coord_of_memVectorL2 hG i).integrable (by norm_num)
  have hGae : z.toH1Function.grad =ᵐ[volume.restrict V] fun p ↦ -G p := by
    have hg := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hVdom.isOpen
      (u := z.toH1Function) (v := v + -w) (hz.trans (.of_forall fun p ↦ by
        simp only [H1Function.add_toFun, H1Function.neg_toFun, sub_eq_add_neg]))
    filter_upwards [hg] with p hp
    change z.toH1Function.grad p = -(w.grad p - v.grad p)
    rw [hp, H1Function.add_grad, H1Function.neg_grad, neg_sub, sub_eq_add_neg]
  have hmean (i : Fin d) : ∫ p in V, G p i = 0 := by
    have hzi := congrFun (H1Function.integral_eq_zero_of_averageGradient_eq_zero z.toH1Function
      hVvol.ne' (z.averageGradient_eq_zero_of_isSobolevRegularDomain hVdom.isSobolevRegularDomain)) i
    have hq : (∫ p in V, z.toH1Function.grad p i) = ∫ p in V, -(G p i) :=
      integral_congr_ae (hGae.mono fun p hp ↦ congrFun hp i)
    rw [hq, integral_neg] at hzi
    exact neg_eq_zero.mp hzi
  have hfmean : ∫ p in V, f p = 0 := by
    change (∫ p in V, ∑ i, G p i * η i) = 0
    rw [integral_finsetSum _ (fun i _ ↦ (hcoord i).mul_const (η i))]
    simp only [integral_mul_const, hmean, zero_mul, Finset.sum_const_zero]
  have htestEq : (fun p ↦ vecDot (G p) (ψ p)) =
      (fun p ↦ Q.indicator (fun q ↦ M * f q) p - f p) := by
    funext p
    change vecDot (G p) ((Q.indicator (fun _ ↦ M) p - 1) • η) = _
    rw [vecDot_smul_right, sub_mul, one_mul]
    by_cases hp : p ∈ Q
    · simp only [Set.indicator_of_mem hp, f]
    · simp only [Set.indicator_of_notMem hp, zero_mul, f]
  -- The constant part of the test pairs to zero. The volume ratio normalizes its indicator part.
  have hnormalized : volumeAverage V (fun p ↦ vecDot (G p) (ψ p)) = volumeAverage Q f := by
    rw [htestEq]
    unfold volumeAverage
    rw [integral_sub ((hfi.const_mul M).indicator hQm) hfi, hfmean, sub_zero,
      integral_indicator hQm, Measure.restrict_restrict hQm, Set.inter_eq_left.mpr hQV, integral_const_mul]
    rw [← hvol] at hVvol ⊢
    have hM : M ≠ 0 := by positivity
    have hQvol : (volume Q).toReal ≠ 0 := fun h ↦ hVvol.ne' (by rw [h, mul_zero])
    field_simp
  have hDavg : volumeAverageVec Q G = D := by
    funext i
    change volumeAverage Q (fun p ↦ w.grad p i - v.grad p i) =
      volumeAverage Q (fun p ↦ w.grad p i) - volumeAverage Q (fun p ↦ v.grad p i)
    have hw' : IntegrableOn (fun p ↦ w.grad p i) V := (w.grad_memL2 i).integrable (by norm_num)
    have hv' : IntegrableOn (fun p ↦ v.grad p i) V := (v.grad_memL2 i).integrable (by norm_num)
    exact volumeAverage_sub (hw'.mono_set hQV) (hv'.mono_set hQV)
  have hfQ : volumeAverage Q f = Book.Ch02.vecNorm D := by
    change volumeAverage Q (fun p ↦ vecDot (G p) η) = _
    rw [volumeAverage_vecDot_right G η (fun i ↦ (hcoord i).mono_set hQV)]
    change vecDot (volumeAverageVec Q G) η = _
    rw [hDavg, hdot]
  change |volumeAverage V (fun p ↦ vecDot (G p) (ψ p))| ≤ B * J at hbound
  rwa [hnormalized, hfQ, abs_of_nonneg hDpos.le] at hbound

end

end IntermittentField.Provider
