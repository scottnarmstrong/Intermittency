module

public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
public import Homogenization.Sobolev.Foundations.AxisCube
import AZCondensed.Prelim.Necas.SineGraph

/-! # The constant-one Dirichlet Hessian estimate on an axis cube.

Adapted from `AnomalousScaling/Prelim/Shared/SineH2.lean`. The existing sine basis and eigenfunction
testing identity replace the independent basis and approximation development in the long version of
the paper.
-/

public section

open MeasureTheory Homogenization Real Set Filter
open scoped InnerProductSpace Topology Pointwise

namespace AZCondensed.Necas

variable {d : ℕ} {a : Vec d} {L : ℝ}

private theorem sine_eigenvalue_pairing (hL : 0 < L)
    (u : H10Function (axisCube a L)) {f : Vec d → ℝ}
    (hf : MemScalarL2 (axisCube a L) f)
    (hu : WeakPoissonEquationOn (axisCube a L) u.toH1Function f) (k : Fin d → ℕ) :
    (∫ x in axisCube a L, sineMode a L 0 k x * f x) =
      sineLambda L k * ∫ x in axisCube a L, sineMode a L 0 k x * u.toFun x := by
  have h := hu.h10 (isOpen_axisCube a L) hf (sineH10 hL k)
  simp only [sineH10_toFun, sineH10_grad, vecDot] at h
  simp_rw [mul_comm (f _) (sineMode _ _ _ _ _)] at h
  rw [← h, integral_finsetSum, sineLambda, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      _ = ∫ x in axisCube a L, sineFreq L k j * (sineMode a L (Pi.single j 1) k x * u.grad x j) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by ring
      _ = _ := by rw [integral_const_mul, integral_sineMode_mul_grad]; ring
  · intro j _
    exact (u.gradMemL2 j).integrable_mul ((memLp_sineMode a L (Pi.single j 1) k).const_mul _)

/-- The weak Dirichlet Hessian has unnormalized Frobenius norm at most
the unnormalized scalar forcing norm, by Parseval. -/
theorem exists_weakHessian_axisCube [NeZero d] (hL : 0 < L) (φ : H10Function (axisCube a L))
    {f : Vec d → ℝ} (hf : MemScalarL2 (axisCube a L) f)
    (hφ : WeakPoissonEquationOn (axisCube a L) φ.toH1Function f) :
    ∃ H : HasWeakHessianOn (axisCube a L) φ.toH1Function,
      ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 ≤ ∫ x in axisCube a L, f x ^ 2 := by
  set b := sineHilbertBasis a L hL with hb
  set F := (show MemLp f 2 (volume.restrict (axisCube a L)) from hf).toLp f with hF
  set Φ := (show MemLp φ.toH1Function.toFun 2 (volume.restrict (axisCube a L)) from
    φ.toH1Function.memL2).toLp _ with hΦ
  set c : (Fin d → ℕ) → ℝ := fun k => ⟪b k, F⟫_ℝ with hc
  set lam : (Fin d → ℕ) → ℝ := sineLambda L with hlam
  have hcoef : ∀ (k : Fin d → ℕ), ⟪b k, Φ⟫_ℝ = c k / lam k := by
    intro k
    have hlam0 : lam k ≠ 0 := (sineLambda_pos hL k).ne'
    rw [eq_div_iff hlam0, mul_comm]
    simp only [hc, hb, coe_sineHilbertBasis, hF, hΦ, inner_sineLp_toLp]
    rw [mul_left_comm, hlam, ← sine_eigenvalue_pairing hL φ hf hφ k]
  have hc2 : HasSum (fun k => c k ^ 2) (∫ x in axisCube a L, f x ^ 2) := by
    have h := b.hasSum_inner_mul_inner F F
    rw [hF, inner_toLp_eq_integral_mul] at h
    simp only [← sq] at h
    refine h.congr_fun fun k => ?_
    rw [real_inner_comm, ← sq, hc, hF]
  -- the second derivatives, as series in the differentiated modes
  set m : Fin d → Fin d → (Fin d → ℕ) → ℝ := fun i j k =>
    sineFreq L k i * sineFreq L k j / lam k with hm
  have hmsum : ∀ k, ∑ i, ∑ j, m i j k ^ 2 ≤ 1 := by
    intro k
    have h : ∑ i, ∑ j, m i j k ^ 2 = (lam k / lam k) ^ 2 := by
      simp only [hm, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hlam, sineLambda]
      rw [← sq]
    rw [h]
    exact pow_le_one₀ (div_nonneg (sineLambda_nonneg _ _)
      (sineLambda_nonneg _ _)) (div_self_le_one _)
  have hle : ∀ i j k, (c k * m i j k) ^ 2 ≤ c k ^ 2 := by
    intro i j k
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) (le_trans ?_ (hmsum k))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, m i j k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => m i j k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hsq : ∀ i j, Summable fun k => (c k * m i j k) ^ 2 := fun i j =>
    hc2.summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hle i j)
  have hmem : ∀ i j, Memℓp (fun k => c k * m i j k) 2 := fun i j =>
    memℓp_gen ((hsq i j).congr fun k => by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])
  set e : Fin d → Fin d → (Fin d → ℕ) → Lp ℝ 2 (volume.restrict (axisCube a L)) :=
    fun i j => sineLp a L (Pi.single i 1 + Pi.single j 1) with he
  have hon : ∀ i j, Orthonormal ℝ (e i j) := fun i j => orthonormal_sineLp a L hL _
  set G : Fin d → Fin d → Lp ℝ 2 (volume.restrict (axisCube a L)) := fun i j =>
    (hon i j).orthogonalFamily.linearIsometry ⟨_, hmem i j⟩ with hG
  have hGsum : ∀ i j, HasSum (fun k => (c k * m i j k) • e i j k) (G i j) := fun i j =>
    (hon i j).orthogonalFamily.hasSum_linearIsometry ⟨_, hmem i j⟩
  have hGnorm : ∀ i j, ‖G i j‖ ^ 2 = ∑' k, (c k * m i j k) ^ 2 := by
    intro i j
    rw [hG, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    exact tsum_congr fun k => by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hweak : ∀ i j, HasWeakPartialDerivOn (axisCube a L) j
      (fun x => φ.toH1Function.grad x i) (G i j) := by
    intro i j ψ hψ hψc hψs
    -- the derivatives of the test function
    set θ : Vec d → ℝ := fun x => fderiv ℝ ψ x (basisVec j) with hθ
    have hθsm : ContDiff ℝ (⊤ : ℕ∞) θ :=
      (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hθc : HasCompactSupport θ := hψc.fderiv_apply (𝕜 := ℝ) (basisVec j)
    have hθs : tsupport θ ⊆ axisCube a L := (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans hψs
    set θ' : Vec d → ℝ := fun x => fderiv ℝ θ x (basisVec i) with hθ'
    have hθ'mem : MemLp θ' 2 (volume.restrict (axisCube a L)) :=
      (((hθsm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hθc.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict _
    have hψmem : MemLp ψ 2 (volume.restrict (axisCube a L)) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict _
    have hibp : ∀ k, ∫ x in axisCube a L, sineMode a L 0 k x * θ' x =
        sineFreq L k i * sineFreq L k j *
          ∫ x in axisCube a L, sineMode a L (Pi.single i 1 + Pi.single j 1) k x * ψ x := by
      intro k
      have h₁ := HasWeakGradientOn.of_contDiff (U := axisCube a L)
        ((contDiff_sineMode a L 0 k).of_le (by simp)) i θ hθsm hθc hθs
      have h₂ := HasWeakGradientOn.of_contDiff (U := axisCube a L)
        ((contDiff_sineMode a L (Pi.single i 1) k).of_le (by simp)) j ψ hψ hψc hψs
      simp only [fderiv_sineMode, zero_add, mul_assoc, integral_const_mul] at h₁ h₂
      rw [h₁, h₂]
      ring
    have hco : ∀ k, ⟪Φ, b k⟫_ℝ * ⟪b k, hθ'mem.toLp θ'⟫_ℝ =
        ⟪(c k * m i j k) • e i j k, hψmem.toLp ψ⟫_ℝ := by
      intro k
      rw [real_inner_comm, hcoef k, real_inner_smul_left]
      simp only [hb, he, coe_sineHilbertBasis, inner_sineLp_toLp, hibp, hm]
      ring
    have hpair : ⟪Φ, hθ'mem.toLp θ'⟫_ℝ = ⟪G i j, hψmem.toLp ψ⟫_ℝ := by
      refine (b.hasSum_inner_mul_inner Φ (hθ'mem.toLp θ')).unique ?_
      refine HasSum.congr_fun ?_ hco
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (hψmem.toLp ψ)] using
        (hGsum i j).mapL (innerSL ℝ (hψmem.toLp ψ))
    rw [← Lp.toLp_coeFn (G i j) (Lp.memLp _), hΦ, inner_toLp_eq_integral_mul,
      inner_toLp_eq_integral_mul] at hpair
    have h := φ.toH1Function.hasWeakGradient i θ hθsm hθc hθs
    change ∫ x in axisCube a L, φ.toH1Function.grad x i * θ x = _
    rw [← hpair, h, neg_neg]
  refine ⟨⟨fun i j => G i j, fun i j => Lp.memLp _, hweak⟩, ?_⟩
  have hH : ∀ i j, ‖(⟨fun i j => G i j, fun i j => Lp.memLp _, hweak⟩ :
      HasWeakHessianOn (axisCube a L) φ.toH1Function).hessCoordToScalarL2 i j‖ ^ 2 =
        ∑' k, (c k * m i j k) ^ 2 := fun i j => by
    rw [← hGnorm]
    exact congrArg (fun u => ‖u‖ ^ 2) (Lp.toLp_coeFn (G i j) (Lp.memLp _))
  simp only [hH]
  simp only [← Summable.tsum_finsetSum fun j (_ : j ∈ Finset.univ) => hsq _ j]
  rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsq i j, ← hc2.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_sum fun i _ => summable_sum fun j _ => hsq i j) hc2.summable
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (hmsum k)


end AZCondensed.Necas
