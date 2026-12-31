module

public import AnomalousScaling.Exports.LagrangianP2Reg

/-!
# One dyadic step of the Campanato iteration of Lemma 5.1 (`05-peclet.tex:16-17`)

For a weak solution `v` of `-∇·(Id + b)∇v = 0` with `b` skew-valued, the normalized energy
`E(t) = (⨍_{B_t(z)} |∇v|²)^{1/2}` on Euclidean balls satisfies
`E(r/2) ≤ (1 + 2^{d/2} δ) E(r)`, where `δ` bounds `|b − b(z)|` on `B_r(z)`: harmonic replacement `w`
of `v` on `B_r(z)`, the constant skew matrix `b(z)` drops out of the weak form, energy comparison
`‖∇(v−w)‖ ≤ δ ‖∇v‖`, and monotonicity of `⨍_{B_t}|∇w|²` for harmonic `w`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The Hilbert-space operator norm is at most `matrixOperatorNorm`. -/
theorem ligrad_applyMat_norm_le [NeZero d] (A : Mat d) :
    ‖HilbertVec.applyMat A‖ ≤ matrixOperatorNorm A :=
  HilbertVec.opNorm_applyMat_le_of_vec_bound (matrixOperatorNorm_nonneg A) fun ξ ↦ by
    simpa only [vecNormSq] using vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq A ξ

/-- Energy comparison with the harmonic replacement: if `h = u + ρ` is weakly harmonic on a ball
`B`, `ρ ∈ H¹₀(B)`, and `u` solves `-∇·(Id + c)∇u = 0` in `B` with `c` measurable and
`‖c‖ ≤ δ` a.e. on `B`, then `‖∇ρ‖_{L²(B)} ≤ δ ‖∇u‖_{L²(B)}`. -/
theorem ligrad_replacement_energy_le {B : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn B)]
    {c : Vec d → Mat d} {δ : ℝ} (hc : Measurable c) (hδ : 0 ≤ δ)
    (hcδ : ∀ᵐ x ∂volume.restrict B, ‖HilbertVec.applyMat (c x)‖ ≤ δ)
    {u h : H1Function B} {ρ : H10Function B}
    (hu : IsDivFormWeakSolutionOn (fun x ↦ 1 + c x) B u 0)
    (hh : IsWeaklyHarmonicOn B h) (hgrad : ∀ x, h.grad x = u.grad x + ρ.toH1Function.grad x) :
    Real.sqrt (∫ x in B, vecNormSq (ρ.toH1Function.grad x) ∂volume) ≤
      δ * Real.sqrt (∫ x in B, vecNormSq (u.grad x) ∂volume) := by
  have hU : MemVectorL2 B u.grad := u.grad_memVectorL2
  have hR : MemVectorL2 B ρ.toH1Function.grad := ρ.toH1Function.grad_memVectorL2
  have hca : CoefficientIdentityDistanceLE B (fun x ↦ 1 + c x) δ := by
    filter_upwards [hcδ] with x hx
    simpa using hx
  have hmeas : Measurable fun x ↦ 1 + c x := measurable_const.add hc
  have hP : MemVectorL2 B (fun x ↦ matVecMul (c x) (u.grad x)) := by
    simpa using memVectorL2_coefficientSubIdentity_mul hmeas.aemeasurable hca hU
  have hweak := hu ρ
  have hUR : IntegrableOn (fun x ↦ vecDot (u.grad x) (ρ.toH1Function.grad x)) B :=
    integrableOn_vecDot_of_memVectorL2 hU hR
  have hPR : IntegrableOn (fun x ↦ vecDot (matVecMul (c x) (u.grad x))
      (ρ.toH1Function.grad x)) B := integrableOn_vecDot_of_memVectorL2 hP hR
  have hRR : IntegrableOn (fun x ↦ vecDot (ρ.toH1Function.grad x) (ρ.toH1Function.grad x)) B :=
    integrableOn_vecDot_of_memVectorL2 hR hR
  have h1 : ∀ w : Vec d, matVecMul (1 : Mat d) w = w := fun w ↦ by
    funext i; simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]
  simp only [add_matVecMul, vecDot_add_left, h1, Pi.zero_apply, vecDot_zero_left, integral_zero,
    neg_zero] at hweak
  rw [integral_add hUR hPR] at hweak
  have hharm := hh ρ
  simp only [hgrad, vecDot_add_left] at hharm
  rw [integral_add hUR hRR] at hharm
  have hid : (∫ x in B, vecNormSq (ρ.toH1Function.grad x) ∂volume) =
      ∫ x in B, vecDot (matVecMul (c x) (u.grad x)) (ρ.toH1Function.grad x) ∂volume := by
    simp only [vecNormSq] at hharm ⊢
    linarith
  have hcs := abs_integral_vecDot_le_sqrt_energy_mul_sqrt_energy hP hR
  have hP2 := sqrt_integral_vecNormSq_coefficientSubIdentity_mul_le_of_measurable hmeas hca hδ hU
  simp only [add_sub_cancel_left] at hP2
  set X := Real.sqrt (∫ x in B, vecNormSq (ρ.toH1Function.grad x) ∂volume)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hXX : X ^ 2 = ∫ x in B, vecNormSq (ρ.toH1Function.grad x) ∂volume :=
    Real.sq_sqrt (integral_nonneg fun x ↦ vecNormSq_nonneg _)
  have hA : X ^ 2 ≤ (δ * Real.sqrt (∫ x in B, vecNormSq (u.grad x) ∂volume)) * X := by
    rw [hXX, hid]
    exact (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right hP2 hX0))
  refine le_of_not_gt fun hlt ↦ ?_
  nlinarith [mul_pos (lt_of_le_of_lt (mul_nonneg hδ (Real.sqrt_nonneg _)) hlt) (lt_of_le_of_lt
    (mul_nonneg hδ (Real.sqrt_nonneg _)) hlt)]

/-- **One dyadic step** (`05:16-17`): `E(r/2) ≤ (1 + 2^{d/2} δ) E(r)` for the normalized gradient
energy `E` of a weak solution of `-∇·(Id + b)∇v = 0` on `B_r(z) ⊆ U`, `b(z)` skew and
`‖b − b(z)‖ ≤ δ` on `B_r(z)`. -/
theorem ligrad_step [NeZero d] {U : Set (Vec d)} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hsub : euclideanBall z r ⊆ U) {b : Vec d → Mat d} (hb : Measurable b)
    (hz : matTranspose (b z) = -b z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbδ : ∀ x ∈ euclideanBall z r, ‖HilbertVec.applyMat (b x - b z)‖ ≤ δ)
    {v : H1Function U} (hv : IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) U v 0) :
    vectorNormalizedL2On (euclideanBall z (r / 2)) v.grad ≤
      (1 + δ * (1 / 2 : ℝ) ^ (-(d : ℝ) / 2)) * vectorNormalizedL2On (euclideanBall z r) v.grad := by
  set W := euclideanBall z r with hW
  set V := euclideanBall z (r / 2) with hV
  have hr2 : 0 < r / 2 := by positivity
  let u : H1Function W := v.restrict (isOpen_euclideanBall z r) hsub
  have hu : IsDivFormWeakSolutionOn (fun x ↦ 1 + (b x - b z)) W u 0 := by
    intro φ
    have h := integral_vecDot_matVecMul_sub_const_eq_of_skew (U := W) (fun x ↦ 1 + b x) hz u φ
    have h' := isDivFormWeakSolutionOn_restrict (isOpen_euclideanBall z r) hsub hv φ
    have e : ∀ x, (1 : Mat d) + (b x - b z) = (1 + b x) - b z := fun x ↦ by abel
    simp only [e]
    rw [h]
    exact h'
  have : IsFiniteMeasure (volumeMeasureOn W) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z r
  have hWpos : 0 < (volume W).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hr))
  have hVpos : 0 < (volume V).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hr2))
  have hVW : V ⊆ W := euclideanBall_subset_euclideanBall hr2.le (by linarith only [hr])
  obtain ⟨h, ρ, hh, -, hgrad, hdir⟩ := exists_unitHarmonicReplacement_euclideanBall z hr u
  have hR : MemVectorL2 W ρ.toH1Function.grad := ρ.toH1Function.grad_memVectorL2
  have hH : MemVectorL2 W h.grad := h.grad_memVectorL2
  have hU : MemVectorL2 W u.grad := u.grad_memVectorL2
  have hRV : MemVectorL2 V ρ.toH1Function.grad := hR.mono_measure (Measure.restrict_mono hVW le_rfl)
  have hHV : MemVectorL2 V h.grad := hH.mono_measure (Measure.restrict_mono hVW le_rfl)
  have htri : vectorNormalizedL2On V u.grad ≤
      vectorNormalizedL2On V h.grad + vectorNormalizedL2On V ρ.toH1Function.grad := by
    have hbase := vectorNormalizedL2On_sub_le hHV hRV
    have heq : (fun x ↦ h.grad x - ρ.toH1Function.grad x) = u.grad := by
      funext x; rw [hgrad x]; abel
    rwa [heq] at hbase
  have hhmono : vectorNormalizedL2On V h.grad ≤ vectorNormalizedL2On W h.grad :=
    vectorNormalizedL2On_grad_mono_euclideanBall hr hr2 (by linarith only [hr]) h hh
  have hρV : vectorNormalizedL2On V ρ.toH1Function.grad ≤
      (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) * vectorNormalizedL2On W ρ.toH1Function.grad := by
    have hbase := vectorNormalizedL2On_le_of_subset hVW hWpos hVpos
      (memHilbertVectorL2_hilbertifyVecField hR)
    rwa [sqrt_volume_ratio_half_euclideanBall z hr] at hbase
  have hcomp : vectorNormalizedL2On W ρ.toH1Function.grad ≤ δ * vectorNormalizedL2On W u.grad := by
    have h0 := ligrad_replacement_energy_le (B := W) (hb.sub measurable_const) hδ
      ((ae_restrict_iff' (isOpen_euclideanBall z r).measurableSet).2 (Filter.Eventually.of_forall hbδ))
      hu hh hgrad
    rw [sqrt_integral_vecNormSq_eq_sqrt_volume_mul_vectorNormalizedL2On hWpos hR,
      sqrt_integral_vecNormSq_eq_sqrt_volume_mul_vectorNormalizedL2On hWpos hU] at h0
    have hs := Real.sqrt_pos.2 hWpos
    nlinarith
  have hhu : vectorNormalizedL2On W h.grad ≤ vectorNormalizedL2On W u.grad := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [euclideanNorm_sq, vecNormSq] using hdir
  have hq : 0 ≤ (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  calc vectorNormalizedL2On V v.grad = vectorNormalizedL2On V u.grad := rfl
    _ ≤ vectorNormalizedL2On W h.grad + (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) *
        vectorNormalizedL2On W ρ.toH1Function.grad := htri.trans (add_le_add hhmono hρV)
    _ ≤ vectorNormalizedL2On W u.grad + (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) *
        (δ * vectorNormalizedL2On W u.grad) :=
      add_le_add hhu (mul_le_mul_of_nonneg_left hcomp hq)
    _ = _ := by rw [show u.grad = v.grad from rfl]; ring

end LagrangianIntermittency
