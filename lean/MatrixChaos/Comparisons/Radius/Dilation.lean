module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Spatial dilation for Theorem 5.1(iii) (`01-statements.tex:483`)

If `φ` is supported in `B(0, R)` then `y ↦ (2R)^{d/2} φ(2R y)` is supported in `B(0, 1/2)`,
and the (K2) kernel of this profile is `z ↦ k₀(2R z)`. The variance bounds for a support radius
`R` therefore follow from those for the radius `1/2` by the change of variables `x ↦ 2R x`,
applied to the noise and to the test field. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ R c : ℝ}

/-- The support radius in (K2) is positive, because `‖φ‖_{L²} = 1`. -/
theorem radius_pos_of_satisfiesK2Radius (h : SatisfiesK2Radius k₀ κ₀ φ R) : 0 < R := by
  obtain ⟨-, -, -, -, hsupp, hL2, -⟩ := h
  by_contra! hR
  rw [Metric.ball_eq_empty.2 hR, Set.subset_empty_iff, tsupport_eq_empty_iff] at hsupp
  simp [hsupp] at hL2

/-- Change of variables `x = c y` on `ℝ^d`. -/
theorem integral_eq_pow_mul_integral_dilate (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ x, f x = c ^ d * ∫ y, f (c • y) := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hc d)), smul_eq_mul,
    mul_inv_cancel_left₀ (pow_pos hc d).ne']

/-- The dilation which brings the support radius `R` to `1/2`. -/
theorem satisfiesK2_dilate (h : SatisfiesK2Radius k₀ κ₀ φ R) :
    SatisfiesK2 (fun z => k₀ ((2 * R) • z)) κ₀
      (fun y => √((2 * R) ^ d) * φ ((2 * R) • y)) := by
  have hR := radius_pos_of_satisfiesK2Radius h
  have hc : (0 : ℝ) < 2 * R := by positivity
  obtain ⟨hκ, hφ, hcs, hpos, hsupp, hL2, hk⟩ := h
  have hsq : √((2 * R) ^ d) * √((2 * R) ^ d) = (2 * R) ^ d :=
    Real.mul_self_sqrt (pow_nonneg hc.le d)
  refine ⟨hκ, contDiff_const.mul (hφ.comp (contDiff_const_smul _)),
    (hcs.comp_smul hc.ne').mul_left, fun z => mul_nonneg (Real.sqrt_nonneg _) (hpos _),
    ?_, ?_, fun z => ?_⟩
  · refine tsupport_mul_subset_right.trans fun y hy => ?_
    have hy' : (2 * R) • y ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_const_smul (2 * R)) hy
    have := mem_ball_zero_iff.1 (hsupp hy')
    rw [norm_smul, Real.norm_of_nonneg hc.le] at this
    exact mem_ball_zero_iff.2 (by nlinarith)
  · rw [← hL2, integral_eq_pow_mul_integral_dilate hc (fun z => φ z ^ 2), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hc.le d)]
  · dsimp only
    rw [hk, integral_eq_pow_mul_integral_dilate hc (fun y => φ y * φ (y - (2 * R) • z)),
      ← integral_const_mul ((2 * R) ^ d)]
    simp only [mul_mul_mul_comm _ (φ _), hsq, smul_sub]

/-- The dilated test field is again smooth, compactly supported, divergence-free and
nonzero. -/
theorem testField_dilate {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hc : c ≠ 0)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => v (c • y)) ∧ HasCompactSupport (fun y => v (c • y)) ∧
      (∀ x, (jacobian (fun y => v (c • y)) x).trace = 0) ∧ (fun y => v (c • y)) ≠ 0 := by
  refine ⟨hv.comp (contDiff_const_smul c), hvc.comp_smul hc, fun x => ?_, fun h => hv0 ?_⟩
  · have : jacobian (fun y => v (c • y)) x = c • jacobian v (c • x) := by
      ext i j
      simp [jacobian, fderiv_comp_smul]
    rw [this, trace_smul, hdiv, smul_zero]
  · funext x
    simpa only [smul_inv_smul₀ hc, Pi.zero_apply] using congrFun h (c⁻¹ • x)

/-- The variance of a spatial pairing under the change of variables `x = c y`. -/
theorem variance_pairing_dilate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (A : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) :
    variance (fun ω => ∫ x, v x ⬝ᵥ (A ω x *ᵥ e)) P =
      (c ^ d) ^ 2 * variance (fun ω => ∫ y, v (c • y) ⬝ᵥ (A ω (c • y) *ᵥ e)) P := by
  rw [← variance_const_mul]
  exact congrArg (variance · P)
    (funext fun ω => integral_eq_pow_mul_integral_dilate hc _)

end MatrixChaos.Comparisons
