module

public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.Radius.Dilation
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.variance_sepChaos_lower_bound
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.variance_sepChaos_lower_bound_of_radius`: Theorem 5.1(iii) for item (i).
The dilated noise `X_t(2R x)` is the noise of the kernel `k₀(2R ·)`, which satisfies (K2) with
support radius `1/2`, and its chaos is `E_t(2R x)`; apply Theorem 5.1(i) to it and to the test field
`v(2R ·)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem variance_sepChaos_lower_bound_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ R) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) := by
  have hc : (0 : ℝ) < 2 * R := by
    have := Comparisons.radius_pos_of_satisfiesK2Radius hk₀
    positivity
  have hcd : (0 : ℝ) < (2 * R) ^ d := pow_pos hc d
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have hX' : IsSepNoise P (fun t ω x => X t ω ((2 * R) • x)) (1 / 2) (1 / 2)
      (fun z => k₀ ((2 * R) • z)) :=
    { measurable := fun t x => hX.measurable t _
      gaussian := hg.comp_right fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (p.1, (2 * R) • p.2)
      centred := fun t x => hX.centred t _
      continuous := fun ω x => hX.continuous ω _
      traceless := fun t ω x => hX.traceless t ω _
      cov := fun t t' x y i j k l => by
        rw [hX.cov]
        simp only [kernelK, ← smul_sub, smul_comm (Real.exp _)] }
  have hE'' : IsJointVersion hX' β (fun t ω x => E' t ω ((2 * R) • x)) := by
    refine ⟨fun t => (hE'.1 t).comp
      (measurable_fst.prodMk (measurable_snd.const_smul (2 * R))), fun t x => ?_⟩
    rw [← (sepChaos_spec hX' β t x).2 _ (sepChaos_spec hX β t ((2 * R) • x)).1]
    exact hE'.2 t _
  obtain ⟨hv', hvc', hdiv', hv0'⟩ := Comparisons.testField_dilate hc.ne' hv hvc hdiv hv0
  have h := MatrixChaos.variance_sepChaos_lower_bound hd hβ
    (Comparisons.satisfiesK2_dilate hk₀) hX' hE'' he hv' hvc' hdiv' hv0'
  have hker (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
      (∫ x, ∫ y, k₀ (Real.exp s • (x - y)) * (v x ⬝ᵥ (A *ᵥ v y))) =
        ((2 * R) ^ d) ^ 2 * ∫ x, ∫ y, k₀ ((2 * R) • Real.exp s • (x - y)) *
          (v ((2 * R) • x) ⬝ᵥ (A *ᵥ v ((2 * R) • y))) := by
    rw [Comparisons.integral_eq_pow_mul_integral_dilate hc, sq, mul_assoc,
      ← integral_const_mul ((2 * R) ^ d)
        (fun x => ∫ y, k₀ ((2 * R) • Real.exp s • (x - y)) *
          (v ((2 * R) • x) ⬝ᵥ (A *ᵥ v ((2 * R) • y))))]
    refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
    dsimp only
    rw [Comparisons.integral_eq_pow_mul_integral_dilate hc]
    simp only [← smul_sub, smul_comm (Real.exp s)]
  refine ⟨fun t ht => ?_, fun hβd Z hZ hlim => ?_⟩
  · obtain ⟨hle, hpos⟩ := h.1 t ht
    simp only [hker, intervalIntegral.integral_const_mul,
      Comparisons.variance_pairing_dilate P hc v (E' t), mul_left_comm (β ^ 2)]
    exact ⟨mul_le_mul_of_nonneg_left hle (sq_nonneg _), mul_pos (pow_pos hcd 2) hpos⟩
  · have hlim' : Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω =>
        (∫ x, v ((2 * R) • x) ⬝ᵥ (E' t ω ((2 * R) • x) *ᵥ e)) - ((2 * R) ^ d)⁻¹ * Z ω) 2 P)
        atTop (𝓝 0) := by
      have heq (t : ℝ≥0) : (fun ω =>
          (∫ x, v ((2 * R) • x) ⬝ᵥ (E' t ω ((2 * R) • x) *ᵥ e)) - ((2 * R) ^ d)⁻¹ * Z ω) =
          ((2 * R) ^ d)⁻¹ • fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω := by
        funext ω
        rw [Pi.smul_apply, smul_eq_mul, mul_sub,
          Comparisons.integral_eq_pow_mul_integral_dilate hc
            (fun x => v x ⬝ᵥ (E' t ω x *ᵥ e)), inv_mul_cancel_left₀ hcd.ne']
      simp only [heq, eLpNorm_const_smul]
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr enorm_ne_top)
    have hZ' := h.2 hβd _ (hZ.const_mul _) hlim'
    rw [variance_const_mul] at hZ'
    exact pos_of_mul_pos_right hZ' (sq_nonneg _)

end MatrixChaos.Provider
