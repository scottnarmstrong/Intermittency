module

public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.triadicE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.Radius.Dilation
import MatrixChaos.Frozen.variance_triadic_lower_bound
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.variance_triadic_lower_bound_of_radius`: Theorem 5.1(iii) for item (ii).
The dilated fields `X_k(2R x)` are triadic fields of the kernel `k₀(2R ·)`, which satisfies (K2)
with support radius `1/2` and the same `κ₀`; `m_β` and `α_β^disc` are unchanged, so `β₁` of Theorem
5.1(ii) serves every radius. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem variance_triadic_lower_bound_of_radius (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (R : ℝ) (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2Radius k₀ κ₀ φ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
          (∀ x, (jacobian v x).trace = 0) → v ≠ 0 →
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          0 < variance (fun ω => ∫ x, v x ⬝ᵥ
            (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ∧
          (∀ N : ℕ, variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤
            variance (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) P) ∧
          ∀ Z : Ω → ℝ, MemLp Z 2 P →
            Tendsto (fun N : ℕ => eLpNorm
              (fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω) 2 P) atTop (𝓝 0) →
            variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤ variance Z P := by
  obtain ⟨β₁, hβ₁, H⟩ := MatrixChaos.variance_triadic_lower_bound hd κ₀
  refine ⟨β₁, hβ₁, fun R k₀ φ hk Ω _ P _ X hX hXm β hβ0 hβ => ?_⟩
  have hc : (0 : ℝ) < 2 * R := by
    have := Comparisons.radius_pos_of_satisfiesK2Radius hk
    positivity
  have hcd : (0 : ℝ) < (2 * R) ^ d := pow_pos hc d
  let X' : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ω x => X k ω ((2 * R) • x)
  have hg : Measurable fun (f : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) x =>
      f ((2 * R) • x) :=
    .of_eval fun _ => measurable_pi_apply _
  have hgauss (k : ℕ) : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun (x : EuclideanSpace ℝ (Fin d)) ω => X k ω x) P := hX.gaussian k
  have hX' : IsTriadicNoise P X' (1 / 2) (1 / 2) (fun z => k₀ ((2 * R) • z)) :=
    { indep := hX.indep.comp _ fun _ => hg
      gaussian := fun k => (hgauss k).comp_right fun x : EuclideanSpace ℝ (Fin d) => (2 * R) • x
      centred := fun k x => hX.centred k _
      stationary := fun k z => by
        simpa only [Function.comp_def, ← smul_add] using
          (hX.stationary k ((2 * R) • z)).comp hg
      traceless := fun k ω x => hX.traceless k ω _
      cov := fun k x y i j i' j' => by
        simp only [X', hX.cov, ← smul_sub, smul_comm ((3 : ℝ) ^ k)] }
  have hXm' (k : ℕ) : Measurable (Function.uncurry (X' k)) :=
    (hXm k).comp (measurable_fst.prodMk (measurable_snd.const_smul (2 * R)))
  have hm : mBeta P X' β = mBeta P X β := by simp only [mBeta, X', smul_zero]
  have hα : alphaDisc P X' β = alphaDisc P X β := by simp only [alphaDisc, hm, X', smul_zero]
  have hE (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      triadicE P X' β N ω x = triadicE P X β N ω ((2 * R) • x) := by
    simp only [triadicE, hm, X']
  have h := H _ _ (Comparisons.satisfiesK2_dilate hk) P X' hX' hXm' β hβ0 hβ
  rw [hm, hα] at h
  refine ⟨h.1, fun v hv hvc hdiv hv0 e he => ?_⟩
  obtain ⟨hv', hvc', hdiv', hv0'⟩ := Comparisons.testField_dilate hc.ne' hv hvc hdiv hv0
  obtain ⟨h0, hN, hZ⟩ := h.2 _ hv' hvc' hdiv' hv0' e he
  simp only [hE] at hN hZ
  rw [Comparisons.variance_pairing_dilate P hc v
    (fun ω x => (mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x))]
  refine ⟨mul_pos (pow_pos hcd 2) h0, fun N => ?_, fun Z hZ2 hlim => ?_⟩
  · rw [Comparisons.variance_pairing_dilate P hc v (triadicE P X β N)]
    exact mul_le_mul_of_nonneg_left (hN N) (sq_nonneg _)
  · have hlim' : Tendsto (fun N : ℕ => eLpNorm (fun ω =>
        (∫ x, v ((2 * R) • x) ⬝ᵥ (triadicE P X β N ω ((2 * R) • x) *ᵥ e)) -
          ((2 * R) ^ d)⁻¹ * Z ω) 2 P) atTop (𝓝 0) := by
      have heq (N : ℕ) : (fun ω =>
          (∫ x, v ((2 * R) • x) ⬝ᵥ (triadicE P X β N ω ((2 * R) • x) *ᵥ e)) -
            ((2 * R) ^ d)⁻¹ * Z ω) =
          ((2 * R) ^ d)⁻¹ • fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω := by
        funext ω
        rw [Pi.smul_apply, smul_eq_mul, mul_sub,
          Comparisons.integral_eq_pow_mul_integral_dilate hc
            (fun x => v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)), inv_mul_cancel_left₀ hcd.ne']
      simp only [heq, eLpNorm_const_smul]
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr enorm_ne_top)
    have hle := hZ _ (hZ2.const_mul _) hlim'
    rw [variance_const_mul, inv_pow] at hle
    exact (le_inv_mul_iff₀ (pow_pos hcd 2)).1 hle

end MatrixChaos.Provider
