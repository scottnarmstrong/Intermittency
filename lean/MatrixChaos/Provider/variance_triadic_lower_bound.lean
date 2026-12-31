module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.triadicE
public import MatrixChaos.Frozen.Defs.alphaDisc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import MatrixChaos.Triadic.Var.Bounds
import MatrixChaos.Triadic.Var.SpatialCovariance
import MatrixChaos.Provider.exists_beta0_triadic
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.variance_triadic_lower_bound`: Theorem 5.1(ii), (e.cmp.div.disc): for small `|β|` the
variance `Var(∫ v · (m_β⁻¹ e^{β X_0} e))` is positive and bounded by the variances of `E_N^disc` and of the limit
`M^disc`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Theorem 5.1(ii), (e.cmp.div.disc): there is `β₁ = β₁(d, κ₀) > 0` (with
`β₁ ≤ β₀(d, κ₀)`, which is rendered by the conclusion `m_β > 0 ∧ α_β^disc < d`) such that, for
`𝖢 = Ĉ`, every kernel which satisfies (K2) with constant `κ₀`, `0 < |β| < β₁`, every
divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)` with `v ≠ 0` and every `e ∈ S^{d-1}`,
`Var(∫ v · (m_β⁻¹ e^{β X_0(x)} e) dx) > 0`, this variance is at most
`Var(∫ v · (E_N^disc e) dx)` for every `N`, and at most `Var(⟨v, M^disc e⟩)`, where
`⟨v, M^disc e⟩` is the `L²(P)` limit of `∫ v · (E_N^disc e) dx`. -/
theorem variance_triadic_lower_bound (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ →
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
  by_cases hκ : 0 < κ₀
  swap
  · exact ⟨1, one_pos, fun _ _ hk => absurd hk.1 hκ⟩
  obtain ⟨β₀, hβ₀, hsmall⟩ := Provider.exists_beta0_triadic hd κ₀
  obtain ⟨δ, hδ, hpos⟩ := Triadic.exists_triadicMixedMoment_posDef hd hκ
  refine ⟨min β₀ δ, lt_min hβ₀ hδ, ?_⟩
  intro k₀ φ hk Ω _ P _ X hX hXm β hβ0 hβ
  obtain ⟨hβsmall, hβpos⟩ := lt_min_iff.mp hβ
  have hm := hsmall k₀ φ hk P X hX β hβ0 hβsmall
  refine ⟨hm, ?_⟩
  intro v hv hvc _ hv0 e he
  have hcov : HasCov P (fun ω => X 0 ω 0) (isoTensor d (κ₀ / 2) (κ₀ / 2)) := by
    simpa only [Kernel.k2_apply_zero hk, div_eq_mul_inv, one_mul] using
      Triadic.hasCov_triadicNoise_eval hX 0 0
  have hA := hpos P (fun ω => X 0 ω 0) (Triadic.hasGaussianLaw_triadicNoise_eval hX 0 0)
    hcov β hβ0 hβpos e he
  have hV := Triadic.triadic_variance_zero_pos hd hk hX (hXm 0) hv hvc hv0 e hA
  have hV' : 0 < variance (fun ω => ∫ x, v x ⬝ᵥ
      (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, integral_const_mul]
    change 0 < variance ((mBeta P X β)⁻¹ •
      (fun ω => ∫ x, v x ⬝ᵥ (NormedSpace.exp (β • X 0 ω x) *ᵥ e))) P
    rw [variance_smul]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hm.1.ne')) hV
  obtain ⟨hM, hLp⟩ := Triadic.martingale_triadic_pairing hd hX hXm hm.1.ne'
    hv.continuous hvc e
  exact ⟨hV', by simpa only [Triadic.triadicE_zero] using
    Triadic.triadic_martingale_variance_bounds hM hLp⟩

end MatrixChaos.Provider
