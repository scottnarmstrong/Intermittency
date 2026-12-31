module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.IsSepNoise
import MatrixChaos.Brownian.Api.Separable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Euler drivers for the transposed driver and for the noise at one point

The transpose of an Euler driver is an Euler driver, which treats the products taken in the
opposite order (`sections/01-statements.tex:101`). For separable noise, `β X_·(x)` is an Euler
driver with constant density `β² k₀(0) 𝖢` (`sections/01-statements.tex:337-341`). No hypothesis
on `d` or on `k₀` is used.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The transpose of an Euler driver is an Euler driver, with the indices of the covariance
density exchanged accordingly. -/
theorem IsEulerDriver.transpose {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} (h : IsEulerDriver P Λ C₀ B Sig) :
    IsEulerDriver P Λ C₀ (fun t ω => (B t ω)ᵀ) (fun ρ i j k l => Sig ρ j i l k) := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M => (Matrix.of M)ᵀ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_transpose }
  exact
    { measurable := fun τ => L.measurable.comp (h.measurable τ)
      continuousOn := fun ω => L.continuous.comp_continuousOn (h.continuousOn ω)
      zero := h.zero.mono fun ω hω => by rw [hω, transpose_zero]
      gaussian := IsGaussianProcess.comp_left (fun _ => L) h.gaussian
      indepIncrements := HasIndepIncrements.map L h.indepIncrements
      centred := fun τ hτ i j => h.centred τ hτ j i
      sig_measurable := fun i j k l => h.sig_measurable j i l k
      sig_bound := fun ρ hρ i j k l => h.sig_bound ρ hρ j i l k
      cov := fun τ hτ i j k l => h.cov τ hτ j i l k }

/-- For separable noise, `β X_·(x)` is an Euler driver on every `[0, Λ]`, with the constant
density `β² k₀(0) 𝖢(σ_S², σ_Ω²)`. -/
theorem IsSepNoise.isEulerDriver_apply
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (Λ : ℝ≥0) :
    ∃ C₀, IsEulerDriver P Λ C₀ (fun t ω => β • X t ω x)
      (fun _ i j k l => β ^ 2 * (k₀ 0 * isoTensor d σS2 σΩ2 i j k l)) := by
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  let ev : (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) →+
      Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hind : HasIndepIncrements (fun t ω => X t ω x) P :=
    hX.hasIndepIncrements.map' (f := ev) (measurable_pi_apply x)
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : Fin d × Fin d × Fin d × Fin d =>
    |β ^ 2 * (k₀ 0 * isoTensor d σS2 σΩ2 p.1 p.2.1 p.2.2.1 p.2.2.2)|).bddAbove
  refine ⟨C,
    { measurable := fun t => (hX.measurable t x).const_smul β
      continuousOn := fun ω => ((hX.continuous ω x).const_smul β).continuousOn
      zero := (hX.zero_apply x).mono fun ω h => by simp [h]
      gaussian := ((hg.comp_right fun t => (t, x)).smul fun _ => β).restrict (Set.Iic Λ)
      indepIncrements := fun n t ht => hind.smul β n (fun i => (t i : ℝ≥0)) ht
      centred := fun τ _ i j => by
        simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, hX.centred, mul_zero]
      sig_measurable := fun _ _ _ _ => measurable_const
      sig_bound := fun _ _ i j k l => hC ⟨(i, j, k, l), rfl⟩
      cov := fun τ _ i j k l => ?_ }⟩
  simp only [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β, integral_const_mul, hX.cov,
    min_self, kernelK, sub_self, smul_zero, intervalIntegral.integral_const, sub_zero]
  ring

end MatrixChaos
