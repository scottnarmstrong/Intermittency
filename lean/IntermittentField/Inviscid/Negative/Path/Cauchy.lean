module

public import IntermittentField.Inviscid.Negative.Path.Negative
public import IntermittentField.Inviscid.Negative.Path.Sub
public import IntermittentField.Inviscid.Negative.Bridge
public import IntermittentField.Inviscid.Negative.Interp

/-!
# Step 2 of the proof of Theorem 3.1(c), pathwise: `(e.inv.cauchy)`

`sections/07-inviscid.tex:164-172`. For `w = w^ν - w^μ ∈ H¹₀(D)` (the zero-trace parts of the affine solutions
`u^ν_0[ξ]`, `u^μ_0[ξ]` in the same environment `ω`), `s = s₁ + θ(1 - s₁)`, `θ = (s - s₁)/(1 - s₁)`:
`‖1_D ∂_i w‖_{H^{-s}} ≤ ‖1_D ∂_i w‖_{H^{-s₁}}^{1-θ} (2π ‖w‖_{L²(D)})^θ`, with the `H^{-s₁}` norm bounded by
`ivneg_negative_zero` for `ν` and for `μ`. Hölder in `ℙ` (the moments of the random factors,
`E‖w‖_{L²}^p ≲ η₀^{κ₀}`) is treated where the bound is used: this is the deterministic core, and not the
formalization of (e.A.signed); `2π` is Mathlib's Fourier convention.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- **(e.inv.interpolate) for `∇w`** (07:165-167): `‖1_D ∂_i w‖_{H^{-s}} ≤ A^{1-θ} (2π‖w‖_{L²})^θ`
when `‖1_D ∂_i w‖_{H^{-s₁}} ≤ A`, `s = s₁ + θ(1 - s₁)`, `0 < θ < 1`, `w ∈ H¹₀(D)`. -/
theorem ivneg_interpolate_grad {s₁ s θ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hs : s = s₁ + θ * (1 - s₁)) (w : H10Function D) (i : Fin d)
    (hA : HasSobolevNormLE (-s₁) (Set.indicator D fun x ↦ w.toH1Function.grad x i) A) :
    HasSobolevNormLE (-s) (Set.indicator D fun x ↦ w.toH1Function.grad x i)
      (A ^ (1 - θ) * (2 * Real.pi * ‖w.toH1Function.toScalarL2‖) ^ θ) :=
  ivneg_interpolate hθ0 hθ1 hs hA
    (ivneg_grad_negOne (cube_isDomain 0 0).1.measurableSet (cube_isDomain 0 0).2.1 w i)

/-- **Step 2, pathwise** (e.inv.cauchy, 07:164-172): for the affine solutions `u = ℓ_ξ + w` and
`u' = ℓ_ξ + w'` at viscosities `ν`, `μ` (same `ω`), on the event `K_{a,ν}, K_{a,μ} < ∞`,
`‖1_D ∂_i (w - w')‖_{H^{-s}} ≤ (C (K_ν^{1/2}R_ν + K_μ^{1/2}R_μ)|ξ|)^{1-θ} (2π‖w - w'‖_{L²(D)})^θ`. -/
theorem ivneg_cauchy [NeZero d] {s₁ s a θ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ < 1) (ha : a < 2 * s₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : s = s₁ + θ * (1 - s₁)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d),
      ivcoarse_K M a ν ω ≠ ⊤ → ivcoarse_K M a μ ω ≠ ⊤ →
      ∀ (u : H1Function D) (w : H10Function D) (u' : H1Function D) (w' : H10Function D),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 →
      (∀ x, u.grad x = ξ + w.toH1Function.grad x) →
      u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
      IsDivFormWeakSolutionOn (coeffField μ.1 0 ω) (cube 0 0) u' 0 →
      (∀ x, u'.grad x = ξ + w'.toH1Function.grad x) →
      u'.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField μ.1 0 ω)
          (coeffField_isUniformlyElliptic μ.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
      ∀ i : Fin d, HasSobolevNormLE (-s) (Set.indicator D fun x ↦ (w - w').toH1Function.grad x i)
        ((C * ((Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω +
            Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω) * vecNorm ξ)) ^ (1 - θ) *
          (2 * Real.pi * ‖(w - w').toH1Function.toScalarL2‖) ^ θ) := by
  obtain ⟨C, hC, h⟩ := ivneg_negative_zero (d := d) hs₁ hs₁1 ha
  refine ⟨C, hC, fun M ν μ ω ξ hKν hKμ u w u' w' hu hug hae hu' hug' hae' i ↦ ?_⟩
  have hsub : (Set.indicator D fun x ↦ (w - w').toH1Function.grad x i) =
      (Set.indicator D fun x ↦ w.toH1Function.grad x i) -
        Set.indicator D fun x ↦ w'.toH1Function.grad x i := by
    have hg : (w - w').toH1Function.grad = fun x ↦ w.toH1Function.grad x - w'.toH1Function.grad x := by
      change (w.toH1Function - w'.toH1Function).grad = _
      rw [H1Function.sub_grad]
    funext x
    by_cases hx : x ∈ D
    · simp [Set.indicator_of_mem hx, hg]
    · simp [Set.indicator_of_notMem hx]
  have hA := ivneg_hasSobolevNormLE_sub (h M ν ω ξ hKν u w hu hug hae i) (h M μ ω ξ hKμ u' w' hu' hug' hae' i)
  rw [← hsub, ← mul_add, ← add_mul] at hA
  exact ivneg_interpolate_grad hθ0 hθ1 hs (w - w') i hA

end IntermittentField
