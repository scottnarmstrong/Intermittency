module

public import IntermittentField.Inviscid.Negative.Path.Cauchy

/-!
# Step 3 of the proof of Theorem 3.1(c), pathwise: `(e.inv.potential)`

`sections/07-inviscid.tex:173-180`. For `w - w' ∈ H¹₀(D)` (the zero-trace parts of the affine solutions at
viscosities `ν`, `μ` in the same environment), `(e.inv.lift)` applied to the `H^{-s}` bounds of `ivneg_cauchy`
bounds `‖w - w'‖_{H^{1-s}}`. The moments in `ℙ` are treated where the bound is used; this is not the
formalization of (e.A.signed).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- **(e.inv.potential), pathwise** (07:173-180): `‖w - w'‖_{H^{1-s}} ≤ ‖w - w'‖_{L²} +
(Σ_i B²)^{1/2}` where `B` is the `H^{-s}` bound of `ivneg_cauchy` (with `s = s₁ + θ(1 - s₁)`). -/
theorem ivneg_potential [NeZero d] {s₁ s a θ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ < 1) (ha : a < 2 * s₁)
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
      HasSobolevNormLE (1 - s) (Set.indicator D (w - w').toH1Function.toFun)
        (‖(w - w').toH1Function.toScalarL2‖ + Real.sqrt (∑ _i : Fin d,
          ((C * ((Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω +
            Real.sqrt (ivcoarse_K M a μ ω).toReal * ivpre_R M μ ω) * vecNorm ξ)) ^ (1 - θ) *
          (2 * Real.pi * ‖(w - w').toH1Function.toScalarL2‖) ^ θ) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := ivneg_cauchy (d := d) hs₁ hs₁1 ha hθ0 hθ1 hs
  exact ⟨C, hC, fun M ν μ ω ξ hKν hKμ u w u' w' hu hug hae hu' hug' hae' ↦
    ivneg_lift (cube_isDomain 0 0).1.measurableSet (cube_isDomain 0 0).2.1
      (by rw [hs]; nlinarith) (w - w') _
      (h M ν μ ω ξ hKν hKμ u w u' w' hu hug hae hu' hug' hae')⟩

end IntermittentField
