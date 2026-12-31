module

public import IntermittentField.Inviscid.Negative.Interp
public import SpontaneousStochasticity.Domain.Close.PotentialBounds
public import SpontaneousStochasticity.Domain.CubeSubcritical
public import IntermittentField.Inviscid.SSPort.Negative.Derivative
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.CurrentOperatorLimit.DirichletSobolev

/-!
# Gradients of `H¹₀` functions on SS's Bessel carrier: `H^{-1}` bound and `(e.inv.lift)`

`sections/07-inviscid.tex:164-178`. For `w ∈ H¹₀(Q)` extended by zero, the components of `∇w` (extended by
zero) are `L²` functions, with `‖∂_i w‖_{H^{-1}} ≤ 2π ‖w‖_{L²(Q)}` (Mathlib's Fourier normalisation) and
`‖∂_i w‖_{H^{-s}} ≤ ‖∂_i w‖_{L²}` for `s ≥ 0`; conversely `(e.inv.lift)` bounds `‖w‖_{H^{1-s}}` by
`‖w‖_{L²} + (Σ_i ‖∂_i w‖²_{H^{-s}})^{1/2}`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization TemperedDistribution LineDeriv
open scoped SchwartzMap ENNReal
open SpontaneousStochasticity SpontaneousStochasticity.CurrentOperatorLimit
open Algsuperdiff.Section4.Provider.ExcessDecay

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Q : Set (Vec d)}

private theorem ivneg_ae_zeroExtend (hQ : MeasurableSet Q) {f : ScalarL2 Q} {h : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict Q] h) :
    ∀ᵐ x ∂(volume : Measure (Eucl d)),
      oplimitZeroExtendL2 hQ f x = Complex.ofReal (Q.indicator h (WithLp.ofLp x)) := by
  have hh := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
    ((ae_eq_restrict_iff_indicator_ae_eq hQ).1 hf)
  filter_upwards [oplimitZeroExtendL2_ae hQ f, hh] with x hx hxe
  exact hx.trans (congrArg Complex.ofReal hxe)

/-- `‖∂_i w‖_{H^{-1}} ≤ 2π ‖w‖_{L²(Q)}` for `w ∈ H¹₀(Q)` extended by zero. -/
theorem ivneg_grad_negOne (hQ : MeasurableSet Q) (hb : Bornology.IsBounded Q) (w : H10Function Q)
    (i : Fin d) :
    HasSobolevNormLE (-1) (Q.indicator fun x ↦ w.toH1Function.grad x i)
      (2 * Real.pi * ‖w.toH1Function.toScalarL2‖) := by
  let g := oplimitZeroExtendL2 hQ (w.toH1Function.gradCoordToScalarL2 i)
  have hg := ivneg_ae_zeroExtend hQ (H1Function.coeFn_gradCoordToScalarL2 w.toH1Function i)
  obtain ⟨v, hv, hn⟩ := ivneg_lineDeriv_negOne (oplimitZeroExtendL2 hQ w.toH1Function.toScalarL2) g
    (EuclideanSpace.basisFun (Fin d) ℝ i)
    (Domain.domain_dirichlet_fourier_derivative hQ hb w i g hg)
  rw [norm_oplimitZeroExtendL2, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, mul_one] at hn
  exact ⟨g, v, hg, hv, hn⟩


/-- **(e.inv.lift)** (07:175-177): `‖w‖_{H^{1-s}} ≤ ‖w‖_{L²} + (Σ_i ‖∂_i w‖²_{H^{-s}})^{1/2}` for `w ∈ H¹₀(Q)`
extended by zero, `s ≥ 0`, given bounds `C i` on the `H^{-s}` norms of the components of `∇w`. -/
theorem ivneg_lift (hQ : MeasurableSet Q) (hb : Bornology.IsBounded Q) {s : ℝ} (hs : 0 ≤ s)
    (w : H10Function Q) (C : Fin d → ℝ)
    (h : ∀ i, HasSobolevNormLE (-s) (Q.indicator fun x ↦ w.toH1Function.grad x i) (C i)) :
    HasSobolevNormLE (1 - s) (Q.indicator w.toH1Function.toFun)
      (‖w.toH1Function.toScalarL2‖ + Real.sqrt (∑ i, C i ^ 2)) := by
  choose g' v hg' hv hC using h
  let w' := oplimitZeroExtendL2 hQ w.toH1Function.toScalarL2
  let g := fun i ↦ oplimitZeroExtendL2 hQ (w.toH1Function.gradCoordToScalarL2 i)
  have hg i := ivneg_ae_zeroExtend hQ (H1Function.coeFn_gradCoordToScalarL2 w.toH1Function i)
  have hgg i : g' i = g i := ivneg_unique_lp (hg' i) (hg i)
  have hD i : besselPotential (Eucl d) ℂ (-s) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ))
      (Lp.toTemperedDistributionCLM ℂ volume 2 w')) =
      Lp.toTemperedDistributionCLM ℂ volume 2 (v i) := by
    have h1 := Domain.domain_dirichlet_fourier_derivative hQ hb w i (g i) (hg i)
    rw [EuclideanSpace.basisFun_apply] at h1
    change besselPotential (Eucl d) ℂ (-s) (∂_{EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)} (w' : 𝓢'(Eucl d, ℂ))) =
      (v i : 𝓢'(Eucl d, ℂ))
    rw [h1, ← hgg i]
    exact hv i
  obtain ⟨V, hV, hn⟩ := Domain.domain_potential_bessel_le hs w' v hD
  refine ⟨w', V, ?_, hV, ?_⟩
  · have h0 := ivneg_ae_zeroExtend hQ (H1Function.coeFn_toScalarL2 w.toH1Function)
    exact h0
  · refine hn.trans ?_
    rw [norm_oplimitZeroExtendL2]
    gcongr with i _
    exact (hC i)
