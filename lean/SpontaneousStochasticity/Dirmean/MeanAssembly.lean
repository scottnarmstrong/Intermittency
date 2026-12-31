module

public import Homogenization.Sobolev.H1.Algebra.H1Function
public import Homogenization.CoarseGraining.Definitions
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The two signed terms in the difference of cell pairings -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open scoped ENNReal

/-- Subtracting the stationary pairing gives the sum of the forward
corrector error against the adjoint solution and the adjoint error against
the forward Dirichlet solution. -/
theorem dirichlet_pairing_difference {d : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q U : Set (Vec d)} (hUQ : U ⊆ Q) (ν : ℝ) (ψ : Vec d → ℝ)
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B)
    (w wt u ut : S → H1Function Q) :
    let f := fun ω => ν * volumeAverage U (fun x => ψ x * vecDot ((w ω).grad x) ((wt ω).grad x))
    let g := fun ω => ν * volumeAverage U (fun x => ψ x * vecDot ((u ω).grad x) ((ut ω).grad x))
    let r := fun ω => ν * volumeAverage U (fun x => ψ x * vecDot ((w ω - u ω).grad x) ((ut ω).grad x))
    let t := fun ω => ν * volumeAverage U (fun x => ψ x * vecDot ((wt ω - ut ω).grad x) ((w ω).grad x))
    Integrable g μ → Integrable r μ → Integrable t μ →
      Integrable f μ ∧ ENNReal.ofReal |(∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ)| ≤
        ENNReal.ofReal |(∫ ω, r ω ∂μ)| + ENNReal.ofReal |(∫ ω, t ω ∂μ)| := by
  intro f g r t hg hr ht
  have hI (p q : H1Function Q) : IntegrableOn (fun x => ψ x * vecDot (p.grad x) (q.grad x)) U :=
    ((integrableOn_vecDot_of_memVectorL2 p.grad_memVectorL2 q.grad_memVectorL2).mono_set hUQ).bdd_mul
      hψ.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have he (ω : S) : f ω = g ω + r ω + t ω := by
    have hpt (x : Vec d) : ψ x * vecDot ((w ω).grad x) ((wt ω).grad x) =
        (ψ x * vecDot ((u ω).grad x) ((ut ω).grad x) +
          ψ x * vecDot ((w ω - u ω).grad x) ((ut ω).grad x)) +
        ψ x * vecDot ((wt ω - ut ω).grad x) ((w ω).grad x) := by
      simp only [H1Function.sub_grad]
      simp only [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
      rw [vecDot_comm ((wt ω).grad x) ((w ω).grad x), vecDot_comm ((ut ω).grad x) ((w ω).grad x)]
      ring
    simp only [f, g, r, t, volumeAverage]
    conv_lhs => rw [show (fun x => ψ x * vecDot ((w ω).grad x) ((wt ω).grad x)) =
      _ from funext hpt]
    have hi₀ := hI (u ω) (ut ω)
    have hi₁ := hI (w ω - u ω) (ut ω)
    have hi₂ := hI (wt ω - ut ω) (w ω)
    have addI := integral_add (hi₀.add hi₁) hi₂
    simp only [Pi.add_apply] at addI
    rw [addI, integral_add hi₀ hi₁]
    ring
  have heq : f = fun ω => g ω + r ω + t ω := funext he
  rw [heq]
  refine ⟨(hg.add hr).add ht, ?_⟩
  have addI := integral_add (hg.add hr) ht
  simp only [Pi.add_apply] at addI
  rw [addI, integral_add hg hr]
  rw [show (∫ ω, g ω ∂μ) + (∫ ω, r ω ∂μ) + (∫ ω, t ω ∂μ) - (∫ ω, g ω ∂μ) =
    (∫ ω, r ω ∂μ) + (∫ ω, t ω ∂μ) by ring,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le ..)

end SpontaneousStochasticity.Dirmean
