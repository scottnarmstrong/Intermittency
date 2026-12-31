module

public import SpontaneousStochasticity.Grad.SkewFieldFlux
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Energy.MollifiedEquation

/-! # Stationary gradients and fluxes of the signed corrections -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad
open scoped ENNReal InnerProductSpace

/-- Linear combinations of the stationary block equations give the
potential and solenoidal fields used by the mollified inverse in
sections/05-contraction.tex:325–336 and :346. For a signed correction
take weights (1,-1). The even correction uses (1/2,1/2,-1). -/
theorem reinsertion_stationary_correction_fields {d : ℕ} {ι : Type*}
    (P : ProbabilityMeasure (ShellSequence d)) (ν σ : ℝ) (e : Vec d)
    (S : Finset ι) (c : ι → ℝ)
    (κ : ι → ShellSequence d → Vec d → Mat d) (F : ι → ShellGradientL2 P)
    (hF : ∀ i ∈ S, IsShellStationaryGradient P
      (fun ω => ν • (1 : Mat d) + κ i ω 0) e (F i)) :
    let Φ := fun i => shellSkewFlux ν (κ i) (fun ω => HilbertVec.ofVec e + F i ω)
    ∀ hΦ : ∀ i, MemLp (Φ i) 2 P.toMeasure,
    let V := ∑ i ∈ S, c i • F i
    let J := σ⁻¹ • ∑ i ∈ S, c i • (hΦ i).toLp (Φ i)
    V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
      J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)ᗮ := by
  intro Φ hΦ V J
  let X := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  refine ⟨X.sum_mem (fun i hi => X.smul_mem (c i) (hF i hi).1), ?_⟩
  apply Xᗮ.smul_mem
  apply Xᗮ.sum_mem
  intro i hi
  apply Xᗮ.smul_mem
  rw [← Submodule.ker_starProjection]
  exact Energy.block_true_flux_projection_zero ν (κ i) e (F i) (hF i hi) (hΦ i)

end SpontaneousStochasticity.Reinsert
