module

public import SpontaneousStochasticity.Compare.ClassAdmission
public import SpontaneousStochasticity.Grad.StationaryGradients
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
import SpontaneousStochasticity.Compare.Clipping

/-! # The comparison gradient at arbitrary positive symmetric part -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Both signed clipped coefficients admit a stationary potential
correction with upper-shell measurability for every positive symmetric part. -/
theorem existsUnique_comparison_gradient_at_viscosity (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh : h0 < h) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (s : ℝ) (hs : 0 < s) (sign : ℝ) (e : Vec d) :
    let a j := s • (1 : Mat d) + (sign * (effectiveDiffusivity P hP m nu : ℝ)) •
      clippedUpperBlock P hP nu m h h0 hd psi j 0
    ∃! F : ShellGradientL2 P, IsShellStationaryGradient P a e F ∧
      @AEStronglyMeasurable _ _ _ (shellIndexSigma (Set.Ioc (m + h0) (m + h))) MeasurableSpace.pi
        (⇑F) P.toMeasure := by
  intro a
  let I := Set.Ioc (m + h0) (m + h)
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  let t := sign * (effectiveDiffusivity P hP m nu : ℝ)
  let κ j x := t • clippedUpperBlock P hP nu m h h0 hd psi j x
  have hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) :=
    clippedUpperBlock_isStationarySkewField hP nu m h h0 hh hd hcont hpsi hzero t
  have hm : @Measurable _ _ G.1 _ (fun j => κ j 0) :=
    (clippedUpperBlock_measurable_upper hP nu m h h0 hd hcont 0).const_smul t
  obtain ⟨F, hF, hu, hFm, _, _⟩ := existsUnique_shell_stationary_gradient hP G
    (comparison_translate_measurable_shellIndex I) hκ hm s hs e
  exact ⟨F, ⟨hF, hFm⟩, fun F' hF' => hu F' hF'.1⟩

end SpontaneousStochasticity.Compare
