module

public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Shell.Restrictions
import all SpontaneousStochasticity.Blocks.DerivativeMoments

/-! # The upper-shell derivative gauge and its sigma algebra -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open scoped Matrix.Norms.Elementwise

/-- The normalized size of the first two derivatives of the upper band
depends only on shells above `m`. The bound is measurable on the full
carrier, as required for the upper event in
`sections/05-contraction.tex:454–466`. -/
theorem localBlock_upperGauge_measurable {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h j : ℤ) (z : Vec d) :
    @Measurable _ ℝ (Shell.upperSigma m) _
      (fun ω => Blocks.blockDerivativeSize j z (Blocks.normalizedUpperBlock P hP ν m h 0 ω)) := by
  let : MeasurableSpace (ShellSequence d) := Shell.upperSigma m
  let c : ℝ := (effectiveDiffusivity P hP m ν : ℝ)⁻¹
  let J (ω : ShellSequence d) := ShellField.scale c (shellIncrement ω m (m + h))
  have he (ω : ShellSequence d) (x : Vec d) : J ω x =
      Blocks.normalizedUpperBlock P hP ν m h 0 ω x := by
    rw [show J ω x = ShellField.scale c (shellIncrement ω m (m + h)) x from rfl,
      ShellField.scale_apply, shellIncrement_apply, Blocks.normalizedUpperBlock, add_zero]
  have hJ : Measurable J := by
    refine Shell.measurable_shellField_iff_eval.2 fun x => ?_
    have hf (ω : ShellSequence d) : J ω x = c • ∑ k ∈ Finset.Ioc m (m + h), ω k x := by
      rw [he, Blocks.normalizedUpperBlock, add_zero, finiteShellIncrement_apply]
      rfl
    simp_rw [hf]
    let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    refine (continuous_const_smul c : Continuous (fun A : Mat d => c • A)).measurable.comp
      (Finset.measurable_sum _ fun k hk => ?_)
    let p : Set.Ioi m × (Set.univ : Set (Vec d)) :=
      (⟨k, (Finset.mem_Ioc.mp hk).1⟩, ⟨x, Set.mem_univ _⟩)
    let e : ShellSequence d → (Set.Ioi m × (Set.univ : Set (Vec d)) → Mat d) :=
      fun ω q => ω q.1 q.2
    exact (measurable_pi_apply (X := fun _ => Mat d) p).comp (comap_measurable e)
  have he' (ω : ShellSequence d) :
      Blocks.normalizedUpperBlock P hP ν m h 0 ω = (J ω : Vec d → Mat d) :=
    funext fun x => (he ω x).symm
  simp_rw [he']
  exact (Blocks.shellField_blockDerivativeSize_measurable j z).comp hJ

end SpontaneousStochasticity.LocalBlock
