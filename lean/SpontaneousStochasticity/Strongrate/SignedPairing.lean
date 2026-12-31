module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Shell.Actions

/-! # Sign transfer for the annealed pairing rate -/

public section

namespace SpontaneousStochasticity.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent
open DivergenceFormProcess.Form.ZeroTraceSobolev
open Interfaces
open scoped ENNReal

/-- Both signs satisfy the same annealed rate by invariance of the shell law
under negation. The forward rate is the clause of `p.rate`(ii) encoded by the admissibility of
`kappa`. -/
theorem strongRateSignedPairingStmt_cond : Strongrate.strongRateSignedPairingStmt := by
  intro d cstar hd _ kappa hk
  obtain ⟨_, gamma0, hg0, hcap, hrate⟩ := hk
  refine ⟨gamma0, hg0, hcap, ?_⟩
  intro gamma hg hsmall M lam
  obtain ⟨C, hC, hpair⟩ := hrate gamma hg hsmall M lam
  refine ⟨C, hC, ?_⟩
  intro P hP adjoint
  cases adjoint
  · exact hpair P hP
  · intro f g mu nu hmunu hnu R F G
    obtain ⟨hF, hG, hbound⟩ := hpair P hP f g mu nu hmunu hnu
    let N := ShellField.negateSequence (d := d)
    let F₀ := fun j =>
      |(nu : ℝ) * inner ℝ (gradient (R (N j) nu g)) (gradient (R j nu f))|
    let G₀ := fun j => |inner ℝ g.1 (toL2 (R j mu f) - toL2 (R j nu f))|
    have hF₀ : AEMeasurable F₀ P.toMeasure := hF
    have hG₀ : AEMeasurable G₀ P.toMeasure := hG
    have hN := Shell.measurePreserving_negate hP
    change AEMeasurable (F₀ ∘ N) P.toMeasure ∧
      AEMeasurable (G₀ ∘ N) P.toMeasure ∧ _
    refine ⟨hF₀.comp_quasiMeasurePreserving hN.quasiMeasurePreserving,
      hG₀.comp_quasiMeasurePreserving hN.quasiMeasurePreserving, ?_⟩
    change (∫⁻ j, ENNReal.ofReal (F₀ (N j)) ∂P.toMeasure) +
      (∫⁻ j, ENNReal.ofReal (G₀ (N j)) ∂P.toMeasure) ≤ _
    have hcomp (q : ShellSequence d → ℝ) (hq : AEMeasurable q P.toMeasure) :
        (∫⁻ j, ENNReal.ofReal (q (N j)) ∂P.toMeasure) =
          ∫⁻ j, ENNReal.ofReal (q j) ∂P.toMeasure := by
      have hm : AEMeasurable (fun j => ENNReal.ofReal (q j))
          (Measure.map N P.toMeasure) := by
        rw [hN.map_eq]
        exact hq.ennreal_ofReal
      rw [← lintegral_map' hm hN.measurable.aemeasurable, hN.map_eq]
    rw [hcomp F₀ hF₀, hcomp G₀ hG₀]
    exact hbound

end SpontaneousStochasticity.Strongrate
