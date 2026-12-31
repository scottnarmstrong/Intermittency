module

public import SpontaneousStochasticity.Resolvent.Killed.SampleExtension
import SpontaneousStochasticity.Resolvent.Killed.ContinuousIterated
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of the closed-cube oscillation

At a fixed sample the oscillation is a supremum of a continuous function on a
separable space of viscosity pairs and starts.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

private theorem closed_measurable_intervalOscillation {S X : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [SecondCountableTopology X]
    (R : Ioi (0 : ℝ) → S → X → ℝ)
    (heval : ∀ nu x, Measurable (fun j => R nu j x))
    (hcont : ∀ j, Continuous (fun p : Ioi (0 : ℝ) × X => R p.1 j p.2))
    (a : ℝ) :
    Measurable (fun j => ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
      ⨆ (_ : (mu : ℝ) ∈ Icc (a / 2) a), ⨆ (_ : (nu : ℝ) ∈ Icc (a / 2) a),
      ⨆ x : X, ENNReal.ofReal |R mu j x - R nu j x|) := by
  let J := {nu : Ioi (0 : ℝ) | (nu : ℝ) ∈ Icc (a / 2) a}
  let F (p : J × J × X) (j : S) :=
    ENNReal.ofReal |R p.1.1 j p.2.2 - R p.2.1.1 j p.2.2|
  have hm : Measurable (⨆ p, F p) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro p
      have h : Measurable (fun j => R p.1.1 j p.2.2 - R p.2.1.1 j p.2.2) :=
        (heval p.1.1 p.2.2).sub (heval p.2.1.1 p.2.2)
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp h)
    · intro j
      apply Continuous.lowerSemicontinuous
      have h₁ : Continuous (fun p : J × J × X => R p.1.1 j p.2.2) :=
        (hcont j).comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))
      have h₂ : Continuous (fun p : J × J × X => R p.2.1.1 j p.2.2) :=
        (hcont j).comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      exact ENNReal.continuous_ofReal.comp (h₁.sub h₂).abs
  have hm' : Measurable (fun j => ⨆ p, F p j) := by
    simpa only [← iSup_apply] using hm
  convert hm' using 1
  funext j
  apply le_antisymm
  · refine iSup_le fun mu => iSup_le fun nu => iSup_le fun hmu => iSup_le fun hnu =>
      iSup_le fun x => ?_
    exact le_iSup (fun p => F p j) (⟨mu, hmu⟩, ⟨nu, hnu⟩, x)
  · refine iSup_le fun p => ?_
    refine le_iSup_of_le p.1.1 (le_iSup_of_le p.2.1.1 (le_iSup_of_le p.1.2
      (le_iSup_of_le p.2.1.2 ?_)))
    exact le_iSup (fun x : X => ENNReal.ofReal |R p.1.1 j x - R p.2.1.1 j x|) p.2.2

private theorem closed_sampleIterate_continuous {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) (j : ShellSequence d) :
    Continuous (fun p : Ioi (0 : ℝ) × closure (openCube z r) =>
      killedIteratedResolventRepOnSamples hd hg j z hr p.1 lam f tail p.2) := by
  classical
  by_cases hj : j ∈ OmegaReg d gamma
  · simpa only [killedIteratedResolventRepOnSamples, killedExtendRegular, dite_eq_left hj] using
      killedIteratedResolventRep_continuous hd hg ⟨j, hj⟩ z hr lam f tail
  · simp only [killedIteratedResolventRepOnSamples, killedExtendRegular, dite_eq_right hj]
    exact continuous_const

/-- The supremum over both viscosities in a closed interval and all starts
in the closed cube is measurable, with the full-sample zero convention. -/
theorem closedCubeOscillation_measurable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (adjoint : Bool) (a : ℝ) :
    let R (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
      killedIteratedResolventRepOnSamples hd hg
        (if adjoint then ShellField.negateSequence j else j) z hr nu lam f tail
    Measurable (fun j => ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
      ⨆ (_ : (mu : ℝ) ∈ Icc (a / 2) a), ⨆ (_ : (nu : ℝ) ∈ Icc (a / 2) a),
      ⨆ x : closure (openCube z r), ENNReal.ofReal |R mu j x - R nu j x|) := by
  intro R
  have hs : Measurable (fun j : ShellSequence d =>
      if adjoint then ShellField.negateSequence j else j) := by
    cases adjoint
    · exact measurable_id
    · exact ShellField.measurable_negateSequence
  have h_eval (nu : Ioi (0 : ℝ)) (x : closure (openCube z r)) :
      Measurable (fun j => R nu j x) := by
    let B := ShellSequence d × Ioi (0 : ℝ) × closure (openCube z r)
    let G (j : ShellSequence d) : B :=
      (if adjoint then ShellField.negateSequence j else j, (nu, x))
    have hG : Measurable G := hs.prodMk measurable_const
    have hR : Measurable (fun p : B =>
        killedIteratedResolventRepOnSamples hd hg p.1 z hr p.2.1 lam f tail p.2.2) :=
      killedIteratedResolventRepOnSamples_measurable_eval hd hg z hr lam f tail
    change Measurable (_ ∘ G)
    exact hR.comp hG
  have h_cont (j : ShellSequence d) : Continuous (fun p : Ioi (0 : ℝ) × closure (openCube z r) =>
      R p.1 j p.2) :=
    closed_sampleIterate_continuous hd hg z hr lam f tail _
  exact closed_measurable_intervalOscillation R h_eval h_cont a

end SpontaneousStochasticity.Closed
