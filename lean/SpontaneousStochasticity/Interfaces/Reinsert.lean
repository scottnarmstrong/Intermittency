module

public import SpontaneousStochasticity.Interfaces.Omit

/-! # Interfaces for reinserting the lowest shells in a block -/

public section

namespace SpontaneousStochasticity.Interfaces.Reinsert

open Homogenization MeasureTheory Blocks Grad Contract Omit ABKHomogenization

/-- The two reinsertion comparisons in `sections/05-contraction.tex:288–291`. -/
@[expose] noncomputable def reinsertionBounds {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (Creg C : ℝ) (nu : Set.Ioi (0 : ℝ)) (m h h0 : ℤ) (e : Vec d)
    {k : ShellSequence d → Vec d → Mat d} {rho : ℝ} (hk : IsStationarySkewField P k rho) :
    Prop × Prop :=
  let s := (effectiveDiffusivity P hP m nu : ℝ)
  let S := fun v => if hv : 0 < v then (effectiveDiffusivity P hP (m + h) ⟨v, hv⟩ : ℝ) else 0
  (|(effectiveDiffusivity P hP (m + h) nu : ℝ) -
        shellEffectiveConductivity (shellSkewCoeffLaw P nu hk)| ≤ C * gamma * (h0 : ℝ) * s,
    ENNReal.ofReal |(nu : ℝ) * derivWithin S (Set.Ioi 0) nu -
        omittedStationaryPairing hP hk nu e| ≤
      ENNReal.ofReal (C * gamma * (h0 : ℝ) * s) * Pairing.localPairingFourthMoment hP Creg m nu)

/-- Quantifiers shared by the two reinsertion comparisons in
`sections/05-contraction.tex:284–293`. -/
@[expose] def reinsertionBlockEstimate (combine : Prop × Prop → Prop) : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg K1 cH : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg → Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    let K := max K1 (max Creg cH⁻¹)
    ∃ C : ℝ, 0 < C ∧
      ∀ c1 : ℝ, 0 < c1 → c1 ≤ K⁻¹ →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
          Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
          ∀ (gamma : ℝ) (hg : 0 < gamma), gamma ≤ gamma0 →
            ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
              (nu : Set.Ioi (0 : ℝ)) (m h0 : ℤ),
              activeScale ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hg)⟩
                ⟨gamma, hg⟩ nu ≤ m →
              let h := blockWidth c1 gamma
              4 ≤ h → 1 ≤ h0 → (h0 : ℝ) ≤ (h : ℝ) / 4 →
              ∃ (rho : ℝ)
                (hk : IsStationarySkewField P (fun j x => retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ j x) rho),
                combine (reinsertionBounds P hP Creg C nu m h h0
                  (Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1) hk)

/-- The statement of `e.reinsertion.diffusivity` (`sections/05-contraction.tex:288–289`).
Reinsertion changes the effective diffusivity by at most the stated block error. -/
@[expose] def reinsertionDiffusivityStmt : Prop := reinsertionBlockEstimate Prod.fst

/-- The statement of `e.reinsertion.pairing` (`sections/05-contraction.tex:290–291`). Reinsertion
changes the mean viscous pairing by at most the block error times the local pairing. -/
@[expose] def reinsertionPairingStmt : Prop := reinsertionBlockEstimate Prod.snd

/-- The statement of `l.reinsertion` (`sections/05-contraction.tex:284–293`). The reinsertion
inequalities share one constant. The proof uses the load bound for `q < 6`. -/
@[expose] def reinsertionStmt : Prop := reinsertionBlockEstimate (fun p => p.1 ∧ p.2)

end SpontaneousStochasticity.Interfaces.Reinsert
