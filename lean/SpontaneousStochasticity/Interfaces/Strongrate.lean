module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Pairing.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Interfaces for Hölder moments and strong resolvent rates -/

public section

namespace SpontaneousStochasticity.Interfaces.Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal BigOperators

/-- The exponent in `sections/07-exits.tex:287–291`. -/
@[expose] noncomputable def strongRateExponent (d : ℕ) (kappa : ℝ) : ℝ :=
  kappa / (2 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1))

/-- The statement of `l.holder.moments` (`sections/07-exits.tex:268–277`). One random factor
controls the Hölder norm of every bounded load for both signs at fixed viscosity. -/
@[expose] def holderMomentsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ C gamma0 : ℝ, 0 < C ∧ 0 < gamma0 ∧
      ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∀ (nu lam : Set.Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 →
          ∃ H : ShellSequence d → ℝ, Measurable H ∧
            (∀ j, 1 ≤ H j) ∧
            eLpNorm H (8 * (d : ℝ≥0∞)) P.toMeasure ≤
              ENNReal.ofReal (C * (1 + (lam : ℝ)⁻¹)) ∧
            ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
              let z : Vec d := 0
              let Q := openCube z 3
              ∀ (adjoint : Bool) (f : KilledBoundedLoad Q),
                let j' := if adjoint then killedNegateSample ⟨j, hj⟩ else ⟨j, hj⟩
                let v := killedResolventRep hd ⟨hg, hsmall.trans hcap⟩ j' z
                  (show (0 : ℝ) < 3 from zero_lt_three) nu.property lam.property.le f.1 f.2
                let ext := Pairing.pairingClosedMapExtension v
                (⨆ x : closure Q, ENNReal.ofReal |v x|) +
                    Pairing.pairingHolderSeminormOn (closure Q) (1 / 2) ext ≤
                  ENNReal.ofReal (H j) * eLpNorm f.1 ∞ (volume.restrict Q)

/-- The statement of `l.strong.rate` (`sections/07-exits.tex:287–301`). The iterated killed
resolvents satisfy the annealed strong rate on the side-three cube. -/
@[expose] def strongRateStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Common.isResolventRateExponent d cstar kappa →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧
      ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (k : ℕ) (lam : Set.Ioi (0 : ℝ)) (discounts : Fin k → Set.Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            let z : Vec d := 0
            let Q := openCube z 3
            ∀ (adjoint : Bool) (f : KilledBoundedLoad Q) (data : Fin k → KilledBoundedLoad Q)
              (mu nu : Set.Ioi (0 : ℝ)), (mu : ℝ) ≤ nu → (nu : ℝ) ≤ 1 →
              let tail := List.ofFn fun i => (discounts i, data i)
              let U (v : Set.Ioi (0 : ℝ)) (j : ShellSequence d) :=
                toL2 (killedIteratedResolventOnSamples ⟨hg, hsmall.trans hcap⟩
                  (if adjoint then ShellField.negateSequence j else j) z 3 v lam f tail)
              let diff := fun j => ‖U mu j - U nu j‖
              AEMeasurable diff P.toMeasure ∧
              eLpNorm diff 2 P.toMeasure ≤
                ENNReal.ofReal (C * (nu : ℝ) ^ strongRateExponent d kappa) *
                  eLpNorm f.1 ∞ (volume.restrict Q) *
                    ∏ i : Fin k, eLpNorm (data i).1 ∞ (volume.restrict Q)

/-- The statement of `l.strong.rate` (signed pairing) (`sections/07-exits.tex:312–320`). The
deterministic pairing bound, including the matched gradient term, holds for both signs. -/
@[expose] def strongRateSignedPairingStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Common.isResolventRateExponent d cstar kappa →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧
      ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (M : ℕ+) (lam : Set.Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            ∀ adjoint : Bool,
              Common.signedResolventPairingBound ⟨hg, hsmall.trans hcap⟩ P adjoint M lam kappa C

end SpontaneousStochasticity.Interfaces.Strongrate
