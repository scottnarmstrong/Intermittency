module

public import SpontaneousStochasticity.Interfaces.Lpselect

/-! # Killed occupation on the selection event -/

public section

namespace SpontaneousStochasticity.Interfaces.Killedlimit

open Homogenization MeasureTheory Set
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Gridselect Lpselect Tight
open scoped ZeroAtInfty

/-- The statement of `p.occupation.modulus` (killed on selection)
(`sections/08-limit.tex:137–141,151–155`).
The zero-boundary limit resolvent represents discounted occupation. -/
@[expose] noncomputable def occupationModulusKilledOnSelectionStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
        ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    let sel := omegaSel gamma cc (omegaTight cc A) (omegaEx k A)
    ∀ (j : OmegaReg d gamma), j.1 ∈ sel → ∀ neg : Bool,
      let sample := if neg then Gauge.negateOmegaReg j else j
      ∀ L, isSelectedPathLaw hd hg sample L →
        ∀ (M : ℕ+) (lam : {r : ℝ // 0 < r}),
          let r : ℝ := (3 : ℝ) ^ M.val
          let Q := triadicCube d M
          ∀ f : C₀(Q, ℝ), ∀ v, isZeroKilledResolvent hd hg sample 0 (by positivity : 0 < r)
            lam f.toBCF v →
            ContinuousOn v (closure (Q : Set (Vec d))) ∧ (∀ x ∈ frontier (Q : Set (Vec d)), v x = 0) ∧
              ∀ x ∈ Q, v x = ∫ w, Viscous.cubeOccupation Q lam.1 f.toBCF w ∂(L x).toMeasure

end SpontaneousStochasticity.Interfaces.Killedlimit
