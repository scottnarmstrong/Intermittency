module

public import SpontaneousStochasticity.Interfaces.Lpselect

/-! # The limit exit bound on the grids -/

public section

namespace SpontaneousStochasticity.Interfaces.Limitexits

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Homogenization MarkovProcess MeasureTheory Set
open Gridselect Lpselect Tight
open scoped ENNReal NNReal

/-- The statement of `e.limit.exits` (`sections/08-limit.tex:80–84`). Departures from closed cubes
on the grids. -/
@[expose] noncomputable def limitExitsStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ j : OmegaReg d gamma, j.1 ∈ omegaEx k A →
    ∀ neg : Bool,
    let sample := if neg then Gauge.negateOmegaReg j else j
    ∀ L, isSelectedPathLaw hd hg sample L →
    ∀ R : ℕ+, ∃ mR : ℕ+, ∀ m : {m : ℤ // m ≠ 0}, m.1.natAbs ≥ mR.val →
      ∀ z ∈ limitExitGrid d m.1 R,
        ∀ y ∈ closure (openCube z ((3 : ℝ) ^ (m.1 - 1)) : Set (Vec d)),
          ∀ t : ℝ≥0, 0 < t →
            (L y).toMeasure {w : ContinuousPath (Vec d) |
              ∃ u : ℝ≥0, u ≤ t ∧
                w u ∉ closure (openCube z ((3 : ℝ) ^ m.1) : Set (Vec d))} ≤
              ENNReal.ofReal (Real.exp (tightnessDiscount gamma (limitGridInnerScale m.1 (k m)) *
                (t : ℝ) - c * (3 : ℝ) ^ (k m)))

end SpontaneousStochasticity.Interfaces.Limitexits
