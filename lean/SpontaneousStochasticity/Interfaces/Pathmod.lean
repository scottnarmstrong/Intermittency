module

public import SpontaneousStochasticity.Interfaces.Event
public import MarkovProcess.Trajectory.StoppingLtTop

/-! # The future path law and polarity of points -/

public section

namespace SpontaneousStochasticity.Interfaces.Pathmod

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Event Gridselect Tight
open scoped ENNReal NNReal

/-- The statement of `e.limit.markov` (future law) (`sections/08-limit.tex:219`). Given the past,
the future path has the law started at the present position. -/
@[expose] def limitMarkovFutureLawStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (Asel : Set (ShellSequence d)) (hA : Asel ⊆ OmegaReg d gamma)
    (L : Asel → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
    (∀ j : Asel, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
    ∀ (j : Asel) (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d))),
      MeasurableSet[ContinuousPath.canonicalFiltration t] B →
      let past := (L j x).toMeasure.restrict B
      past.map (ContinuousPath.shift t) = past.bind (fun w => (L j (w t)).toMeasure)

/-- The statement of `p.occupation.modulus`(iv) (`sections/02-ideas.tex:215`). Points are polar at
positive times and time marginals and finite-time path laws are atomless under the standing
smallness threshold (`sections/01-introduction.tex:44–48`). -/
@[expose] def occupationModulusIvStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1),
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (C1 Creg : ℝ) (kC : ℕ), 0 < Creg → Creg * Real.sqrt gamma ≤ 1 / 4 →
        ∀ (V : OmegaReg d gamma → {r : ℝ // 0 < r} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (V j nu)) →
        ∀ (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (Acc : Set (ShellSequence d)), Closed.isClosedCubeEvent hd hg P Acc →
        ∀ (smallExit : ℤ → ℤ → Vec d → Set (ShellSequence d)),
          (∀ m n, (d : ℤ) + 3 ≤ m - n →
            ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
              isSmallViscosityExitEvent hd hg P c m n z (smallExit m n z)) →
        ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
          let Asel := omegaSel gamma Acc (omegaTight Acc smallExit) (omegaEx k smallExit)
        ∀ (holderEvents : ℕ+ → ℕ+ → Set (ShellSequence d)),
          (∀ M l, isOccupationHolderEvent hg P hP Creg C1 kC M l (holderEvents M l)) →
          let X := fun (M l : ℕ+) => CutoffRegularity.literalCutoffDepth hP
            (Cellprob.cellDyadicViscosity l.val) C1 (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
          let Aocc := omegaOcc gamma Asel X holderEvents
        ∀ (a : ℝ) (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
          let Astar := omegaStar gamma a Aocc S D
          ∀ (hSel : Asel ⊆ OmegaReg d gamma) (hStar : Astar ⊆ Asel) (L : Asel → Vec d → PathLaw d),
            IsInviscidLimitFamily P V Asel hSel L →
          ∀ (j : Astar) (x : Vec d),
            let sample : Asel := ⟨j.1, hStar j.2⟩
            (∀ y : Vec d, (L sample x).toMeasure
              {w : ContinuousPath (Vec d) | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0) ∧
            ∀ T : ℝ≥0, 0 < T →
              (∀ y : Vec d, (L sample x).toMeasure {w : ContinuousPath (Vec d) | w T = y} = 0) ∧
              ∀ v : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                (L sample x).toMeasure {w : ContinuousPath (Vec d) |
                  ∀ t : Set.Icc (0 : ℝ≥0) T, w t.1 = v t} = 0

end SpontaneousStochasticity.Interfaces.Pathmod
