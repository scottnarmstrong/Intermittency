module

public import SpontaneousStochasticity.Interfaces.Pathmod
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Credit.Cascade.Reinsertion
import SpontaneousStochasticity.SelectionTheorem.Deduction

import SpontaneousStochasticity.Credit.CascadeR.Selection
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfacesSupplement2
import SpontaneousStochasticity.Markov.Assembly

/-! # Proof of quenched path selection and spontaneous stochasticity -/

public section

namespace SpontaneousStochasticity.Provider

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- Proof of SS Theorem 1.1 at `01-introduction.tex:97–108`. The interface inputs are the
closed-cube event (`08-limit.tex:74–76`), `p.selection` (compact uniform) (`08-limit.tex:91–94`),
and `p.selection`(ii) and `p.occupation.modulus`(iv) (`02-ideas.tex:387`). -/
theorem quenchedPathSelection_cond
    (h_closed : Interfaces.Closed.closedCubeEventExistsStmt)
    (h_compact : Interfaces.Markov.selectionCompactUniformStmt)
    (h_ii : Interfaces.Event.selectionIiStmt)
    (h_polar : Interfaces.Pathmod.occupationModulusIvStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 :=
by
  obtain ⟨gamma0, h⟩ :=
    Interfaces.Selectroot.selectionStmt_cond h_closed h_compact h_ii h_polar d hd cstar hcstar
  -- The deduction already takes the minimum with the polarity threshold.
  refine ⟨gamma0, ?_⟩
  intro gamma hgamma P hP
  obtain ⟨viscous, hV, A, hAreg, L, hlim, hmeas, hL⟩ := h gamma hgamma P hP
  obtain ⟨hSign, hA, hFull, hUniform⟩ := hlim
  refine ⟨viscous, hV, A, hAreg, L, hSign, hA, hFull, hmeas, fun j => ?_⟩
  obtain ⟨_, hcont, hMarkov, hAtomless, hPolar⟩ := hL j
  exact ⟨hcont, hMarkov, hUniform j, hAtomless, hPolar⟩

/-- The root statement from the joint reinsertion estimate. -/
theorem quenchedPathSelection_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 :=
  quenchedPathSelection_cond (CascadeR.closedCubeEventExistsStmt_givenR_cond hR)
    Markov.selectionCompactUniformStmt_holds Event.selectionIiStmt_holds
    PathModulus.occupationModulusIvStmt_holds d _hd cstar _hcstar

/-- The proof of `quenchedPathSelection`, without hypotheses. -/
theorem quenchedPathSelection (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 :=
  quenchedPathSelection_givenR_cond Reinsert.reinsertionStmt_holds d _hd cstar _hcstar

end SpontaneousStochasticity.Provider
