module

import SpontaneousStochasticity.Provider.QuenchedPathSelection
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.SignInvariant
public import MarkovProcess.Feller.Semigroup
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Quenched path selection and spontaneous stochasticity -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- Quenched path selection and spontaneous stochasticity (SS Theorem 1.1).
The viscous witness is specified by its unique defining property. -/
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
  by exact SpontaneousStochasticity.Provider.quenchedPathSelection d _hd cstar _hcstar

end SpontaneousStochasticity
