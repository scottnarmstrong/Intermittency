module

public import MatrixChaos.Frozen.Defs.fieldStochSum
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma

import MatrixChaos.Composition.Kunita.Forward.Adapted
import MatrixChaos.Composition.Kunita.Forward.Strat
import MatrixChaos.Composition.Kunita.Forward.Sums
import MatrixChaos.Composition.Kunita.Unique.Noise

/-! Proof of `MatrixChaos.kunitaEquation_compFlow` (Proposition 3.3(i), `sections/01-statements.tex:235`): the four
clauses are `compFlow_measurable_compSigma`, `compFlow_tendstoInMeasure_fieldStochSum`,
`compFlow_tendstoInMeasure_fieldStochSum_half` and the uniqueness `kunita_ae_eq_compNoise` applied to
`X' = φ_{s,·}(x)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]

variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), `01-statements.tex:235` and (e.comp.flow): `φ_{s,t}(x) = x - ∫_s^t √g(u) W(du, φ_{s,u}(x))`,
Itô = Stratonovich, unique among continuous solutions adapted to `(𝓕_{s,t})_t`. -/
theorem kunitaEquation_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) (s : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ t, s ≤ t → Measurable[compSigma P W s t] (fun ω => φ s t ω x)) ∧
    (∀ t, s ≤ t → TendstoInMeasure P (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t (2 ^ n) ω)
      atTop (fun ω => x - φ s t ω x)) ∧
    (∀ t, s ≤ t → TendstoInMeasure P (fun n ω => fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t (2 ^ n) ω)
      atTop (fun ω => x - φ s t ω x)) ∧
    ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, ContinuousOn (fun t => X t ω) (Set.Ici s)) →
      (∀ t, s ≤ t → Measurable[compSigma P W s t] (X t)) →
      (∀ t, s ≤ t → TendstoInMeasure P (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W X s t (2 ^ n) ω)
        atTop (fun ω => x - X t ω)) →
      ∀ᵐ ω ∂P, ∀ t, s ≤ t → X t ω = φ s t ω x := by
  have h1 : ∀ t, s ≤ t → Measurable[compSigma P W s t] (fun ω => φ s t ω x) := fun t ht =>
    compFlow_measurable_compSigma hd hQ hW hφ ht x
  have h2 : ∀ t, s ≤ t → TendstoInMeasure P (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u))
      W (fun u ω => φ s u ω x) s t (2 ^ n) ω) atTop (fun ω => x - φ s t ω x) := fun t ht =>
    compFlow_tendstoInMeasure_fieldStochSum hd hQ hW hg hφ ht x
  refine ⟨h1, h2, fun t ht => compFlow_tendstoInMeasure_fieldStochSum_half hd hQ hW hg hφ ht x,
    fun X hXc hXm hXs => ?_⟩
  refine kunita_ae_eq_compNoise hd hQ hW hg s x hXc (fun ω => ?_) hXm h1 hXs h2
  exact (hφ.continuous ω).comp (g := fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
    φ p.1 p.2.1 ω p.2.2) (f := fun t : ℝ≥0 => (s, t, x)) (Continuous.continuousOn (by fun_prop))
    fun t ht => ht
