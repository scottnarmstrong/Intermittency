module

import MatrixChaos.Provider.kunitaEquation_compFlow
public import MatrixChaos.Frozen.Defs.fieldStochSum
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma

/-! # `kunitaEquation_compFlow`

Source: *Matrix multiplicative chaos*,
`sections/01-statements.tex:235; sections/01-statements.tex:222-225 (e.comp.flow)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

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
      ∀ᵐ ω ∂P, ∀ t, s ≤ t → X t ω = φ s t ω x :=
  by exact MatrixChaos.Provider.kunitaEquation_compFlow hd hQ hW hg hφ s x

end MatrixChaos
