module

import MatrixChaos.Provider.kunitaBackward_compFlow
public import MatrixChaos.Frozen.Defs.fieldStochSum
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.jacobian

/-! # `kunitaBackward_compFlow`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:243-245`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(ii), (e.comp.back): the backward equations of `Y_{s,t} = φ_{s,t}⁻¹` and `E_{s,t}`. -/
theorem kunitaBackward_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ θ ∈ ({1, 1 / 2} : Set ℝ), TendstoInMeasure P
      (fun n ω => fieldStochSum θ (fun u => Real.sqrt (g u)) W (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω)
      atTop (fun ω => compInvFlow φ s t ω x - x)) ∧
    ∀ θ ∈ ({1, 1 / 2} : Set ℝ), ∀ i j, TendstoInMeasure P
      (fun n ω => fieldStochSumMul θ (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
        (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ) (fun u ω => compInvFlow φ u t ω x)
        s t (2 ^ n) ω i j)
      atTop (fun ω => (compE φ s t ω x - 1) i j) :=
  by exact MatrixChaos.Provider.kunitaBackward_compFlow hd hQ hW hg hφ hst x

end MatrixChaos
