module

import MatrixChaos.Provider.tendsto_compEulerBack
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.jacobian

/-! # `tendsto_compEulerBack`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:241-245`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(ii), Itô-free form (without the backward Itô equations (e.comp.back), whose form with
Riemann sums is stated separately): for `s ≤ t` and `x`, the backward Euler compositions over the dyadic
partitions of `[s, t]` converge in `L²(P)` to `Y_{s,t}(x)`, and the transposed Jacobians of these compositions
(the backward Euler products for `E_{s,t}(x)`) converge in `L²(P)` to `E_{s,t}(x)`. -/
theorem tendsto_compEulerBack (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (MemLp (fun ω => compInvFlow φ s t ω x) 2 P ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - compInvFlow φ s t ω x) 2 P)
        atTop (𝓝 0)) ∧
    TendstoInL2 P
      (fun (n : ℕ) ω => (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ)
      atTop (fun ω => compE φ s t ω x) :=
  by exact MatrixChaos.Provider.tendsto_compEulerBack hd hQ hW hg hφ hst x

end MatrixChaos
