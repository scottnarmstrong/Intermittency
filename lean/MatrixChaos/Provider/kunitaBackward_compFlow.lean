module

public import MatrixChaos.Frozen.Defs.fieldStochSum
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Kunita.Back.Half
import MatrixChaos.Composition.Kunita.Back.JacHalf.Final

/-! Proof of `MatrixChaos.kunitaBackward_compFlow` (Proposition 3.3(ii), (e.comp.back)): the
backward Itô and Stratonovich sums along `Y_{u,t}(x)` converge to `Y_{s,t}(x) - x`, and the backward
Jacobian sums along `(E_{u,t}(x), Y_{u,t}(x))` converge to `E_{s,t}(x) - 1`, for `θ ∈ {1, 1/2}`
(`sections/01-statements.tex:243-245`). Clause (A) is
`compFlow_tendstoInMeasure_back_fieldStochSum(_half)` and clause (B) is
`compFlow_tendstoInMeasure_back_jac_fieldStochSum(_half)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]

variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(ii), (e.comp.back): the backward equations of `Y_{s,t} = φ_{s,t}⁻¹` and
`E_{s,t}`. -/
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
      atTop (fun ω => (compE φ s t ω x - 1) i j) := by
  refine ⟨fun θ hθ => ?_, fun θ hθ i j => ?_⟩ <;> rcases hθ with rfl | hθ
  · exact MatrixChaos.compFlow_tendstoInMeasure_back_fieldStochSum hd hQ hW hg hφ hst x
  · rw [Set.mem_singleton_iff] at hθ; subst hθ
    exact MatrixChaos.compFlow_tendstoInMeasure_back_fieldStochSum_half hd hQ hW hg hφ hst x
  · exact MatrixChaos.compFlow_tendstoInMeasure_back_jac_fieldStochSum hd hQ hW hg hφ hst x i j
  · rw [Set.mem_singleton_iff] at hθ; subst hθ
    exact MatrixChaos.compFlow_tendstoInMeasure_back_jac_fieldStochSum_half hd hQ hW hg hφ hst x i j

end MatrixChaos.Provider
