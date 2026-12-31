module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.compEulerBack
import MatrixChaos.Composition.Backward.Version
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.BackInv.Assembly.Export

/-! # A `C¹` version of the backward flow equal to `φ_{s,t}⁻¹` almost surely

Assembly of `exists_backward_C1_version` (a `C¹` version `F` of the backward Euler limits),
`IsCompFlow.compInvFlow_ae_eq_backFlow` (`φ_{s,t}⁻¹ = F` a.s.): the common input of the proofs of
`tendsto_compEulerBack` and `measurable_compSigma_compE`.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- For `s ≤ t` there is a `C¹` version `F` (derivative `J`) of the backward flow, `compSigma`
-measurable and with `L²`-convergent dyadic Euler compositions and Jacobians, and
`φ_{s,t}⁻¹ = F` almost surely. -/
theorem IsCompFlow.exists_backFlow_version (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∃ (F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (J : Ω → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ ω y, HasFDerivAt (F ω) (J ω y) y) ∧ (∀ᵐ ω ∂P, compInvFlow φ s t ω = F ω) ∧
      ∀ x, (Measurable[compSigma P W s t] (fun ω => F ω x) ∧
          Measurable[compSigma P W s t] (fun ω => J ω x)) ∧
        (MemLp (fun ω => F ω x) 2 P ∧ Tendsto (fun n : ℕ =>
          eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - F ω x) 2 P) atTop (𝓝 0)) ∧
        (MemLp (fun ω => J ω x) 2 P ∧ Tendsto (fun n : ℕ =>
          eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x) 2 P)
          atTop (𝓝 0)) := by
  obtain ⟨F, J, -, -, hFd, hm⟩ := exists_backward_C1_version hd hQ hW hg
  have hq x := (hm s t hst x).2 2 le_rfl
  refine ⟨F s t, J s t, fun ω y => hFd ω s t hst y, ?_, fun x =>
    ⟨(hm s t hst x).1, ⟨(hq x).1.1, (hq x).2.1⟩, (hq x).1.2, (hq x).2.2⟩⟩
  exact hφ.compInvFlow_ae_eq_backFlow hd hQ hW hg hst
    (fun ω => continuous_iff_continuousAt.2 fun y => (hFd ω s t hst y).continuousAt)
    (fun y => ((hm s t hst y).1.1).mono (backFlow_compSigma_le hW s t) le_rfl)
    fun y => (hq y).2.1

end MatrixChaos
