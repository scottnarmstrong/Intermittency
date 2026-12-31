module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Forward.Version
import MatrixChaos.Composition.Inverse.FlowEvents
import MatrixChaos.Composition.Inverse.Diffeo
import MatrixChaos.Composition.Inverse.Assembly

/-! Proof of `MatrixChaos.exists_isCompFlow`: Proposition 3.3(i), second assertion, first part: the solution has a
version which is a flow of `C¹` diffeomorphisms (non-vacuity of `IsCompFlow`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), second assertion, first part: the solution has a version which is a flow
of `C¹` diffeomorphisms of `ℝ^d` (continuous in `(s, t, x)` with its Jacobian). This is also the
non-vacuity of `IsCompFlow`. -/
theorem exists_isCompFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    ∃ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsCompFlow P W g φ := by
  obtain ⟨F, J, hm, _, hc, hJ, hD, hlim⟩ := exists_forward_C1_version hd hQ hW hg
  have hEuler s t hst x := (hlim s t hst x).2.1
  have hcomp := compFlow_ae_diag_and_cocycle hd hQ hW hg hm hc hEuler
  have hproper : ∀ᵐ ω ∂P, ∀ n : ℕ, IsProperMap (F 0 n ω) := by
    refine ae_all_iff.2 fun n => compFlow_ae_isProperMap_of_dyadic hd hQ hW hg
      (show (0 : ℝ≥0) ≤ n from zero_le) (hm 0 n) (fun ω => ?_)
      (hEuler 0 n zero_le)
    exact (hc ω).comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => (show (0 : ℝ≥0) ≤ (n : ℝ≥0) from zero_le))
  have hdiffeo : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ContDiff ℝ 1 (F s t ω) ∧
      Function.Bijective (F s t ω) ∧ ContDiff ℝ 1 (Function.invFun (F s t ω)) := by
    filter_upwards [hcomp, hproper] with ω hω hprop s t hst
    exact compFlow_cocycle_diffeo (hc ω) (hJ ω) (hD ω) hω.1 hω.2 hprop hst
  obtain ⟨F', hF', _⟩ := exists_isCompFlow_modification hm hc hJ hD
    (fun s t hst x => ⟨(hlim s t hst x).1, hEuler s t hst x⟩) hdiffeo
  exact ⟨F', hF'⟩

end MatrixChaos.Provider
