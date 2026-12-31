module

public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Forward.Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Adaptedness of the flow to the noise of its time band

The positions of the Euler compositions of `[s, u]` are `compSigma P W s u`-measurable, and so is
the limit `φ_{s,u}(x)`: an almost sure limit of band-measurable maps is measurable for the band
augmented by the null sets (`sections/01-statements.tex:235`, first clause of Proposition 3.3(i)).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- An Euler composition over times of `[s, u]` is `compSigma P W s u`-measurable at a point. -/
theorem measurable_compSigma_flowEuler (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {s u : ℝ≥0} {c : ℝ≥0 → ℝ≥0 → ℝ} {π : List ℝ≥0}
    (hπ : ∀ w ∈ π, w ∈ Set.Icc s u) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W s u] fun ω => flowEuler (fun u ω y => -W u ω y) c π ω x :=
  ((hW.isFlowDriver_forward hd hQ s u).measurable_flowEuler_band le_rfl hπ).comp
    (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure P] in
/-- **Clause 1 of Proposition 3.3(i).** `φ_{s,t}(x)` is measurable for the noise of the band
`[s, t]`. -/
theorem compFlow_measurable_compSigma (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable[compSigma P W s t] fun ω => φ s t ω x := by
  refine measurable_compSigma_of_tendstoInMeasure hW (F := fun n ω => compEulerFlow W g s t (2 ^ n) ω x)
    (fun n => ?_) (hφ.measurable s t x)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hφ.tendsto_euler s t hst x).2)
  rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
  exact measurable_compSigma_flowEuler hd hQ hW (fun _ => mem_Icc_of_mem_gridOn hst) x

end MatrixChaos
