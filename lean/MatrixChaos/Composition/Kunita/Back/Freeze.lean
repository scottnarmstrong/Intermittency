module

public import MatrixChaos.Composition.Kunita.Back.Grid
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.BackInv.Assembly.Sigma
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Frozen.measurable_compSigma_compE

/-! # Moments of the step of `Y` at a point known at the later time

The field `y ↦ Y_{u',u}(y) - y - c (W_u(y) - W_{u'}(y))` is measurable for the noise band `[u', u]`,
hence independent of `𝓕_{u,t}`, and continuous in `y`; so its `m`-th moment at a point `Z`
measurable for `𝓕_{u,t}` is bounded by the uniform bound of its moments at fixed points (freezing,
`sections/07-pf-composition.tex:3`; third clause of Proposition 3.3(ii)).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Freezing the step of `Y`.** If `E ‖Y_{u',u}(y) - y - c (W_u(y) - W_{u'}(y))‖^m ≤ w` for every `y`,
the same holds at a point `Z` measurable for `𝓕_{u,t}`. -/
theorem compFlow_back_lintegral_step_pow_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u' u t : ℝ≥0}
    (hu'u : u' ≤ u) (c : ℝ) {m : ℕ} {w : ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y)‖ₑ ^ m ∂P ≤ w)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[compSigma P W u t] Z) :
    ∫⁻ ω, ‖compInvFlow φ u' u ω (Z ω) - Z ω - c • (W u ω (Z ω) - W u' ω (Z ω))‖ₑ ^ m ∂P ≤ w := by
  have hband : ∀ y, Measurable[compSigma P W u' u]
      fun ω => compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y) := fun y =>
    (((measurable_compSigma_compE hd hQ hW hg hφ hu'u y).1.sub_const y)).sub
      ((measurable_compSigma_increment (P := P) (W := W) hu'u le_rfl y).const_smul c)
  have hAm : ∀ y, Measurable fun ω => compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y) :=
    fun y => (hband y).mono (backFlow_compSigma_le hW u' u) le_rfl
  have hAc : ∀ ω, Continuous fun y => compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y) :=
    fun ω => ((hφ.diffeo u' u hu'u ω).2.2.continuous.sub continuous_id).sub
      (((hW.smooth u ω).continuous.sub (hW.smooth u' ω).continuous).const_smul c)
  have hind : Indep (⨆ y, MeasurableSpace.comap
      (fun ω => compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y)) inferInstance)
      (compSigma P W u t) P :=
    indep_of_indep_of_le_left (hW.indep_compSigma_bands u' u t).symm (iSup_le fun y => (hband y).comap_le)
  have key := randomPoint_lintegral_enorm_pow_le (P := P) (backFlow_compSigma_le hW u t)
    (A := fun ω y => compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y)) hAc hAm hind (m := m)
    (w := fun _ => w) hw hZ (H := fun _ => 1) measurable_const
  simpa using key

end MatrixChaos
