module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.BackInv.Assembly.Sigma
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Frozen.measurable_compSigma_compE

/-! # The Jacobian step error of `Y` against a weight known at the later time

The matrix field `A_y = (E_{u',u}(y) - 1) - c (D(W_u - W_{u'})(y) e_m)_j` (indexed by `(m, j)`) is
measurable for the noise band `[u', u]`, hence independent of `𝓕_{u,t}`, and continuous in `y`; so
for a point `Z` and a weight `H` measurable for `𝓕_{u,t}`, `E[H ‖A_Z‖^q] ≤ w E[H]` as soon as
`E ‖A_y‖^q ≤ w` for every `y` (freezing with a weight, the `H = 1` case being
`compFlow_back_lintegral_jac_step_pow_le`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

theorem jacHalf_measurable_toLp_pi {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → Fin d × Fin d → ℝ} (h : ∀ p, Measurable[m] fun ω => f ω p) :
    Measurable[m] fun ω => (WithLp.toLp 2 (f ω) : EuclideanSpace ℝ (Fin d × Fin d)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp ((@measurable_pi_iff _ _ _ m _ _).2 h)

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The error matrix `(E_{u',u}(y) - 1) - c (D(W_u - W_{u'})(y) e_m)_j`, as a vector indexed by `(m, j)`. -/
@[expose] noncomputable def jacStepErr (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u' u : ℝ≥0) (c : ℝ)
    (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => (compE φ u' u ω y - 1) p.1 p.2 -
    c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single p.1 1) p.2

/-- The Jacobian step error of `Y` is measurable for the noise band `[u', u]`. -/
theorem measurable_jacStepErr_band (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u' u : ℝ≥0}
    (hu'u : u' ≤ u) (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W u' u] fun ω => jacStepErr φ W u' u c ω y := by
  have hs (ω : Ω) : ContDiff ℝ 1 fun z => W u ω z - W u' ω z :=
    (((hW.smooth u ω).sub (hW.smooth u' ω)).of_le (by norm_num))
  have hD : Measurable[compSigma P W u' u] fun ω => fderiv ℝ (fun z => W u ω z - W u' ω z) y :=
    (measurable_fderiv_comp (m := compSigma P W u' u) hs
      (fun y => (measurable_compSigma_increment (P := P) (W := W) hu'u le_rfl y).stronglyMeasurable)
      (measurable_const (a := y))).measurable
  refine jacHalf_measurable_toLp_pi fun p => ?_
  exact ((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp
    ((measurable_compSigma_compE hd hQ hW hg hφ hu'u y).2.sub_const 1))).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p.1 1)).continuous.measurable.comp
        hD)).const_mul c)

/-- **Freezing the Jacobian step error of `Y` with a weight.** -/
theorem compFlow_back_lintegral_mul_jacStepErr_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u' u t : ℝ≥0}
    (hu'u : u' ≤ u) (c : ℝ) {m : ℕ} {w : ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖jacStepErr φ W u' u c ω y‖ₑ ^ m ∂P ≤ w)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[compSigma P W u t] Z) {H : Ω → ℝ≥0∞}
    (hH : Measurable[compSigma P W u t] H) :
    ∫⁻ ω, H ω * ‖jacStepErr φ W u' u c ω (Z ω)‖ₑ ^ m ∂P ≤ ∫⁻ ω, H ω * w ∂P := by
  have hs (ω : Ω) : ContDiff ℝ 1 fun z => W u ω z - W u' ω z :=
    (((hW.smooth u ω).sub (hW.smooth u' ω)).of_le (by norm_num))
  have hband : ∀ y, Measurable[compSigma P W u' u] fun ω => jacStepErr φ W u' u c ω y := fun y =>
    measurable_jacStepErr_band hd hQ hW hg hφ hu'u c y
  have hAm : ∀ y, Measurable fun ω => jacStepErr φ W u' u c ω y := fun y =>
    (hband y).mono (backFlow_compSigma_le hW u' u) le_rfl
  have hE (ω : Ω) : ContDiff ℝ 1 fun y => (compInvFlow φ u' u ω y : Fin d → ℝ) :=
    PiLp.contDiff_ofLp.comp (hφ.diffeo u' u hu'u ω).2.2
  have hAc : ∀ ω, Continuous fun y => jacStepErr φ W u' u c ω y := fun ω => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
    refine Continuous.sub ?_ (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p.1 1)).continuous.comp
        ((hs ω).continuous_fderiv one_ne_zero))))
    have := (hE ω).continuous_fderiv one_ne_zero
    simp only [compE, jacobian, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact ((continuous_apply p.2).comp ((ContinuousLinearMap.apply ℝ _
      (EuclideanSpace.single p.1 1)).continuous.comp this)).sub continuous_const
  have hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => jacStepErr φ W u' u c ω y) inferInstance)
      (compSigma P W u t) P :=
    indep_of_indep_of_le_left (hW.indep_compSigma_bands u' u t).symm (iSup_le fun y => (hband y).comap_le)
  exact randomPoint_lintegral_enorm_pow_le (P := P) (backFlow_compSigma_le hW u t)
    (A := fun ω y => jacStepErr φ W u' u c ω y) hAc hAm hind (m := m) (w := fun _ => w) hw hZ hH

end MatrixChaos
