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

/-! # Moments of the Jacobian step of `Y` at a point known at the later time

The field `y ↦ (E_{u',u}(y) - 1)_{ij} - c (D(W_u - W_{u'})(y) e_i)_j` is measurable for the noise band
`[u', u]`, hence independent of `𝓕_{u,t}`, and continuous in `y`; so its `m`-th moment at a point `Z`
measurable for `𝓕_{u,t}` is bounded by the uniform bound of its moments at fixed points (freezing,
as in `Back/Freeze.lean`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Freezing the Jacobian step of `Y`.** If `E |(E_{u',u}(y) - 1)_{ij} - c (D(W_u - W_{u'})(y) e_i)_j|^m ≤ w`
for every `y`, the same holds at a point `Z` measurable for `𝓕_{u,t}`. -/
theorem compFlow_back_lintegral_jac_step_pow_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u' u t : ℝ≥0}
    (hu'u : u' ≤ u) (c : ℝ) (i j : Fin d) {m : ℕ} {w : ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖(compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j‖ₑ ^ m ∂P ≤ w)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[compSigma P W u t] Z) :
    ∫⁻ ω, ‖(compE φ u' u ω (Z ω) - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) (Z ω) (EuclideanSpace.single i 1) j‖ₑ ^ m ∂P ≤ w := by
  have hs (ω : Ω) : ContDiff ℝ 1 fun z => W u ω z - W u' ω z :=
    (((hW.smooth u ω).sub (hW.smooth u' ω)).of_le (by norm_num))
  have hD (y : EuclideanSpace ℝ (Fin d)) : Measurable[compSigma P W u' u]
      fun ω => fderiv ℝ (fun z => W u ω z - W u' ω z) y := by
    refine (measurable_fderiv_comp (m := compSigma P W u' u) hs
      (fun y => (measurable_compSigma_increment (P := P) (W := W) hu'u le_rfl y).stronglyMeasurable)
      (measurable_const (a := y))).measurable
  have hband : ∀ y, Measurable[compSigma P W u' u] fun ω => (compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j := fun y =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_compSigma_compE hd hQ hW hg hφ hu'u y).2.sub_const 1))).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.measurable.comp
          (hD y))).const_mul c)
  have hAm : ∀ y, Measurable fun ω => (compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j := fun y =>
    (hband y).mono (backFlow_compSigma_le hW u' u) le_rfl
  have hE (ω : Ω) : ContDiff ℝ 1 fun y => (compInvFlow φ u' u ω y : Fin d → ℝ) :=
    PiLp.contDiff_ofLp.comp (hφ.diffeo u' u hu'u ω).2.2
  have hAc : ∀ ω, Continuous fun y => (compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j := fun ω => by
    refine Continuous.sub ?_ (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp
        ((hs ω).continuous_fderiv one_ne_zero))))
    have := (hE ω).continuous_fderiv one_ne_zero
    simp only [compE, jacobian, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact ((continuous_apply j).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp
      this)).sub continuous_const
  have hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => (compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j) inferInstance)
      (compSigma P W u t) P :=
    indep_of_indep_of_le_left (hW.indep_compSigma_bands u' u t).symm
      (iSup_le fun y => (hband y).comap_le)
  have key := randomPoint_lintegral_enorm_pow_le (P := P) (backFlow_compSigma_le hW u t)
    (A := fun ω y => (compE φ u' u ω y - 1) i j -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j) hAc hAm hind
    (m := m) (w := fun _ => w) hw hZ (H := fun _ => 1) measurable_const
  simpa using key

end MatrixChaos
