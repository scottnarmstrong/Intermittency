module

public import MatrixChaos.Composition.Kunita.Back.JacHalf.Freeze
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Kunita.Back.JacHalf.Norm

/-! # The step of the Jacobian row of `Y` at a point and a vector known at the later time

If `z' = E_{u',u}(X)ᵀ z` (the row cocycle) with `X, z` measurable for `𝓕_{u,t}`, the vector
`z' - z - c D(W_u - W_{u'})(X) z` is the matrix error `jacStepErr` applied to `z`, so its
`2(r+1)`-th moment is at most `d^{2(r+1)} w E ‖z‖^{2(r+1)}` as soon as the entries of the error have
`2(r+1)`-th moments at most `w` at every fixed point (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The `2(r+1)`-th moment of the Jacobian row step at a known point and vector.** -/
theorem compFlow_back_row_step_lintegral_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u' u t : ℝ≥0}
    (hu'u : u' ≤ u) (c : ℝ) (r : ℕ) {w : ℝ≥0∞}
    (hw : ∀ (y : EuclideanSpace ℝ (Fin d)) (p : Fin d × Fin d), ∫⁻ ω, ‖(compE φ u' u ω y - 1) p.1 p.2 -
      c * fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single p.1 1) p.2‖ₑ ^ (2 * (r + 1)) ∂P ≤ w)
    {X z z' : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable[compSigma P W u t] X)
    (hz : Measurable[compSigma P W u t] z)
    (hrow : ∀ᵐ ω ∂P, ∀ j, z' ω j = ∑ m, z ω m * compE φ u' u ω (X ω) m j) :
    ∫⁻ ω, ‖z' ω - z ω - c • fderiv ℝ (fun y => W u ω y - W u' ω y) (X ω) (z ω)‖ₑ ^ (2 * (r + 1)) ∂P ≤
      ENNReal.ofReal (((d * d : ℕ) : ℝ) ^ (r + 1)) * w * ∫⁻ ω, ‖z ω‖ₑ ^ (2 * (r + 1)) ∂P := by
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hvec : ∀ y, ∫⁻ ω, ‖jacStepErr φ W u' u c ω y‖ₑ ^ (2 * (r + 1)) ∂P ≤
      ENNReal.ofReal (((d * d : ℕ) : ℝ) ^ (r + 1)) * w := fun y => by
    refine (lintegral_mono fun ω => jacHalf_enorm_pow_le (jacStepErr φ W u' u c ω y) r).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun p _ => ?_]
    · calc _ ≤ ENNReal.ofReal ((Fintype.card (Fin d × Fin d) : ℝ) ^ r) * ∑ _p : Fin d × Fin d, w := by
            gcongr with p
            exact hw y p
        _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          simp [Fintype.card_prod, pow_succ]
    · have := (measurable_jacStepErr_band hd hQ hW hg hφ hu'u c y).mono (backFlow_compSigma_le hW u' u) le_rfl
      exact ((((EuclideanSpace.proj p).continuous.measurable.comp this).enorm).pow_const _)
  have hH : Measurable[compSigma P W u t] fun ω => ‖z ω‖ₑ ^ (2 * (r + 1)) := (measurable_enorm.comp hz).pow_const _
  have key := compFlow_back_lintegral_mul_jacStepErr_le hd hQ hW hg hφ hu'u c hvec hX hH
  refine le_trans (lintegral_mono_ae ?_) (key.trans_eq ?_)
  · filter_upwards [hrow] with ω hω
    have hn : ‖z' ω - z ω - c • fderiv ℝ (fun y => W u ω y - W u' ω y) (X ω) (z ω)‖ ≤
        ‖z ω‖ * ‖jacStepErr φ W u' u c ω (X ω)‖ := by
      refine jacHalf_norm_le _ _ _ fun j => ?_
      rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, hω j, jacHalf_clm_apply _ (z ω) j]
      simp only [jacStepErr, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
        Finset.mul_sum, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ring_nf
    calc _ = ENNReal.ofReal (‖z' ω - z ω - c • fderiv ℝ (fun y => W u ω y - W u' ω y) (X ω) (z ω)‖ ^
          (2 * (r + 1))) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal ((‖z ω‖ * ‖jacStepErr φ W u' u c ω (X ω)‖) ^ (2 * (r + 1))) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn _)
      _ = _ := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]
  · rw [lintegral_mul_const _ (hH.mono (backFlow_compSigma_le hW u t) le_rfl), mul_comm]

end MatrixChaos
