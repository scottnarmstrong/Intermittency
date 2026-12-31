module

public import MatrixChaos.Composition.Kunita.Back.JacHalf.Step
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Kunita.Back.JacHalf.Cocycle
import MatrixChaos.Frozen.measurable_compSigma_compE
import MatrixChaos.Composition.Kunita.Back.JacHalf.Norm
import MatrixChaos.Composition.Kunita.Back.JacMoment
import MatrixChaos.Composition.Kunita.Back.JacStep.Freeze
import MatrixChaos.Composition.Kunita.Back.JacStep.Limit

/-! # Moments of the rows of `E_{u,t}(x)` and of their steps

For `z_u = row i of E_{u,t}(x)` and `X_u = Y_{u,t}(x)`: the moments of `z_u` of order `≤ 8` are bounded
uniformly in `u ≤ t` (`compFlow_exists_lintegral_compE_le` and the entrywise bound
`jacHalf_enorm_pow_le`), the step `z_{u'} - z_u` has fourth moment `≤ K (u - u')²` and the step error
`z_{u'} - z_u - √g(u') D(W_u - W_{u'})(X_u) z_u` has second moment `≤ C (δ + η²) δ`, by the row
cocycle `z_{u'} = E_{u',u}(X_u)ᵀ z_u`, the freezing of `Back/JacHalf/Step.lean` and the moments of
`Back/JacMoment.lean`, `Back/JacStep/Limit.lean` (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem jacRow_edist {a b : ℝ≥0} (h : a ≤ b) : edist a b = ENNReal.ofReal ((b - a : ℝ≥0) : ℝ) := by
  rw [edist_dist, NNReal.dist_eq, NNReal.coe_sub h, abs_sub_comm, abs_of_nonneg (by simp [h])]

/-- The measurable row `z_u = (E_{u,t}(x))_{i·}` as an element of `EuclideanSpace`. -/
theorem jacHalf_measurable_row (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hg : Continuous g) (hφ : IsCompFlow P W g φ) {u t : ℝ≥0} (hut : u ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Measurable[compSigma P W u t] fun ω => (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp ((measurable_pi_apply i).comp
    (measurable_compSigma_compE hd hQ hW hg hφ hut x).2)

/-- **Moments of order `≤ 8` of the rows of `E_{u,t}(x)`.** -/
theorem compFlow_exists_lintegral_row_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {u : ℝ≥0}, u ≤ t → ∀ {k : ℕ}, k ≤ 8 →
      ∫⁻ ω, ‖(WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))‖ₑ ^ k ∂P ≤ ENNReal.ofReal M := by
  obtain ⟨C, hC⟩ := compFlow_exists_lintegral_compE_le hd hQ hW hg hφ t
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨1 + (d : ℝ) ^ 4 * C, by positivity, fun {u} hut {k} hk => ?_⟩
  have hm : Measurable fun ω => (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) :=
    (jacHalf_measurable_row hd hQ hW hg hφ hut x i).mono (backFlow_compSigma_le hW u t) le_rfl
  have hpt : ∀ ω, ‖(WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))‖ₑ ^ k ≤
      1 + ENNReal.ofReal ((d : ℝ) ^ 3) * ∑ m, ‖compE φ u t ω x i m‖ₑ ^ 8 := fun ω => by
    have h8 := jacHalf_enorm_pow_le (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) 3
    simp only [Fintype.card_fin] at h8
    refine (le_total ‖(WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))‖ₑ 1).elim
      (fun h => ?_) (fun h => ?_)
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h hk).trans (h8.trans le_add_self)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
  · calc _ ≤ 1 + ENNReal.ofReal ((d : ℝ) ^ 3) * ∑ _m : Fin d, (C : ℝ≥0∞) := by
          gcongr with m
          exact hC hut le_rfl x i m
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
              (by norm_num) (by positivity)]
          simp [pow_succ, mul_assoc]
  · exact fun m _ => (((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.measurable.comp hm).enorm).pow_const 8

/-- **The steps of the rows of `E_{u,t}(x)`.** -/
theorem compFlow_exists_back_row_step_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t →
      ∫⁻ ω, ‖(WithLp.toLp 2 (compE φ u' t ω x i) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (compE φ u t ω x i)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * ((u - u' : ℝ≥0) : ℝ) ^ 2) ∧
      ∀ {η : ℝ}, (∀ a ∈ Set.Icc u' u, ∀ b ∈ Set.Icc u' u,
        |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∫⁻ ω, ‖(WithLp.toLp 2 (compE φ u' t ω x i) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (compE φ u t ω x i) - Real.sqrt (g u') • fderiv ℝ (fun y => W u ω y - W u' ω y)
          (compInvFlow φ u t ω x) (WithLp.toLp 2 (compE φ u t ω x i))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (C * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := compFlow_exists_lintegral_row_le hd hQ hW hg hφ t x i
  obtain ⟨C4, hC4⟩ := compFlow_exists_lintegral_compE_sub_one_le hd hQ hW hg hφ t
  obtain ⟨C2, hC20, hC2⟩ := compFlow_exists_back_jac_step_sq_le hd hQ hW hg hφ t
  refine ⟨((d * d : ℕ) : ℝ) ^ 2 * C4 * M, ((d * d : ℕ) : ℝ) ^ 1 * C2 * M, by positivity,
    by positivity, fun {u' u} hu'u hut => ⟨?_, fun {η} hη => ?_⟩⟩
  all_goals
    have hrow : ∀ᵐ ω ∂P, ∀ j, (WithLp.toLp 2 (compE φ u' t ω x i) : EuclideanSpace ℝ (Fin d)) j =
        ∑ m, (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) m *
          compE φ u' u ω (compInvFlow φ u t ω x) m j := by
      filter_upwards [ae_compE_entry_comp hd hQ hW hg hφ] with ω hω j
      exact hω u' u t hu'u hut x i j
    have hX := (measurable_compSigma_compE hd hQ hW hg hφ hut x).1
    have hz := jacHalf_measurable_row hd hQ hW hg hφ hut x i
  · have := compFlow_back_row_step_lintegral_le hd hQ hW hg hφ hu'u 0 1 (w := C4 * edist u' u ^ 2)
      (fun y p => by simpa using hC4 hu'u hut y p.1 p.2) hX hz hrow
    simp only [zero_smul, sub_zero] at this
    refine this.trans ?_
    have hδ0 : (0 : ℝ) ≤ ((u - u' : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc _ ≤ ENNReal.ofReal (((d * d : ℕ) : ℝ) ^ (1 + 1)) * (C4 * edist u' u ^ 2) *
          ENNReal.ofReal M := by
          gcongr
          exact hM hut (by norm_num)
      _ = _ := by
          rw [jacRow_edist hu'u, show (C4 : ℝ≥0∞) = ENNReal.ofReal C4 from
            (ENNReal.ofReal_coe_nnreal).symm, ← ENNReal.ofReal_pow hδ0,
            ← ENNReal.ofReal_mul C4.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  · have := compFlow_back_row_step_lintegral_le hd hQ hW hg hφ hu'u (Real.sqrt (g u')) 0
      (w := ENNReal.ofReal (C2 * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ)))
      (fun y p => by simpa using hC2 hu'u hut hη y p.1 p.2) hX hz hrow
    refine this.trans ?_
    have hδ0 : (0 : ℝ) ≤ ((u - u' : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc _ ≤ ENNReal.ofReal (((d * d : ℕ) : ℝ) ^ (0 + 1)) *
          ENNReal.ofReal (C2 * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ)) *
          ENNReal.ofReal M := by
          gcongr
          exact hM hut (by norm_num)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

end MatrixChaos
