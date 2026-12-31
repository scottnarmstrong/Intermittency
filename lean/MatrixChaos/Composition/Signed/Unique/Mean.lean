module

public import MatrixChaos.Composition.Signed.Unique.Pairing
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Law.Position.Means
import MatrixChaos.Composition.Signed.Ibp.Basic
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The mean of `⟨Φ, E_t⟩`

`sections/07-pf-composition.tex:12-13`: `E⟨Φ, E_t⟩ = ∫ tr Φ`. By the integration by parts of `Pairing`,
`⟨Φ, E_t⟩ = ∫ g(x) · Y_t(x) dx`, where `Y_t(x) - x` has a Gaussian law not depending on `x` and
`E[Y_t(x)] = x`; Fubini's theorem and a second integration by parts (with `Y = id`) give the mean.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A jointly measurable `f` with integrable sections of `L¹(P)`-norm at most `b x`, `b` integrable,
is integrable on `P × volume`. -/
private theorem integrable_uncurry_of_bound {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable (Function.uncurry f)) (hint : ∀ x, Integrable (fun ω => f ω x) P)
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Integrable b)
    (hle : ∀ x, ∫ ω, ‖f ω x‖ ∂P ≤ b x) : Integrable (Function.uncurry f) (P.prod volume) := by
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hint, ?_⟩
  refine hb.mono' (hm.stronglyMeasurable.norm.integral_prod_left).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  exact (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (hle x)

/-- `E⟨Φ, E_t⟩ = ∫ tr Φ`, and `⟨Φ, E_t⟩` is integrable. -/
theorem IsCompFlow.integrable_and_integral_funPairing_compE (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) (t : ℝ≥0)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Integrable (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω)) P ∧
      ∫ ω, funPairing (testMatrix Φ) (compE φ 0 t ω) ∂P = ∫ x, ∑ i, Φ i i x := by
  classical
  have h0 := IsIsotropicDivFreeCov.apply_zero hd hQ
  have ht : (0 : ℝ≥0) ≤ t := bot_le
  have hb x := MatrixChaos.tendsto_compEulerBack hd hQ hW continuous_const hφ ht x
  have hlaw x := hasLaw_compInvFlow_sub_of_tendsto hd hQ hW h0 hγ ht x (hb x).1
  have hmean x := integral_compInvFlow_of_tendsto hd hQ hW h0 hγ t x (hb x).1
  -- the `L¹`-norm of `Y_t(x) - x` does not depend on `x`
  have hC x : ∫ ω, ‖compInvFlow φ 0 t ω x - x‖ ∂P = ∫ ω, ‖compInvFlow φ 0 t ω 0 - 0‖ ∂P :=
    ((hlaw x).identDistrib (hlaw 0)).comp measurable_norm |>.integral_eq
  set C := ∫ ω, ‖compInvFlow φ 0 t ω 0 - 0‖ ∂P
  have hYj x j : Integrable (fun ω => compInvFlow φ 0 t ω x j) P :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp (hmean x).1)
  have hbound x j : ∫ ω, ‖compInvFlow φ 0 t ω x j‖ ∂P ≤ ‖x‖ + C := by
    have hi : Integrable (fun ω => ‖compInvFlow φ 0 t ω x - x‖) P :=
      ((hb x).1.1.sub (memLp_const x)).integrable one_le_two |>.norm
    calc ∫ ω, ‖compInvFlow φ 0 t ω x j‖ ∂P
        ≤ ∫ ω, (‖compInvFlow φ 0 t ω x - x‖ + ‖x‖) ∂P :=
          integral_mono (hYj x j).norm (hi.add (integrable_const _)) fun ω =>
            (PiLp.norm_apply_le _ j).trans (norm_le_norm_sub_add _ _)
      _ = ‖x‖ + C := by
          rw [integral_add hi (integrable_const _), hC x, integral_const, probReal_univ, one_smul,
            add_comm]
  let H : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x =>
    ∑ j, (jacobian (fun z i => Φ i j z) x).trace * compInvFlow φ 0 t ω x j
  have hHint : Integrable (Function.uncurry H) (P.prod volume) := by
    have hH : ∀ j, Integrable (Function.uncurry fun ω x =>
        (jacobian (fun z i => Φ i j z) x).trace * compInvFlow φ 0 t ω x j) (P.prod volume) := by
      intro j
      obtain ⟨hc, hs⟩ := continuous_and_hasCompactSupport_trace_jacobian fun i => Φ i j
      refine integrable_uncurry_of_bound (b := fun x =>
        |(jacobian (fun z i => Φ i j z) x).trace| * (‖x‖ + C)) ?_ (fun x => (hYj x j).const_mul _)
        ?_ fun x => ?_
      · exact (hc.measurable.comp measurable_snd).mul
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp
            (hφ.measurable_uncurry_compInvFlow t))
      · exact ((hc.abs.mul (continuous_norm.add continuous_const)).integrable_of_hasCompactSupport
          hs.abs.mul_right)
      · simp only [norm_mul, integral_const_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound x j) (abs_nonneg _)
    simpa only [H, Function.uncurry_def, Finset.sum_apply] using integrable_finsetSum _ fun j _ => hH j
  have hF ω : funPairing (testMatrix Φ) (compE φ 0 t ω) = -∫ x, H ω x :=
    hφ.funPairing_compE_eq t Φ ω
  have hid : ∀ x, jacobian (fun y : EuclideanSpace ℝ (Fin d) => (y : Fin d → ℝ)) x = 1 := by
    intro x
    rw [show (fun y : EuclideanSpace ℝ (Fin d) => (y : Fin d → ℝ)) =
      fun y => ((id y : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) from rfl,
      jacobian_eq_toMatrix_fderiv id, fderiv_id]
    exact LinearMap.toMatrix_id _
  have hibp := integral_frob_jacobian_transpose
    (Y := fun y : EuclideanSpace ℝ (Fin d) => (y : Fin d → ℝ))
    ((PiLp.contDiff_ofLp (𝕜 := ℝ) ..).comp contDiff_id)
    (Φ := fun i j x => Φ i j x) (fun i j => ((Φ i j).contDiff).of_le (by simp))
    fun i j => (Φ i j).hasCompactSupport
  refine ⟨by simp_rw [hF]; exact hHint.integral_prod_left.neg, ?_⟩
  calc ∫ ω, funPairing (testMatrix Φ) (compE φ 0 t ω) ∂P = -∫ ω, (∫ x, H ω x) ∂P := by
        simp_rw [hF]; exact integral_neg _
    _ = -∫ x, (∫ ω, H ω x ∂P) := by rw [integral_integral_swap hHint]
    _ = -∫ x, ∑ j, (jacobian (fun z i => Φ i j z) x).trace * x j := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [H]
        rw [integral_finsetSum _ fun j _ => (hYj x j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        congr 1
        exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
          (hmean x).1).trans (by rw [(hmean x).2]; rfl)
    _ = ∫ x, ∑ i, Φ i i x := by
        rw [← hibp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp [hid, frob, Matrix.trace]

end MatrixChaos
