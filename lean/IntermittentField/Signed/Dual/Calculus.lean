module

public import IntermittentField.Signed.Dual.Compare
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# Calculus of the dual norm: lower semicontinuity, test norms, the `L²` bound

* `sgdual_le_liminf`: `sobolevNegNorm` is lower semicontinuous for pointwise convergence on tests;
* `sgdual_testNorm_le`, `sgdual_hasSobolevNormLE_testNorm`: the test norm `sobolevNormSq` and SS's
  `HasSobolevNormLE` (order `s ≥ 0`) compare up to `(2π)^s`;
* `sgdual_le_L2`: for `s ≥ 0` the dual norm is at most the `L²` norm.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform SpontaneousStochasticity MatrixChaos Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-- Lower semicontinuity of the dual norm along pointwise convergence on tests. -/
theorem sgdual_le_liminf {s : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {L : ι → (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    {L₀ : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    (h : ∀ Φ, Tendsto (fun i ↦ L i Φ) l (𝓝 (L₀ Φ))) :
    sobolevNegNorm s L₀ ≤ liminf (fun i ↦ sobolevNegNorm s (L i)) l := by
  refine iSup₂_le fun Φ hΦ => ?_
  rw [← ((h Φ).enorm).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun i => le_iSup₂_of_le Φ hΦ le_rfl)

/-- Weights of order `s ≥ 0`: `(1+4π²|ξ|²)^s ≤ (2π)^{2s} (1+|ξ|²)^s`. -/
theorem sgdual_weight_pos_le {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s ≤ ((2 * Real.pi) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
  have h4 : 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ (2 * Real.pi * (2 * Real.pi)) * (1 + ‖ξ‖ ^ 2) := by
    nlinarith [Real.two_le_pi, sq_nonneg ‖ξ‖]
  have hc : ((2 * Real.pi) ^ s) ^ 2 = (2 * Real.pi * (2 * Real.pi)) ^ s := by
    rw [sq, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [hc, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h4 hs

/-- Weights of order `s ≥ 0`: `(1+|ξ|²)^s ≤ (1+4π²|ξ|²)^s`. -/
theorem sgdual_weight_pos_ge {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s := by
  have h : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖ξ‖)]) hs

private theorem sgdual_test_integrable (φ : TestFunction (⊤ : TopologicalSpace.Opens
    (EuclideanSpace ℝ (Fin d))) ℝ ⊤) : Integrable (⇑φ) ∧ MemLp (⇑φ) 2 :=
  ⟨φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport,
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport⟩

/-- Test norm bound from SS's `H^s` bounds of the entries (`s ≥ 0`). -/
theorem sgdual_testNorm_le {s : ℝ} (hs : 0 ≤ s)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (C : Fin d → Fin d → ℝ)
    (hC : ∀ i j, HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ Φ i j (WithLp.toLp 2 y))
      (C i j)) :
    sobolevNormSq s Φ ≤ ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2 * ∑ i, ∑ j, C i j ^ 2) := by
  have hiff i j := (sgdual_hasSobolevNormLE_iff s (sgdual_test_integrable (Φ i j)).1
    (sgdual_test_integrable (Φ i j)).2 (C i j)).mp (hC i j)
  have hK : 0 ≤ ((2 * Real.pi) ^ s) ^ 2 := by positivity
  calc sobolevNormSq s Φ ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) *
        ∑ i, ∑ j, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ => ?_
        simp only [← Finset.mul_sum]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sgdual_weight_pos_le hs ξ)) le_rfl
    _ = ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) * ∑ i, ∑ j,
          ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
            sgdual_measurable_term (sgdual_test_integrable (Φ i j)).1 s]
        congr 1
        exact Finset.sum_congr rfl fun i _ =>
          lintegral_finsetSum _ fun j _ => sgdual_measurable_term (sgdual_test_integrable (Φ i j)).1 s
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) * ∑ i, ∑ j, ENNReal.ofReal (C i j) ^ 2 :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hiff i j).2)
    _ = _ := by
        rw [ENNReal.ofReal_mul hK]
        simp only [← ENNReal.ofReal_pow (hiff _ _).1,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Converse (`s ≥ 0`): each entry of a test matrix has SS `H^s` norm at most
`(sobolevNormSq s Φ)^{1/2}`. -/
theorem sgdual_hasSobolevNormLE_testNorm {s : ℝ} (hs : 0 ≤ s)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (i j : Fin d) :
    HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ Φ i j (WithLp.toLp 2 y))
      (Real.sqrt (sobolevNormSq s Φ).toReal) := by
  rw [sgdual_hasSobolevNormLE_iff s (sgdual_test_integrable (Φ i j)).1
    (sgdual_test_integrable (Φ i j)).2]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (sobolevNormSq_lt_top s Φ).ne]
  refine lintegral_mono fun ξ => ?_
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (sgdual_weight_pos_ge hs ξ)) le_rfl)
  refine mul_le_mul' le_rfl ?_
  exact (Finset.single_le_sum (f := fun b => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
          ((Φ i b x : ℝ) : ℂ)) ξ‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
          ((Φ a b x : ℝ) : ℂ)) ξ‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ i))

/-- Cauchy–Schwarz for finite sums in `ℝ≥0∞`. -/
theorem sgdual_sum_mul_le {ι : Type*} [Fintype ι] (a b : ι → ℝ≥0∞) :
    ∑ i, a i * b i ≤ (∑ i, a i ^ 2) ^ (1 / 2 : ℝ) * (∑ i, b i ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι) hh
    (f := a) (g := b) (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
  simpa only [lintegral_count, tsum_fintype, Pi.mul_apply, ENNReal.rpow_two] using this

private theorem sgdual_lintegral_mul_le {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : AEMeasurable f) (hg : AEMeasurable g) :
    ∫⁻ x, f x * g x ≤ (∫⁻ x, f x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hh hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using this

/-- For `s ≥ 0` the dual norm of an `L²` matrix field is at most its `L²` norm. -/
theorem sgdual_le_L2 {s : ℝ} (hs : 0 ≤ s)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ i j, MemLp (fun x ↦ F x i j) 2) :
    sobolevNegNorm s (fun Φ ↦ funPairing (testMatrix Φ) F) ≤
      (∑ i, ∑ j, ∫⁻ x, ‖F x i j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine iSup₂_le fun Φ hΦ => ?_
  have hΦ' i j := sgdual_test_integrable (Φ i j)
  -- the `L²` norm of the test matrix is at most its `H^s` norm
  have hA : ∑ i, ∑ j, ∫⁻ x, ‖Φ i j x‖ₑ ^ 2 ≤ 1 := by
    refine le_trans ?_ hΦ
    have e i j : ∫⁻ x, ‖Φ i j x‖ₑ ^ 2 = ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 (fun x :
        EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
      refine Eq.trans (lintegral_congr fun x => ?_)
        (sgdual_lintegral_fourier_sq (hΦ' i j).1.ofReal (hΦ' i j).2.ofReal).symm
      simp only [← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs]
    simp only [e]
    have hm i j : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        (hΦ' i j).1.ofReal).enorm.measurable.pow_const 2
    calc _ = ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∑ i, ∑ j,
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
          rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hm i j]
          exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hm i j).symm
      _ ≤ sobolevNormSq s Φ := by
          refine lintegral_mono fun ξ => le_mul_of_one_le_left zero_le ?_
          exact ENNReal.one_le_ofReal.mpr
            (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hs)
  have hp : funPairing (testMatrix Φ) F = ∑ i, ∑ j, ∫ x, Φ i j x * F x i j := by
    unfold funPairing
    simp only [frob_eq_sum_entries, testMatrix, Matrix.of_apply]
    have hi i j : Integrable (fun x => Φ i j x * F x i j) := (hΦ' i j).2.integrable_mul (hF i j)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  have hhalf (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_mul_natCast]; norm_num
  show ‖funPairing (testMatrix Φ) F‖ₑ ≤ _
  rw [hp]
  calc _ ≤ ∑ i, ∑ j, ‖∫ x, Φ i j x * F x i j‖ₑ :=
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => enorm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ∫⁻ x, ‖Φ i j x‖ₑ * ‖F x i j‖ₑ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun x => enorm_mul _ _))
    _ ≤ ∑ i, ∑ j, (∫⁻ x, ‖Φ i j x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖F x i j‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sgdual_lintegral_mul_le
          (hΦ' i j).2.aestronglyMeasurable.enorm (hF i j).aestronglyMeasurable.enorm
    _ = ∑ p : Fin d × Fin d, (∫⁻ x, ‖Φ p.1 p.2 x‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖F x p.1 p.2‖ₑ ^ 2) ^ (1 / 2 : ℝ) := (Fintype.sum_prod_type' _).symm
    _ ≤ _ := sgdual_sum_mul_le _ _
    _ ≤ 1 ^ (1 / 2 : ℝ) * _ := by
        simp only [hhalf, Fintype.sum_prod_type' (fun i j => ∫⁻ x, ‖Φ i j x‖ₑ ^ 2),
          Fintype.sum_prod_type' (fun i j => ∫⁻ x, ‖F x i j‖ₑ ^ 2)]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num)) le_rfl
    _ = _ := by rw [ENNReal.one_rpow, one_mul]

end IntermittentField
