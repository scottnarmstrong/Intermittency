module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Driver.TwoPoint
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Inverse.Sup
import MatrixChaos.Composition.BackInv.Step.Sup

/-! # A random majorant of the Hessian of an increment of a flow driver

For an increment `f = V_{u'} - V_u` of a flow driver, a random variable `Θ` with `E Θ^{d+2} ≲ (u' - u)^{(d+2)/2}`
and `‖f''(y)‖ ≤ Θ (1 + ‖y‖)²` for all `y` simultaneously (the Kolmogorov supremum bound, `weightedSup`,
applied to the entries of the Hessian; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The entries of the Hessian of `f` at `y`. -/
private noncomputable def hessianEntries (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : Fin d × Fin d → EuclideanSpace ℝ (Fin d) :=
  fun ij => iteratedFDeriv ℝ 2 f y ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]

private theorem continuous_eval_two (m : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    Continuous fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) => T m :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) m).continuous

private theorem norm_entries_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))) :
    ‖fun ij : Fin d × Fin d => T ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]‖ ≤
      ‖T‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ij =>
    (T.le_opNorm _).trans (by simp [Fin.prod_univ_two])

omit [IsProbabilityMeasure P] in
/-- A moment of a vector from a real majorant. -/
theorem kunita_lintegral_enorm_pow_le {E : Type*} [NormedAddCommGroup E] {q : ℕ}
    {X : Ω → E} {Y : Ω → ℝ} (e : ∀ ω, ‖X ω‖ ≤ Y ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hi : Integrable (fun ω => Y ω ^ q) P) {c : ℝ} (hc : ∫ ω, Y ω ^ q ∂P ≤ c) :
    ∫⁻ ω, ‖X ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal c := by
  have e' : ∀ ω, ‖X ω‖ₑ ^ q ≤ ENNReal.ofReal (Y ω ^ q) := fun ω => by
    rw [ENNReal.ofReal_pow (hY0 ω), ← ofReal_norm]
    gcongr
    exact e ω
  refine (lintegral_mono e').trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => pow_nonneg (hY0 ω) q)]
  exact ENNReal.ofReal_le_ofReal hc

/-- A bilinear map is controlled by its values on the basis. -/
private theorem norm_bilin_le_of_basis (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : ∀ i j, ‖T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ B) :
    ‖T‖ ≤ (d : ℝ) ^ 2 * B := by
  have hB0 : 0 ≤ B ∨ d = 0 := by
    by_cases hd : d = 0
    · exact Or.inr hd
    · exact Or.inl ((norm_nonneg _).trans (hB ⟨0, Nat.pos_of_ne_zero hd⟩ ⟨0, Nat.pos_of_ne_zero hd⟩))
  have hcoord (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |v i| ≤ ‖v‖ := by
    simpa using PiLp.norm_apply_le v i
  have hexp (v w : EuclideanSpace ℝ (Fin d)) : T v w = ∑ i, ∑ j, (v i * w j) •
      T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v,
      ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, mul_smul,
      Finset.smul_sum, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hbd : ∀ v w : EuclideanSpace ℝ (Fin d), ‖T v w‖ ≤ (d : ℝ) ^ 2 * B * ‖v‖ * ‖w‖ := by
    intro v w
    rw [hexp]
    calc _ ≤ ∑ i, ∑ j, ‖(v i * w j) • T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖v‖ * ‖w‖ * B := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (mul_le_mul (hcoord v i) (hcoord w j) (abs_nonneg _) (norm_nonneg _))
            (hB i j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by simp; ring
  have hmain : 0 ≤ (d : ℝ) ^ 2 * B := by
    rcases hB0 with h0 | h0
    · positivity
    · subst h0; simp
  refine ContinuousLinearMap.opNorm_le_bound _ hmain fun v => ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hmain (norm_nonneg v)) fun w => by
    simpa [mul_assoc] using hbd v w

/-- **Random majorant of the Hessian.** -/
theorem IsFlowDriver.exists_hessian_majorant (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∃ Θ : Ω → ℝ≥0∞, Measurable Θ ∧
      ∫⁻ ω, Θ ω ^ (d + 2) ∂P ≤ ENNReal.ofReal (C * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 2 : ℕ) : ℝ) / 2)) ∧
      ∀ ω y, ‖fderiv ℝ (fderiv ℝ (fun z => V u' ω z - V u ω z)) y‖ₑ ≤
        Θ ω * ENNReal.ofReal ((1 + ‖y‖) ^ 2) := by
  obtain ⟨C₁, h₁⟩ := h.moment (d + 2)
  obtain ⟨C₂, h₂⟩ := h.integral_norm_jet_sub_rpow_le (d + 2)
  obtain ⟨C₀, hC₀, hW⟩ := lintegral_weightedSup_pow_le.{0, u} (d := d) (q := d + 2) le_rfl
    (G := Fin d × Fin d → EuclideanSpace ℝ (Fin d))
  set q := d + 2 with hq
  refine ⟨(d : ℝ) ^ (2 * q) * (C₀ * (max C₁ 0 + max C₂ 0)), by positivity, fun {u u'} hu huu' hu' => ?_⟩
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  set f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ω z => V u' ω z - V u ω z
    with hf
  have hfd : ∀ ω, ContDiff ℝ 3 (f ω) := fun ω => (h.smooth u' ω).sub (h.smooth u ω)
  have hfm : ∀ z, StronglyMeasurable fun ω => f ω z := fun z =>
    ((h.measurable u' z).sub (h.measurable u z)).stronglyMeasurable
  set A : EuclideanSpace ℝ (Fin d) → Ω → Fin d × Fin d → EuclideanSpace ℝ (Fin d) :=
    fun y ω => hessianEntries (f ω) y with hA
  have hAc : ∀ ω, Continuous fun y => A y ω := fun ω => by
    refine continuous_pi fun ij => ?_
    exact (continuous_eval_two _).comp ((hfd ω).continuous_iteratedFDeriv (m := 2) (by norm_num))
  have hAm : ∀ y, Measurable (A y) := fun y => by
    refine Measurable.of_eval fun ij => ?_
    exact ((continuous_eval_two _).comp_stronglyMeasurable
      (measurable_jet_comp hfd hfm (n := 2) (by norm_num) (Y := fun _ => y) measurable_const)).measurable
  have hAn : ∀ y ω, ‖A y ω‖ ≤ ‖iteratedFDeriv ℝ 2 (f ω) y‖ := fun y ω => norm_entries_le _
  have hAsub : ∀ y z ω, ‖A y ω - A z ω‖ ≤ ‖iteratedFDeriv ℝ 2 (f ω) y - iteratedFDeriv ℝ 2 (f ω) z‖ :=
    fun y z ω => norm_entries_le (iteratedFDeriv ℝ 2 (f ω) y - iteratedFDeriv ℝ 2 (f ω) z)
  have hq2 : (0 : ℝ) ≤ δ ^ ((q : ℝ) / 2) := Real.rpow_nonneg hδ0 _
  have hL : ∀ y, ∫⁻ ω, ‖A y ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (max C₁ 0 * δ ^ ((q : ℝ) / 2)) := fun y => by
    obtain ⟨hi, hb⟩ := h₁ 2 (by norm_num) u u' y hu huu' hu'
    exact kunita_lintegral_enorm_pow_le (Y := fun ω => ‖iteratedFDeriv ℝ 2 (f ω) y‖)
      (fun ω => hAn y ω) (fun _ => norm_nonneg _) hi
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq2))
  have hM : ∀ y z, ∫⁻ ω, ‖A y ω - A z ω‖ₑ ^ q ∂P ≤
      ENNReal.ofReal (max C₂ 0 * δ ^ ((q : ℝ) / 2) * ‖y - z‖ ^ q) := fun y z => by
    obtain ⟨hi, hb⟩ := h₂ 2 (by norm_num) u u' y z hu huu' hu'
    exact kunita_lintegral_enorm_pow_le
      (Y := fun ω => ‖iteratedFDeriv ℝ 2 (f ω) y - iteratedFDeriv ℝ 2 (f ω) z‖)
      (fun ω => hAsub y z ω) (fun _ => norm_nonneg _) hi
      (hb.trans (by gcongr; exact le_max_left _ _))
  have hws := hW P A 0 (M := max C₂ 0 * δ ^ ((q : ℝ) / 2)) (L := max C₁ 0 * δ ^ ((q : ℝ) / 2))
    (by positivity) (by positivity) hAm hAc (hL 0) hM
  have hmeas : Measurable (weightedSup A 0) := by
    have hrw : weightedSup A 0 = fun ω => ⨆ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖A y ω‖ * ((1 + ‖y - 0‖) ^ 2)⁻¹) := by
      funext ω
      refine iSup_congr fun y => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    rw [hrw]
    exact compFlow_measurable_iSup
      (A := fun y ω => ENNReal.ofReal (‖A y ω‖ * ((1 + ‖y - 0‖) ^ 2)⁻¹))
      (fun y => ENNReal.measurable_ofReal.comp (((hAm y).norm).mul_const _))
      (fun ω => ENNReal.continuous_ofReal.comp (((hAc ω).norm).mul (Continuous.inv₀ (by fun_prop) fun y => by positivity)))
  refine ⟨fun ω => ENNReal.ofReal ((d : ℝ) ^ 2) * weightedSup A 0 ω, hmeas.const_mul _, ?_, fun ω y => ?_⟩
  · simp only [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine (mul_le_mul' le_rfl hws).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← pow_mul, hq]
    ring
  · have hT : ‖fderiv ℝ (fderiv ℝ (f ω)) y‖ ≤ (d : ℝ) ^ 2 * ‖A y ω‖ := by
      refine norm_bilin_le_of_basis _ fun i j => ?_
      have : fderiv ℝ (fderiv ℝ (f ω)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          A y ω (i, j) := by
        simp only [hA, hessianEntries, iteratedFDeriv_two_apply]
        rfl
      rw [this]
      exact norm_le_pi_norm (A y ω) (i, j)
    have h1 := enorm_le_weightedSup_mul A 0 y ω
    rw [sub_zero] at h1
    calc ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y‖ₑ
        = ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f ω)) y‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2) * ‖A y ω‖ₑ := by
        rw [← ofReal_norm (A y ω), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hT
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl h1

end MatrixChaos
