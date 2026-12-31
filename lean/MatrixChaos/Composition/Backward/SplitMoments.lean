module

public import MatrixChaos.Composition.Backward.Moments
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Driver.Measurable
import Mathlib.Analysis.MeanInequalitiesPow

/-! Endpoint increments of joined backward Euler schemes, estimated by freezing
the noise on the later interval and using the chain rule. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s r t : ℝ≥0}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Backward Euler compositions are smooth in their initial point. -/
theorem backFlow_contDiff_euler (hW : IsCompNoise P W Q) (hst : s ≤ t) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    ContDiff ℝ 1 (compEulerBack W g s t N ω) := by
  rw [compEulerBack_eq_flowEuler W g hst N hN]
  exact contDiff_flowEuler (fun v ω => ((hW.smooth t ω).sub (hW.smooth (t - v) ω)).of_le (by simp)) _ ω

/-- A triangle inequality for moments of sums. -/
theorem backFlow_lintegral_add_pow_le {F : Type*} [NormedAddCommGroup F] {f k : Ω → F}
    {q : ℕ} (hq : 1 ≤ q) (hm : AEMeasurable (fun ω => ‖f ω‖ₑ ^ q) P) :
    (∫⁻ ω, ‖f ω + k ω‖ₑ ^ q ∂P) ≤
      (2 : ℝ≥0∞) ^ (q - 1) * ((∫⁻ ω, ‖f ω‖ₑ ^ q ∂P) + ∫⁻ ω, ‖k ω‖ₑ ^ q ∂P) := by
  have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h (ω : Ω) : ‖f ω + k ω‖ₑ ^ q ≤ (2 : ℝ≥0∞) ^ (q - 1) * (‖f ω‖ₑ ^ q + ‖k ω‖ₑ ^ q) := by
    refine (pow_le_pow_left' (enorm_add_le _ _) q).trans ?_
    simpa only [← hc, ENNReal.rpow_natCast] using
      ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f ω‖ₑ ‖k ω‖ₑ hqr
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const_mul', lintegral_add_left' hm]
  simp

private theorem backFlow_freeze_le [IsProbabilityMeasure P] (hW : IsCompNoise P W Q)
    {H : Ω × Ω → ℝ≥0∞}
    (hm : Measurable[@Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)] H)
    {L : Ω → ℝ≥0∞} (h : ∀ ω, (∫⁻ ω', H (ω, ω') ∂P) ≤ L ω) :
    (∫⁻ ω, H (ω, ω) ∂P) ≤ ∫⁻ ω, L ω ∂P :=
  (backFlow_lintegral_freeze hW hm).le.trans (lintegral_mono h)

/-- Products of interval σ-algebras embed in the ambient product σ-algebra. -/
theorem backFlow_prod_le (hW : IsCompNoise P W Q) :
    @Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r) ≤
      @Prod.instMeasurableSpace Ω Ω mΩ mΩ := by
  have h₁ := (@measurable_fst Ω Ω mΩ mΩ).mono le_rfl (backFlow_compSigma_le hW r t)
  have h₂ := (@measurable_snd Ω Ω mΩ mΩ).mono le_rfl (backFlow_compSigma_le hW s r)
  have hm : @Measurable (Ω × Ω) (Ω × Ω) _ 
      (@Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)) id := h₁.prodMk h₂
  simpa only [MeasurableSpace.comap_id] using hm.comap_le

/-- The diagonal of a test measurable for two interval σ-algebras is ambient-measurable. -/
theorem backFlow_measurable_diag (hW : IsCompNoise P W Q)
    {F : Type*} [MeasurableSpace F] {f : Ω × Ω → F}
    (hf : Measurable[@Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)] f) :
    Measurable (fun ω => f (ω, ω)) := by
  have hm : Measurable f := hf.mono (backFlow_prod_le (s := s) (r := r) (t := t) hW) le_rfl
  exact hm.comp (measurable_id.prodMk measurable_id)

private theorem backFlow_freeze_mul_le [IsProbabilityMeasure P] (hW : IsCompNoise P W Q)
    {F : Type*} [NormedRing F] [MeasurableSpace F] [BorelSpace F] [MeasurableMul₂ F]
    {U : Ω × Ω → F} {V : Ω → F} {q : ℕ} {C : ℝ≥0∞}
    (hU : Measurable[@Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)] U)
    (hV : Measurable[compSigma P W r t] V)
    (h : ∀ ω, (∫⁻ ω', ‖U (ω, ω')‖ₑ ^ q ∂P) ≤ C) :
    (∫⁻ ω, ‖U (ω, ω) * V ω‖ₑ ^ q ∂P) ≤ C * ∫⁻ ω, ‖V ω‖ₑ ^ q ∂P := by
  have hU₀ := hU.mono (backFlow_prod_le hW) le_rfl
  have hV₀ := hV.mono (backFlow_compSigma_le hW r t) le_rfl
  rw [← lintegral_const_mul C (hV₀.enorm.pow_const q)]
  refine backFlow_freeze_le (s := s) (r := r) (t := t) hW (H := fun p => ‖U p * V p.1‖ₑ ^ q) ?_ (fun ω => ?_)
  · let _ : MeasurableSpace (Ω × Ω) := @Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)
    exact (hU.mul (hV.comp measurable_fst)).enorm.pow_const q
  calc
    _ ≤ ∫⁻ ω', ‖U (ω, ω')‖ₑ ^ q * ‖V ω‖ₑ ^ q ∂P := by
      refine lintegral_mono fun ω' => ?_
      rw [← mul_pow]
      refine pow_le_pow_left' ?_ _
      simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg (U (ω, ω')))]
      exact ENNReal.ofReal_le_ofReal (norm_mul_le _ _)
    _ = (∫⁻ ω', ‖U (ω, ω')‖ₑ ^ q ∂P) * ‖V ω‖ₑ ^ q :=
      lintegral_mul_const _ ((hU₀.comp measurable_prodMk_left).enorm.pow_const q)
    _ ≤ _ := mul_le_mul_of_nonneg_right (h ω) zero_le

omit mΩ in
/-- Evaluate an interval-measurable continuous field at a point sampled from another interval. -/
theorem backFlow_measurable_eval {X F : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {m₁ m₂ : MeasurableSpace Ω}
    {A : Ω → X → F} (hA : ∀ ω, Continuous (A ω)) (hAm : ∀ x, Measurable[m₂] (fun ω => A ω x))
    {Y : Ω → X} (hYm : Measurable[m₁] Y) :
    Measurable[@Prod.instMeasurableSpace Ω Ω m₁ m₂] (fun p : Ω × Ω => A p.2 (Y p.1)) := by
  have h := measurable_uncurry_of_continuous_of_measurable (m := m₂) (u := fun x ω => A ω x) hA hAm
  exact h.comp ((hYm.comp (@measurable_fst Ω Ω m₁ m₂)).prodMk (@measurable_snd Ω Ω m₁ m₂))

/-- Compare the join of two backward Euler schemes with each of its components,
using the small-time moment of the interval that was added. -/
theorem backFlow_join_moments [IsProbabilityMeasure P] (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (T : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    ∃ K : ℝ≥0, ∀ {s r t : ℝ≥0}, s ≤ r → r ≤ t → t ≤ T → ∀ {N : ℕ}, 0 < N → ∀ x : EuclideanSpace ℝ (Fin d),
      let A := compEulerBack W g s r N
      let B := compEulerBack W g r t N
      let F (ω : Ω) := A ω ∘ B ω
      (∫⁻ ω, ‖F ω x - B ω x‖ₑ ^ q ∂P) ≤ K * edist s r ^ ((q : ℝ) / 2) ∧
      (∫⁻ ω, ‖fderiv ℝ (F ω) x - fderiv ℝ (B ω) x‖ₑ ^ q ∂P) ≤ K * edist s r ^ ((q : ℝ) / 2) ∧
      (∫⁻ ω, ‖F ω x - A ω x‖ₑ ^ q ∂P) ≤ K * edist r t ^ ((q : ℝ) / 2) ∧
      (∫⁻ ω, ‖fderiv ℝ (F ω) x - fderiv ℝ (A ω) x‖ₑ ^ q ∂P) ≤ K * edist r t ^ ((q : ℝ) / 2) := by
  obtain ⟨C, _, hC⟩ := backFlow_euler_moments hd hQ hW hg T hq
  let k : ℝ≥0 := (2 : ℝ≥0) ^ (q - 1)
  let K := max C (max (C * C) (k * (C * C + C * C)))
  have hK₁ : (C : ℝ≥0∞) ≤ (K : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hK₂ : (C : ℝ≥0∞) * C ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 ((le_max_left _ _).trans (le_max_right _ _))
  have hK₃ : (2 : ℝ≥0∞) ^ (q - 1) * ((C : ℝ≥0∞) * C + (C : ℝ≥0∞) * C) ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
    have e : (2 : ℝ≥0∞) ^ (q - 1) = (k : ℝ≥0∞) := by
      rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_pow]
    rw [e, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 ((le_max_right (C * C) _).trans (le_max_right C _))
  refine ⟨K, fun {s r t} hsr hrt ht {N} hN x => ?_⟩
  let A := compEulerBack W g s r N
  let B := compEulerBack W g r t N
  let D (ω : Ω) (y : E d) := fderiv ℝ (A ω) y
  let J (ω : Ω) := fderiv ℝ (B ω) x
  let Y (ω : Ω) := B ω x
  let δ₁ := edist s r ^ ((q : ℝ) / 2)
  let δ₂ := edist r t ^ ((q : ℝ) / 2)
  let m := @Prod.instMeasurableSpace Ω Ω (compSigma P W r t) (compSigma P W s r)
  have hA (ω) : ContDiff ℝ 1 (A ω) := backFlow_contDiff_euler hW hsr hN ω
  have hB (ω) : ContDiff ℝ 1 (B ω) := backFlow_contDiff_euler hW hrt hN ω
  have hAm (y : E d) : Measurable[compSigma P W s r] (fun ω => A ω y) :=
    (backFlow_measurable_euler hW hsr hN y).1
  have hDm (y : E d) : Measurable[compSigma P W s r] (fun ω => D ω y) :=
    (backFlow_measurable_euler hW hsr hN y).2
  obtain ⟨hYm, hJm⟩ := backFlow_measurable_euler (g := g) hW hrt hN x
  have hY₀ : Measurable Y := hYm.mono (backFlow_compSigma_le hW r t) le_rfl
  have hJ₀ : Measurable J := hJm.mono (backFlow_compSigma_le hW r t) le_rfl
  have hf := @measurable_fst Ω Ω (compSigma P W r t) (compSigma P W s r)
  have hs := @measurable_snd Ω Ω (compSigma P W r t) (compSigma P W s r)
  have hA₂ : Measurable[m] (fun p : Ω × Ω => A p.2 (Y p.1)) :=
    backFlow_measurable_eval (fun ω => (hA ω).continuous) hAm hYm
  have hD₂ : Measurable[m] (fun p : Ω × Ω => D p.2 (Y p.1)) :=
    backFlow_measurable_eval (fun ω => (hA ω).continuous_fderiv one_ne_zero) hDm hYm
  have hfderiv (ω : Ω) : fderiv ℝ (A ω ∘ B ω) x = D ω (Y ω) * J ω :=
    fderiv_comp _ ((hA ω).differentiable one_ne_zero _) ((hB ω).differentiable one_ne_zero _)
  have hAself (y : E d) := hC hsr (hrt.trans ht) hN y x
  have hBself := hC hrt ht hN x x
  have hC₁ : (∫⁻ ω, ‖A ω (Y ω) - Y ω‖ₑ ^ q ∂P) ≤ C * δ₁ := by
    simpa only [lintegral_const, measure_univ, mul_one, Pi.sub_def, Function.comp_apply] using backFlow_freeze_le (s := s) (r := r) (t := t) hW
      ((hA₂.sub (hYm.comp hf)).enorm.pow_const q) (fun ω => (hAself (Y ω)).1)
  have hC₂ : (∫⁻ ω, ‖(D ω (Y ω) - 1) * J ω‖ₑ ^ q ∂P) ≤ (C : ℝ≥0∞) * C * δ₁ := by
    exact (backFlow_freeze_mul_le (s := s) (r := r) (t := t) hW (hD₂.sub measurable_const) hJm
      (fun ω => (hAself (Y ω)).2.2.1)).trans
        ((mul_le_mul_of_nonneg_left hBself.2.2.2.2 zero_le).trans_eq (by
          change (C : ℝ≥0∞) * δ₁ * C = C * C * δ₁
          rw [mul_right_comm]))
  have hp (ω : Ω) : edist (Y ω) x = ‖Y ω - x‖ₑ := edist_eq_enorm_sub _ _
  have finish {Z : Ω → ℝ≥0∞}
      (h : (∫⁻ ω, Z ω ∂P) ≤ ∫⁻ ω, C * edist (Y ω) x ^ q ∂P) :
      (∫⁻ ω, Z ω ∂P) ≤ (C : ℝ≥0∞) * C * δ₂ := by
    rw [lintegral_const_mul _ (hY₀.edist measurable_const |>.pow_const q)] at h
    simp_rw [hp] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hBself.1 zero_le).trans_eq (mul_assoc _ _ _).symm)
  have hC₃ : (∫⁻ ω, ‖A ω (Y ω) - A ω x‖ₑ ^ q ∂P) ≤ (C : ℝ≥0∞) * C * δ₂ := by
    apply finish
    exact backFlow_freeze_le (s := s) (r := r) (t := t) hW ((hA₂.sub ((hAm x).comp hs)).enorm.pow_const q)
      (fun ω => (hAself (Y ω)).2.1)
  have hC₄ : (∫⁻ ω, ‖D ω (Y ω) - D ω x‖ₑ ^ q ∂P) ≤ (C : ℝ≥0∞) * C * δ₂ := by
    apply finish
    exact backFlow_freeze_le (s := s) (r := r) (t := t) hW ((hD₂.sub ((hDm x).comp hs)).enorm.pow_const q)
      (fun ω => (hAself (Y ω)).2.2.2.1)
  have hC₅ : (∫⁻ ω, ‖D ω (Y ω) * (J ω - 1)‖ₑ ^ q ∂P) ≤ (C : ℝ≥0∞) * C * δ₂ := by
    exact (backFlow_freeze_mul_le (s := s) (r := r) (t := t) hW hD₂ (hJm.sub measurable_const)
      (fun ω => (hAself (Y ω)).2.2.2.2)).trans
        ((mul_le_mul_of_nonneg_left hBself.2.2.1 zero_le).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨hC₁.trans (mul_le_mul_of_nonneg_right hK₁ zero_le), ?_,
    hC₃.trans (mul_le_mul_of_nonneg_right hK₂ zero_le), ?_⟩
  · change (∫⁻ ω, ‖fderiv ℝ (A ω ∘ B ω) x - J ω‖ₑ ^ q ∂P) ≤ K * δ₁
    have e (ω : Ω) : fderiv ℝ (A ω ∘ B ω) x - J ω = (D ω (Y ω) - 1) * J ω := by
      rw [hfderiv, sub_mul, one_mul]
    simp_rw [e]
    exact hC₂.trans (mul_le_mul_of_nonneg_right hK₂ zero_le)
  · change (∫⁻ ω, ‖fderiv ℝ (A ω ∘ B ω) x - D ω x‖ₑ ^ q ∂P) ≤ K * δ₂
    have hDm' : Measurable (fun ω => D ω (Y ω)) :=
      backFlow_measurable_diag (s := s) (r := r) (t := t) hW hD₂
    have hsplit (ω : Ω) : fderiv ℝ (A ω ∘ B ω) x - D ω x =
        D ω (Y ω) * (J ω - 1) + (D ω (Y ω) - D ω x) := by
      rw [hfderiv, mul_sub, mul_one, sub_add_sub_cancel]
    simp_rw [hsplit]
    refine (backFlow_lintegral_add_pow_le (one_le_two.trans hq)
      ((hDm'.mul (hJ₀.sub measurable_const)).enorm.pow_const q).aemeasurable).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add hC₅ hC₄) zero_le).trans (by
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK₃ zero_le)

end MatrixChaos
