module

public import MatrixChaos.Composition.Cocycle.DetStep
public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.RandomPoint.Freezing

/-! # Moment estimates for the determinant of the Euler Jacobian

For a flow driver whose increments satisfy `E[(tr J)²] = 0` and `E[tr(J²)] = 0` at every point
(`J` the Jacobian of an increment), the step matrices `B_k = b_k DΔ_kV(X_k)` of the Euler
Jacobian are traceless, have cubic variation `∑ ‖B_k‖³` of mean `O(∑ δ_k^{3/2})` and quadratic
variation `∑ tr(B_k²)` of second moment `O(∑ δ_k²)` (`sections/07-pf-composition.tex:3`; `tr DW = div W = 0`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The derivative field of an increment: random, continuous in the point, independent of the past. -/
private theorem stepField (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u')
    (hu' : u' ≤ Λ) :
    (∀ y, Measurable fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) ∧
    Indep (⨆ y, MeasurableSpace.comap (fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y)
      inferInstance) (𝓕 u) P :=
  h.measurable_indep_field hu huu' hu'
    (A := fun ω y => fderiv ℝ (fun z => V u' ω z - V u ω z) y)
    fun y => (h.stronglyMeasurable_jets u u' (flowDriver_stronglyMeasurable_increment_iSup u u' ·) y 0).1.measurable

/-- Moments of the derivative of an increment at a past-measurable point. -/
private theorem stepMoment [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) {m : ℕ} {c : ℝ}
    (hw : ∀ y, ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ m ∂P ≤ ENNReal.ofReal c)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[𝓕 u] Y) :
    Measurable (fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)) ∧
    ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)‖ₑ ^ m ∂P ≤ ENNReal.ofReal c := by
  have hf := stepField h hu huu' hu'
  have hc (ω : Ω) : Continuous (fun y => fderiv ℝ (fun z => V u' ω z - V u ω z) y) :=
    (h.contDiff_increment u u' ω).continuous_fderiv (by norm_num)
  refine ⟨(flowDriver_measurable_eval _ hc (fun y => (hf.1 y).stronglyMeasurable)
    (hY.mono (h.le u) le_rfl)), ?_⟩
  have := h.enorm_field_bound hu huu' hu' (A := fun ω y => fderiv ℝ (fun z => V u' ω z - V u ω z) y)
    (fun y => (h.stronglyMeasurable_jets u u' (flowDriver_stronglyMeasurable_increment_iSup u u' ·) y 0).1.measurable) hc (m := m)
    (w := fun _ => ENNReal.ofReal c) hw hY
  simpa using this.2 1 measurable_const

omit mΩ in
private theorem frobNorm_flowStepJac_le {b : ℝ≥0 → ℝ≥0 → ℝ} {B0 : ℝ} {τ : ℕ → ℝ≥0} {k : ℕ}
    (hb : |b (τ k) (τ (k + 1))| ≤ B0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    frobNorm (flowStepJac V b τ x k ω) ≤ |B0| * d *
      ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x)‖ := by
  have e : flowStepJac V b τ x k ω = b (τ k) (τ (k + 1)) • clmMatrix
      (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x)) := by
    simp only [flowStepJac, jacobian_eq_clmMatrix]
  rw [e, frobNorm_smul_eq, mul_assoc]
  exact mul_le_mul (hb.trans (le_abs_self _)) ((frobNorm_clmMatrix_le _).trans (by rw [mul_comm]))
    (frobNorm_nonneg _) (abs_nonneg _)

private theorem integrable_integral_le_of_lintegral_le [IsFiniteMeasure P] {f : Ω → ℝ}
    (hm : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 ≤ a)
    (hle : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal a) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ a := by
  have hi : Integrable f P := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (.of_forall h0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal ha hle

/-- The derivative of an increment at the `k`-th Euler position is adapted to the next time. -/
private theorem measurable_stepD (h : IsFlowDriver P 𝓕 s₀ Λ V) {b : ℝ≥0 → ℝ≥0 → ℝ} {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < N) :
    Measurable[𝓕 (τ (k + 1))] fun ω =>
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x) := by
  obtain ⟨h0, h1, h2⟩ := hτ k hk
  have hX := (h.measurable_flowEuler_steps (b := b) hτ x k hk.le).mono (h.mono _ _ h0 h1) le_rfl
  have hΔ : ∀ y, StronglyMeasurable[𝓕 (τ (k + 1))]
      fun ω => V (τ (k + 1)) ω y - V (τ k) ω y := fun y =>
    (h.measurable_increment ⟨h0, h1⟩ ⟨h0.trans h1, le_rfl⟩ h2 y).stronglyMeasurable
  exact (measurable_fderiv_comp (m := 𝓕 (τ (k + 1)))
    (fun ω => (h.contDiff_increment _ _ ω).of_le (by norm_num)) hΔ hX).measurable

/-- The cubic variation of the Euler Jacobian steps has mean `O(∑ δ_k^{3/2})`. -/
theorem IsFlowDriver.exists_lintegral_cubic_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B0) →
      ∀ (N : ℕ) (τ : ℕ → ℝ≥0), (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (∑ k ∈ range N, frobNorm (flowStepJac V b τ x k ω) ^ 3) ∂P ≤
        ENNReal.ofReal (C * ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le 3
  let K : ℝ := (|B0| * d) ^ 3
  have hK : 0 ≤ K := by positivity
  refine ⟨K * c, by positivity, fun b hb N τ hτ x => ?_⟩
  let X (k : ℕ) (ω : Ω) := flowEuler V b ((List.range (k + 1)).map τ) ω x
  let D (k : ℕ) (ω : Ω) := fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (X k ω)
  let δ (k : ℕ) : ℝ := ((τ (k + 1) - τ k : ℝ≥0) : ℝ)
  have hD (k : ℕ) (hk : k < N) : Measurable (D k) ∧
      ∫⁻ ω, ‖D k ω‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal (c * δ k ^ ((3 : ℝ) / 2)) :=
    stepMoment h (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
      (fun y => (hjet 3 (Or.inr rfl) _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y y).2.1)
      (h.measurable_flowEuler_steps (b := b) hτ x k hk.le)
  have hpt (ω : Ω) : ENNReal.ofReal (∑ k ∈ range N, frobNorm (flowStepJac V b τ x k ω) ^ 3) ≤
      ∑ k ∈ range N, ENNReal.ofReal K * ‖D k ω‖ₑ ^ 3 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => pow_nonneg (frobNorm_nonneg _) 3]
    refine Finset.sum_le_sum fun k hk' => ?_
    have hk : k < N := Finset.mem_range.1 hk'
    have h1 : frobNorm (flowStepJac V b τ x k ω) ≤ |B0| * d * ‖D k ω‖ :=
      frobNorm_flowStepJac_le (hb _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2) x ω
    calc ENNReal.ofReal (frobNorm (flowStepJac V b τ x k ω) ^ 3)
        ≤ ENNReal.ofReal (K * ‖D k ω‖ ^ 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (|B0| * d * ‖D k ω‖) ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) h1 3
            _ = _ := by rw [mul_pow]
      _ = _ := by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ∫⁻ ω, ENNReal.ofReal (∑ k ∈ range N, frobNorm (flowStepJac V b τ x k ω) ^ 3) ∂P
      ≤ ∫⁻ ω, ∑ k ∈ range N, ENNReal.ofReal K * ‖D k ω‖ₑ ^ 3 ∂P := lintegral_mono hpt
    _ = ∑ k ∈ range N, ENNReal.ofReal K * ∫⁻ ω, ‖D k ω‖ₑ ^ 3 ∂P := by
        rw [lintegral_finsetSum _ fun k hk => ((hD k (Finset.mem_range.1 hk)).1.enorm.pow_const 3).const_mul _]
        refine Finset.sum_congr rfl fun k hk => ?_
        exact lintegral_const_mul _ ((hD k (Finset.mem_range.1 hk)).1.enorm.pow_const 3)
    _ ≤ ∑ k ∈ range N, ENNReal.ofReal K * ENNReal.ofReal (c * δ k ^ ((3 : ℝ) / 2)) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_right (hD k (Finset.mem_range.1 hk)).2 _
    _ = _ := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ENNReal.ofReal_mul hK]
        congr 1
        ring

/-- The steps of the Euler Jacobian are traceless when the increments have traceless Jacobians. -/
theorem IsFlowDriver.ae_trace_flowStepJac [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (hT1 : ∀ u u' y, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ᵐ ω ∂P,
      trace (jacobian (fun z => ((V u' ω z - V u ω z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) y) = 0)
    (b : ℝ≥0 → ℝ≥0 → ℝ) {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k < N) : ∀ᵐ ω ∂P, trace (flowStepJac V b τ x k ω) = 0 := by
  obtain ⟨hu, huu', hu'⟩ := hτ k hk
  have hf := stepField h hu huu' hu'
  have hc (ω : Ω) : Continuous (fun y => fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y) :=
    (h.contDiff_increment _ _ ω).continuous_fderiv (by norm_num)
  have hX := h.measurable_flowEuler_steps (b := b) hτ x k hk.le
  have hDm := (stepMoment h hu huu' hu' (m := 0) (c := 1) (fun y => by simp) hX).1
  let T (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    ENNReal.ofReal |trace (clmMatrix g)|
  have hT : Continuous T := by
    unfold T
    exact ENNReal.continuous_ofReal.comp
      (continuous_abs.comp ((continuous_id.matrix_trace).comp continuous_clmMatrix))
  have key := lintegral_mul_comp_randomPoint (P := P) (h𝒢 := h.le (τ k)) hc hf.1 hf.2 hX
    (H := fun _ => 1) measurable_const (h := fun _ g => T g) (hT.comp continuous_snd)
  have hin (y : EuclideanSpace ℝ (Fin d)) : ∫⁻ ω', T (fderiv ℝ (fun z => V (τ (k + 1)) ω' z -
      V (τ k) ω' z) y) ∂P = 0 := by
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [hT1 _ _ y hu huu' hu'] with ω hω
      simp only [T, ← jacobian_eq_clmMatrix, hω, abs_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    · exact (hT.measurable.comp (hf.1 y |>.mono le_rfl le_rfl)).aemeasurable
  simp only [one_mul, hin, lintegral_zero] at key
  rw [lintegral_eq_zero_iff (f := fun ω => T (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
    (flowEuler V b ((List.range (k + 1)).map τ) ω x))) (hT.measurable.comp hDm)] at key
  filter_upwards [key] with ω hω
  have h0 : trace (clmMatrix (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
      (flowEuler V b ((List.range (k + 1)).map τ) ω x))) = 0 := by
    simpa [T] using hω
  simp only [flowStepJac, jacobian_eq_clmMatrix, trace_smul, h0, smul_zero]

private theorem flowStepQuad_eq {b : ℝ≥0 → ℝ≥0 → ℝ} {τ : ℕ → ℝ≥0} (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : flowStepQuad V b τ x k ω = trace ((b (τ k) (τ (k + 1)) • clmMatrix
      (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x))) * (b (τ k) (τ (k + 1)) • clmMatrix
      (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x)))) := by
  simp only [flowStepQuad, flowStepJac, jacobian_eq_clmMatrix]

private theorem continuous_flowStepQuad_test (b : ℝ) : Continuous fun g : EuclideanSpace ℝ (Fin d)
    →L[ℝ] EuclideanSpace ℝ (Fin d) => trace ((b • clmMatrix g) * (b • clmMatrix g)) :=
  continuous_id.matrix_trace.comp ((continuous_clmMatrix.const_smul b).mul
    (continuous_clmMatrix.const_smul b))

/-- One step of the quadratic variation: second moment. -/
private theorem flowStepQuad_sq [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {b : ℝ≥0 → ℝ≥0 → ℝ} {B0 c : ℝ} (hc : 0 ≤ c)
    (hjet : ∀ u u' y, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ 2))
    (hb : ∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B0) {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k < N) :
    Measurable (flowStepQuad V b τ x k) ∧ Integrable (fun ω => flowStepQuad V b τ x k ω ^ 2) P ∧
      ∫ ω, flowStepQuad V b τ x k ω ^ 2 ∂P ≤
        (|B0| * d) ^ 4 * c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2 := by
  obtain ⟨hu, huu', hu'⟩ := hτ k hk
  have hD := stepMoment h hu huu' hu' (m := 4) (c := c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2)
    (fun y => hjet _ _ y hu huu' hu') (h.measurable_flowEuler_steps (b := b) hτ x k hk.le)
  have hm : Measurable (flowStepQuad V b τ x k) := by
    rw [funext (flowStepQuad_eq x k)]
    exact (continuous_flowStepQuad_test _).measurable.comp hD.1
  have hK : 0 ≤ (|B0| * d) ^ 4 := by positivity
  have hle := integrable_integral_le_of_lintegral_le (P := P) (hm.pow_const 2) (fun ω => sq_nonneg _)
    (a := (|B0| * d) ^ 4 * c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2) (by positivity) ?_
  · exact ⟨hm, hle.1, hle.2⟩
  calc ∫⁻ ω, ENNReal.ofReal (flowStepQuad V b τ x k ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((|B0| * d) ^ 4) * ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) (flowEuler V b ((List.range (k + 1)).map τ) ω x)‖ₑ ^ 4 ∂P := by
        refine lintegral_mono fun ω => ?_
        have h1 := frobNorm_flowStepJac_le (V := V) (hb _ _ hu huu' hu') x ω
        have h2 : |flowStepQuad V b τ x k ω| ≤ frobNorm (flowStepJac V b τ x k ω) ^ 2 :=
          abs_trace_mul_self_le _
        calc ENNReal.ofReal (flowStepQuad V b τ x k ω ^ 2)
            ≤ ENNReal.ofReal ((|B0| * d) ^ 4 * ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z -
                V (τ k) ω z) (flowEuler V b ((List.range (k + 1)).map τ) ω x)‖ ^ 4) := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc flowStepQuad V b τ x k ω ^ 2 = |flowStepQuad V b τ x k ω| ^ 2 := (sq_abs _).symm
                _ ≤ (frobNorm (flowStepJac V b τ x k ω) ^ 2) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) h2 2
                _ ≤ ((|B0| * d * ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
                      (flowEuler V b ((List.range (k + 1)).map τ) ω x)‖) ^ 2) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (frobNorm_nonneg _) h1 2) 2
                _ = _ := by ring
          _ = _ := by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal ((|B0| * d) ^ 4) * ∫⁻ ω, ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) (flowEuler V b ((List.range (k + 1)).map τ) ω x)‖ₑ ^ 4 ∂P :=
        lintegral_const_mul _ (hD.1.enorm.pow_const 4)
    _ ≤ ENNReal.ofReal ((|B0| * d) ^ 4) * ENNReal.ofReal (c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2) :=
        mul_le_mul_right hD.2 _
    _ = _ := by rw [← ENNReal.ofReal_mul hK]; congr 1; ring

/-- The quadratic variation increment is adapted to the end of its step. -/
private theorem measurable_flowStepQuad (h : IsFlowDriver P 𝓕 s₀ Λ V) {b : ℝ≥0 → ℝ≥0 → ℝ} {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < N) :
    Measurable[𝓕 (τ (k + 1))] (flowStepQuad V b τ x k) := by
  rw [funext (flowStepQuad_eq x k)]
  exact (continuous_flowStepQuad_test _).measurable.comp (measurable_stepD h hτ x hk)

/-- The quadratic variation increment is orthogonal to the past. -/
private theorem integral_mul_flowStepQuad [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (hT2 : ∀ u u' y, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∫ ω, trace (jacobian (fun z => ((V u' ω z - V u ω z : EuclideanSpace ℝ (Fin d)) :
        Fin d → ℝ)) y * jacobian (fun z => ((V u' ω z - V u ω z : EuclideanSpace ℝ (Fin d)) :
        Fin d → ℝ)) y) ∂P = 0)
    (b : ℝ≥0 → ℝ≥0 → ℝ) {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k < N) {H : Ω → ℝ} (hH : Measurable[𝓕 (τ k)] H)
    (hint : Integrable (fun ω => H ω * flowStepQuad V b τ x k ω) P) :
    ∫ ω, H ω * flowStepQuad V b τ x k ω ∂P = 0 := by
  obtain ⟨hu, huu', hu'⟩ := hτ k hk
  have hf := stepField h hu huu' hu'
  have hc (ω : Ω) : Continuous (fun y => fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y) :=
    (h.contDiff_increment _ _ ω).continuous_fderiv (by norm_num)
  have hX := h.measurable_flowEuler_steps (b := b) hτ x k hk.le
  have key := integral_mul_comp_randomPoint (P := P) (h𝒢 := h.le (τ k)) hc hf.1 hf.2 hX hH
    (h := fun _ g => trace ((b (τ k) (τ (k + 1)) • clmMatrix g) *
      (b (τ k) (τ (k + 1)) • clmMatrix g)))
    ((continuous_flowStepQuad_test _).comp continuous_snd)
    (by simpa only [flowStepQuad_eq] using hint)
  simp only [← flowStepQuad_eq] at key
  rw [key]
  have hin (y : EuclideanSpace ℝ (Fin d)) : ∫ ω', trace ((b (τ k) (τ (k + 1)) • clmMatrix
      (fderiv ℝ (fun z => V (τ (k + 1)) ω' z - V (τ k) ω' z) y)) * (b (τ k) (τ (k + 1)) •
      clmMatrix (fderiv ℝ (fun z => V (τ (k + 1)) ω' z - V (τ k) ω' z) y))) ∂P = 0 := by
    simp only [smul_mul_smul_comm, trace_smul, smul_eq_mul, ← jacobian_eq_clmMatrix]
    rw [integral_const_mul, hT2 _ _ y hu huu' hu', mul_zero]
  simp only [hin, mul_zero, integral_zero]

/-- The quadratic variation of the Euler Jacobian steps has second moment `O(∑ δ_k²)`. -/
theorem IsFlowDriver.exists_lintegral_quadratic_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (hT2 : ∀ u u' y, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∫ ω, trace (jacobian (fun z => ((V u' ω z - V u ω z : EuclideanSpace ℝ (Fin d)) :
        Fin d → ℝ)) y * jacobian (fun z => ((V u' ω z - V u ω z : EuclideanSpace ℝ (Fin d)) :
        Fin d → ℝ)) y) ∂P = 0) (B0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B0) →
      ∀ (N : ℕ) (τ : ℕ → ℝ≥0), (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ range N, flowStepQuad V b τ x k ω) ^ 2) ∂P ≤
        ENNReal.ofReal (C * ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2) := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le 4
  refine ⟨(|B0| * d) ^ 4 * c, by positivity, fun b hb N τ hτ x => ?_⟩
  have hj4 : ∀ u u' y, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ 2) := fun u u' y hu huu' hu' => by
    have := (hjet 4 (Or.inr rfl) u u' hu huu' hu' y y).2.1
    rwa [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  have hq (k : ℕ) (hk : k < N) := flowStepQuad_sq h hc hj4 hb hτ x hk
  have claim : ∀ n ≤ N, Integrable (fun ω => (∑ k ∈ range n, flowStepQuad V b τ x k ω) ^ 2) P ∧
      ∫ ω, (∑ k ∈ range n, flowStepQuad V b τ x k ω) ^ 2 ∂P ≤
        (|B0| * d) ^ 4 * c * ∑ k ∈ range n, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hnN : n < N := hn
      obtain ⟨hI, hJ⟩ := ih hnN.le
      have hSm : Measurable (fun ω => ∑ k ∈ range n, flowStepQuad V b τ x k ω) :=
        Finset.measurable_sum _ fun k hk => (hq k (lt_of_lt_of_le (mem_range.1 hk) hnN.le)).1
      have hS2 : MemLp (fun ω => ∑ k ∈ range n, flowStepQuad V b τ x k ω) 2 P :=
        (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).2 hI
      have hξ2 : MemLp (flowStepQuad V b τ x n) 2 P :=
        (memLp_two_iff_integrable_sq (hq n hnN).1.aestronglyMeasurable).2 (hq n hnN).2.1
      have hH : Measurable[𝓕 (τ n)] (fun ω => ∑ k ∈ range n, flowStepQuad V b τ x k ω) := by
        refine Finset.measurable_sum _ fun k hk => ?_
        have hkn : k + 1 ≤ n := mem_range.1 hk
        have hle : 𝓕 (τ (k + 1)) ≤ 𝓕 (τ n) := by
          rw [← h𝒢 (k + 1) (by omega), ← h𝒢 n hnN]
          exact 𝒢.mono hkn
        exact (measurable_flowStepQuad h hτ x (by omega)).mono hle le_rfl
      have horth := integral_mul_flowStepQuad h hT2 b hτ x hnN hH (hS2.integrable_mul hξ2)
      have hsq : (fun ω => (∑ k ∈ range (n + 1), flowStepQuad V b τ x k ω) ^ 2) = fun ω =>
          (∑ k ∈ range n, flowStepQuad V b τ x k ω) ^ 2 + 2 * ((∑ k ∈ range n,
            flowStepQuad V b τ x k ω) * flowStepQuad V b τ x n ω) + flowStepQuad V b τ x n ω ^ 2 :=
        funext fun ω => by rw [sum_range_succ]; ring
      have hc2 : Integrable (fun ω => (∑ k ∈ range n, flowStepQuad V b τ x k ω) *
          flowStepQuad V b τ x n ω) P := hS2.integrable_mul hξ2
      have i12 : Integrable (fun ω => (∑ k ∈ range n, flowStepQuad V b τ x k ω) ^ 2 + 2 *
          ((∑ k ∈ range n, flowStepQuad V b τ x k ω) * flowStepQuad V b τ x n ω)) P :=
        hI.add (hc2.const_mul 2)
      rw [hsq]
      refine ⟨i12.add (hq n hnN).2.1, ?_⟩
      rw [integral_add i12 (hq n hnN).2.1, integral_add hI (hc2.const_mul 2),
        integral_const_mul, horth, sum_range_succ, mul_add]
      have := (hq n hnN).2.2
      linarith
  have hfin := claim N le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hfin.1 (.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfin.2

/-- The cubic variation of the Euler Jacobian steps is measurable. -/
theorem IsFlowDriver.measurable_cubic (h : IsFlowDriver P 𝓕 s₀ Λ V) (b : ℝ≥0 → ℝ≥0 → ℝ) {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => ∑ k ∈ range N, frobNorm (flowStepJac V b τ x k ω) ^ 3 := by
  refine Finset.measurable_sum _ fun k hk => ?_
  have hm := (measurable_stepD h (b := b) hτ x (Finset.mem_range.1 hk)).mono (h.le _) le_rfl
  have e : (fun ω => frobNorm (flowStepJac V b τ x k ω) ^ 3) = (fun A : Matrix (Fin d) (Fin d) ℝ =>
      frobNorm A ^ (3 : ℝ)) ∘ (fun ω => b (τ k) (τ (k + 1)) • clmMatrix
      (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x))) := by
    funext ω
    simp only [Function.comp_apply, flowStepJac, jacobian_eq_clmMatrix, Real.rpow_ofNat]
  rw [e]
  exact (continuous_frobNorm_rpow (by norm_num)).measurable.comp
    (((continuous_clmMatrix (d := d)).measurable.comp hm).const_smul (b (τ k) (τ (k + 1))))

/-- The quadratic variation of the Euler Jacobian steps is measurable. -/
theorem IsFlowDriver.measurable_quadratic (h : IsFlowDriver P 𝓕 s₀ Λ V) (b : ℝ≥0 → ℝ≥0 → ℝ)
    {N : ℕ} {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => ∑ k ∈ range N, flowStepQuad V b τ x k ω :=
  Finset.measurable_sum _ fun _ hk =>
    (measurable_flowStepQuad h hτ x (Finset.mem_range.1 hk)).mono (h.le _) le_rfl

end MatrixChaos
