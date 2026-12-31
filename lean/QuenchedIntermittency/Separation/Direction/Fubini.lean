module

public import Mathlib.MeasureTheory.Integral.Prod
import AnomalousScaling.Fresh.Cov.CubeMoments
import QuenchedIntermittency.Separation.Direction.Moments

/-! # Exchanging a spatial pairing with an expectation (`08-separation.tex:46-50`)

If `F x ω` is jointly measurable with uniformly bounded second moments in `ω` and `Z ∈ L²(P)`, then
for `v ∈ L¹(ν)` on a finite measure space,
`E[(∫ v F) Z] = ∫ v E[F Z]`; and the same for a finite sum `∑_k v_k F_k`. -/

public section

open MeasureTheory

namespace QuenchedIntermittency.Separation

/-- Fubini for a spatial pairing against an `L²` random variable. -/
theorem qidir_fubini {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure X}
    {P : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure P] {F : X → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hb : ∀ᵐ x ∂ν, MemLp (F x) 2 P ∧ (∫ ω, F x ω ^ 2 ∂P) ≤ B) {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ : MemLp Z 2 P) (hZB : (∫ ω, Z ω ^ 2 ∂P) ≤ B) {v : X → ℝ} (hvm : Measurable v)
    (hv : Integrable v ν) :
    Integrable (fun p : X × Ω ↦ v p.1 * F p.1 p.2 * Z p.2) (ν.prod P) ∧
    ∫ ω, (∫ x, v x * F x ω ∂ν) * Z ω ∂P = ∫ x, v x * ∫ ω, F x ω * Z ω ∂P ∂ν := by
  have hm : Measurable (fun p : X × Ω ↦ v p.1 * F p.1 p.2 * Z p.2) :=
    ((hvm.comp measurable_fst).mul hF).mul (hZm.comp measurable_snd)
  have hint : Integrable (fun p : X × Ω ↦ v p.1 * F p.1 p.2 * Z p.2) (ν.prod P) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨hb.mono fun x hx ↦ ?_, ?_⟩
    · have := (hx.1.integrable_mul hZ).const_mul (v x)
      refine this.congr (.of_forall fun y ↦ ?_)
      simp only [Pi.mul_apply, mul_assoc]
    · refine (hv.norm.mul_const B).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (hb.mono fun x hx ↦ ?_)
      have h1 : ∫ ω, ‖v x * F x ω * Z ω‖ ∂P = ‖v x‖ * ∫ ω, ‖F x ω * Z ω‖ ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [norm_mul, mul_assoc]
      have h2 := AnomalousScaling.Fresh.abs_integral_mul_le_of_sq_le hx.1 hZ hx.2 hZB
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h1]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  refine ⟨hint, ?_⟩
  have hsw := integral_integral_swap (f := fun x ω ↦ v x * F x ω * Z ω) (μ := ν) (ν := P)
    (by simpa only [Function.uncurry_def] using hint)
  calc ∫ ω, (∫ x, v x * F x ω ∂ν) * Z ω ∂P
      = ∫ ω, ∫ x, v x * F x ω * Z ω ∂ν ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        exact (integral_mul_const (Z ω) _).symm
    _ = ∫ x, ∫ ω, v x * F x ω * Z ω ∂P ∂ν := hsw.symm
    _ = ∫ x, v x * ∫ ω, F x ω * Z ω ∂P ∂ν := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [mul_assoc, integral_const_mul]

/-- The finite-sum form of `qidir_fubini`. -/
theorem qidir_fubini_sum {X Ω ι : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure X}
    {P : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure P] (s : Finset ι)
    {F : ι → X → Ω → ℝ} (hF : ∀ k, Measurable (Function.uncurry (F k))) {B : ℝ}
    (hb : ∀ k, ∀ᵐ x ∂ν, MemLp (F k x) 2 P ∧ (∫ ω, F k x ω ^ 2 ∂P) ≤ B) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ : MemLp Z 2 P) (hZB : (∫ ω, Z ω ^ 2 ∂P) ≤ B) {v : ι → X → ℝ}
    (hvm : ∀ k, Measurable (v k)) (hv : ∀ k, Integrable (v k) ν)
    (hFint : ∀ k ω, Integrable (fun x ↦ v k x * F k x ω) ν) :
    ∫ ω, (∫ x, ∑ k ∈ s, v k x * F k x ω ∂ν) * Z ω ∂P =
      ∫ x, ∑ k ∈ s, v k x * ∫ ω, F k x ω * Z ω ∂P ∂ν := by
  have h := fun k ↦ qidir_fubini (hF k) (hb k) hZm hZ hZB (hvm k) (hv k)
  have e1 : ∀ ω, (∫ x, ∑ k ∈ s, v k x * F k x ω ∂ν) * Z ω =
      ∑ k ∈ s, (∫ x, v k x * F k x ω ∂ν) * Z ω := fun ω ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hFint k ω, Finset.sum_mul]
  have e2 : ∀ k, Integrable (fun ω ↦ (∫ x, v k x * F k x ω ∂ν) * Z ω) P := fun k ↦ by
    have := (h k).1.integral_prod_right
    refine this.congr (.of_forall fun ω ↦ ?_)
    exact integral_mul_const (Z ω) _
  simp_rw [e1]
  rw [integral_finsetSum _ fun k _ ↦ e2 k]
  simp_rw [fun k ↦ (h k).2]
  rw [integral_finsetSum]
  intro k _
  exact (h k).1.integral_prod_left.congr (.of_forall fun x ↦ by
    simp only [mul_assoc, integral_const_mul])

end QuenchedIntermittency.Separation
