module

public import MatrixChaos.Separable.Mart.Moments
public import MatrixChaos.Common.RandDist.Bessel
import MatrixChaos.Common.Sobolev.Bessel.Parseval
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Local integrability and the Fubini hypotheses of the Bessel estimate. -/

public section

open MeasureTheory Matrix Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem sepDist_integrable_weighted {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SFinite μ] {a b : Ω × S → ℝ} (ha : Measurable a) (hb : Measurable b)
    {w : S → ℝ} (hw : Measurable w) (hwi : Integrable w μ)
    (hLa : ∀ z, MemLp (fun ω => a (ω, z)) 2 P)
    (hLb : ∀ z, MemLp (fun ω => b (ω, z)) 2 P)
    {C D : ℝ} (hC : ∀ z, (∫ ω, a (ω, z) ^ 2 ∂P) ≤ C)
    (hD : ∀ z, (∫ ω, b (ω, z) ^ 2 ∂P) ≤ D) :
    Integrable (fun q => w q.2 * (a q * b q)) (P.prod μ) := by
  let F (q : Ω × S) := w q.2 * (a q * b q)
  have hm : Measurable F := (hw.comp measurable_snd).mul (ha.mul hb)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨.of_forall fun z =>
    ((hLa z).integrable_mul (hLb z)).const_mul (w z), ?_⟩
  refine (hwi.norm.mul_const ((C + D) / 2)).mono'
    hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [F, norm_mul (w z), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ha' := (hLa z).integrable_sq
  have hb' := (hLb z).integrable_sq
  refine (integral_mono ((hLa z).integrable_mul (hLb z)).norm
    ((ha'.add hb').div_const 2) (fun ω => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs, abs_mul, Pi.add_apply, Pi.mul_apply] using
      (show |a (ω, z)| * |b (ω, z)| ≤ (a (ω, z) ^ 2 + b (ω, z) ^ 2) / 2 by
        nlinarith only [sq_abs (a (ω, z)), sq_abs (b (ω, z)),
          sq_nonneg (|a (ω, z)| - |b (ω, z)|)])
  · simp only [Pi.add_apply, integral_div, integral_add ha' hb']
    linarith only [hC z, hD z]

/-- Every fixed time slice is locally in L¹ and L² almost surely. -/
theorem sepDist_localLp (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => χ x * E' t ω x i j) ∧
      MemLp (fun x => χ x * E' t ω x i j) 2 := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  let a (q : Ω × Space d) := E' t q.1 q.2 i j
  have ha : Measurable a := ((hE'.1 t).eval (a := i)).eval
  have hL := fun x => sepMart_memLp_entry hE' t x i j
  have hC := fun x => sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE' t x i j
  have hχ : Integrable (χ : Space d → ℝ) :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hχ₂ : Integrable (fun x : Space d => χ x ^ 2) := by
    simpa only [pow_two, Pi.mul_def] using ((χ.continuous.mul χ.continuous).integrable_of_hasCompactSupport
      (μ := volume) (χ.hasCompactSupport.mul_right (f' := ⇑χ)))
  have h₁ := sepDist_integrable_weighted ha (measurable_const (a := (1 : ℝ)))
    χ.continuous.measurable hχ hL (fun _ => memLp_const _) hC (D := 1) (fun _ => by simp)
  have h₂ := sepDist_integrable_weighted ha ha (χ.continuous.measurable.pow_const 2) hχ₂ hL hL hC hC
  filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae] with ω h₁ω h₂ω
  refine ⟨by simpa only [mul_one, a] using h₁ω, (memLp_two_iff_integrable_sq ?_).2 ?_⟩
  · exact (χ.continuous.measurable.mul (ha.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · simpa only [mul_pow, pow_two, a, mul_mul_mul_comm] using h₂ω

/-- The weighted two-point increment is jointly integrable for finite times. -/
theorem sepDist_integrable_bessel_increment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') (r t : ℝ≥0) (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) {s : ℝ} (hs : 0 < s) :
    Integrable (fun q : Ω × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (χ q.2.1 * χ q.2.2 * besselKernel d s (q.2.1 - q.2.2)) *
        frob (E' t q.1 q.2.1 - E' r q.1 q.2.1) (E' t q.1 q.2.2 - E' r q.1 q.2.2))
      (P.prod volume) := by
  let w (p : Space d × Space d) := χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2)
  have hm : Measurable w :=
    ((χ.continuous.measurable.comp measurable_fst).mul
      (χ.continuous.measurable.comp measurable_snd)).mul
      ((measurable_besselKernel s).comp (measurable_fst.sub measurable_snd))
  have hχ₂ : MemLp (χ : Space d → ℝ) 2 :=
    (memLp_two_iff_integrable_sq χ.continuous.aestronglyMeasurable).2
      (by simpa only [pow_two, Pi.mul_def] using ((χ.continuous.mul χ.continuous).integrable_of_hasCompactSupport
        (μ := volume) (χ.hasCompactSupport.mul_right (f' := ⇑χ))))
  have hw : Integrable w := by
    simpa only [w, mul_comm (χ _ * χ _)] using integrable_besselKernel_sub_mul hs hχ₂ hχ₂
  let C (u : ℝ≥0) := (d : ℝ) * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * u)
  have hL (x : Space d) (i j : Fin d) : MemLp (fun ω => E' t ω x i j - E' r ω x i j) 2 P :=
    (sepMart_memLp_entry hE' t x i j).sub (sepMart_memLp_entry hE' r x i j)
  have hC (x : Space d) (i j : Fin d) :
      (∫ ω, (E' t ω x i j - E' r ω x i j) ^ 2 ∂P) ≤ 2 * (C t + C r) := by
    have ht := (sepMart_memLp_entry hE' t x i j).integrable_sq
    have hr := (sepMart_memLp_entry hE' r x i j).integrable_sq
    refine (integral_mono (hL x i j).integrable_sq ((ht.add hr).const_mul 2)
      (fun ω => ?_)).trans ?_
    · simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (E' t ω x i j + E' r ω x i j)]
    · simp only [Pi.add_apply, integral_const_mul, integral_add ht hr]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE' t x i j)
          (sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE' r x i j)) (by norm_num)
  simp_rw [frob_eq_sum_entries, Matrix.sub_apply, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hM : Measurable (fun q : Ω × Space d => E' t q.1 q.2 i j - E' r q.1 q.2 i j) :=
    (((hE'.1 t).eval (a := i)).eval).sub (((hE'.1 r).eval (a := i)).eval)
  exact sepDist_integrable_weighted
    (hM.comp (measurable_fst.prodMk measurable_snd.fst))
    (hM.comp (measurable_fst.prodMk measurable_snd.snd)) hm hw
    (fun p => hL p.1 i j) (fun p => hL p.2 i j) (fun p => hC p.1 i j) (fun p => hC p.2 i j)

end MatrixChaos.Separable
