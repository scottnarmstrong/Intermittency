module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Positive definiteness of the covariance of a measurable `L²` field (easy direction of Bochner)
-/

public section

open MeasureTheory

namespace IntermittentField

variable {d : ℕ}

/-- If `X` is a jointly measurable `L²` field with covariance `κ(z - w)`, then `κ` is positive
definite against every test function `α` bounded by an integrable `φ`. -/
theorem sospec_posdef_aux {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {X : (Fin d → ℝ) → Ω → ℝ} {κ : (Fin d → ℝ) → ℝ}
    (hX : Measurable (Function.uncurry X)) (hL2 : ∀ z, MemLp (X z) 2 ν)
    (hcov : ∀ z w, ∫ ω, X z ω * X w ω ∂ν = κ (z - w))
    {φ α : (Fin d → ℝ) → ℝ} (hφ : Integrable φ) (hα : Measurable α) (hαφ : ∀ z, |α z| ≤ φ z) :
    0 ≤ ∫ x : (Fin d → ℝ) × (Fin d → ℝ), α x.1 * α x.2 * κ (x.1 - x.2)
      ∂(volume.prod volume) := by
  let F : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ := fun y ↦
    α y.1.1 * α y.1.2 * (X y.1.1 y.2 * X y.1.2 y.2)
  have hFm : Measurable F := by
    have h1 : Measurable fun y : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω ↦ X y.1.1 y.2 :=
      hX.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)
    have h2 : Measurable fun y : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω ↦ X y.1.2 y.2 :=
      hX.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
    exact ((hα.comp (measurable_fst.comp measurable_fst)).mul
      (hα.comp (measurable_snd.comp measurable_fst))).mul (h1.mul h2)
  have hXX : ∀ z w, Integrable (fun ω ↦ X z ω * X w ω) ν :=
    fun z w ↦ (hL2 z).integrable_mul (hL2 w)
  have hbd : ∀ z w, ∫ ω, ‖X z ω * X w ω‖ ∂ν ≤ κ 0 := by
    intro z w
    have hz := hcov z z
    have hw := hcov w w
    simp only [sub_self] at hz hw
    calc ∫ ω, ‖X z ω * X w ω‖ ∂ν ≤ ∫ ω, (X z ω * X z ω + X w ω * X w ω) / 2 ∂ν :=
          integral_mono (hXX z w).norm (((hXX z z).add (hXX w w)).div_const 2) fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            nlinarith [sq_nonneg (|X z ω| - |X w ω|), abs_mul_abs_self (X z ω),
              abs_mul_abs_self (X w ω)]
      _ = κ 0 := by
        rw [integral_div, integral_add (hXX z z) (hXX w w), hz, hw]; ring
  have hFi : Integrable F ((volume.prod volume).prod ν) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · exact ((hXX x.1 x.2).const_mul (α x.1 * α x.2))
    · refine Integrable.mono' ((hφ.mul_prod hφ).mul_const (κ 0))
        (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hn : ∀ ω, ‖F (x, ω)‖ = |α x.1| * |α x.2| * ‖X x.1 ω * X x.2 ω‖ := by
        intro ω; simp only [F, norm_mul, Real.norm_eq_abs]
      simp only [hn]
      rw [integral_const_mul]
      have h1 := hαφ x.1
      have h2 := hαφ x.2
      have h1' : 0 ≤ φ x.1 := (abs_nonneg _).trans h1
      have h2' : 0 ≤ φ x.2 := (abs_nonneg _).trans h2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) h1') (hbd _ _)
        (integral_nonneg fun _ ↦ norm_nonneg _) (mul_nonneg h1' h2')
  have e1 := integral_prod F hFi
  have e2 := integral_prod_symm F hFi
  have hin : ∀ x : (Fin d → ℝ) × (Fin d → ℝ), ∫ ω, F (x, ω) ∂ν = α x.1 * α x.2 * κ (x.1 - x.2) := by
    intro x
    simp only [F]
    rw [integral_const_mul, hcov]
  have hout : ∀ ω, ∫ x, F (x, ω) ∂(volume.prod volume) =
      (∫ z, α z * X z ω) * (∫ z, α z * X z ω) := by
    intro ω
    rw [← integral_prod_mul (μ := (volume : Measure (Fin d → ℝ))) (ν := volume)
      (fun z ↦ α z * X z ω) (fun z ↦ α z * X z ω)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [F]; ring
  simp only [hin] at e1
  simp only [hout] at e2
  rw [← e1, e2]
  exact integral_nonneg fun ω ↦ mul_self_nonneg _


/-- The Gaussian `e^{-t|z|²}` is integrable on `ℝ^d`. -/
theorem sospec_integrable_gauss {t : ℝ} (ht : 0 < t) :
    Integrable fun z : Fin d → ℝ ↦ Real.exp (-t * (z ⬝ᵥ z)) := by
  have h := Integrable.fintype_prod (ι := Fin d) (μ := fun _ ↦ (volume : Measure ℝ))
    (f := fun _ x ↦ Real.exp (-t * x ^ 2)) fun _ ↦ integrable_exp_neg_mul_sq ht
  convert h using 2 with z
  simp only [dotProduct, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

/-- The Gaussian weight `e^{-t|z|²}`. -/
private noncomputable def gaussW (t : ℝ) (z : Fin d → ℝ) : ℝ := Real.exp (-t * (z ⬝ᵥ z))

private theorem gaussW_pos (t : ℝ) (z : Fin d → ℝ) : 0 < gaussW t z := Real.exp_pos _

private theorem gaussW_pair (t : ℝ) (u w : Fin d → ℝ) :
    gaussW t (u + w) * gaussW t w =
      Real.exp (-(t / 2) * (u ⬝ᵥ u)) * gaussW (2 * t) (w + (1 / 2 : ℝ) • u) := by
  simp only [gaussW, ← Real.exp_add]
  congr 1
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm w u]
  ring

private theorem integrable_gaussW {t : ℝ} (ht : 0 < t) : Integrable (gaussW (d := d) t) :=
  sospec_integrable_gauss ht

private theorem gaussW_shear {t : ℝ} (ht : 0 < t) {G : (Fin d → ℝ) → ℝ} (hG : Continuous G)
    {B : ℝ} (hB : ∀ u, |G u| ≤ B) :
    ∫ x : (Fin d → ℝ) × (Fin d → ℝ), gaussW t x.1 * gaussW t x.2 * G (x.1 - x.2)
        ∂(volume.prod volume) =
      (∫ w : Fin d → ℝ, gaussW (2 * t) w) * ∫ u : Fin d → ℝ, G u * Real.exp (-(t / 2) * (u ⬝ᵥ u)) := by
  let T : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun x ↦ (x.1 - x.2, x.2)
  have hT : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  have hTe : MeasurableEmbedding T := by
    refine (MeasurableEquiv.mk ⟨T, fun y ↦ (y.1 + y.2, y.2), ?_, ?_⟩ hT.measurable
      (measurable_fst.add measurable_snd |>.prodMk measurable_snd)).measurableEmbedding
    · intro x; simp [T]
    · intro y; simp [T]
  have hφc : Continuous (gaussW (d := d) t) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.dotProduct continuous_id))
  let g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun y ↦ G y.1 * (gaussW t (y.1 + y.2) * gaussW t y.2)
  have hgT : ∀ x, g (T x) = gaussW t x.1 * gaussW t x.2 * G (x.1 - x.2) := by
    intro x; simp only [g, T]; rw [sub_add_cancel]; ring
  have hfi : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      gaussW t x.1 * gaussW t x.2 * G (x.1 - x.2)) (volume.prod volume) := by
    refine Integrable.mono' (((integrable_gaussW ht).mul_prod (integrable_gaussW ht)).mul_const B)
      ((((hφc.comp continuous_fst).mul (hφc.comp continuous_snd)).mul
        (hG.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussW_pos _ _), abs_of_pos (gaussW_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hB _) (mul_pos (gaussW_pos _ _) (gaussW_pos _ _)).le
  have hgi : Integrable g (volume.prod volume) := by
    rw [← hT.integrable_comp_emb hTe]
    simpa only [Function.comp_def, hgT] using hfi
  calc ∫ x : (Fin d → ℝ) × (Fin d → ℝ), gaussW t x.1 * gaussW t x.2 * G (x.1 - x.2)
        ∂(volume.prod volume)
      = ∫ x, g (T x) ∂(volume.prod volume) := by simp only [hgT]
    _ = ∫ y, g y ∂(volume.prod volume) := hT.integral_comp hTe g
    _ = ∫ u, ∫ w, g (u, w) := integral_prod g hgi
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [g, gaussW_pair, ← mul_assoc]
      rw [integral_const_mul, integral_add_right_eq_self
        (fun w : Fin d → ℝ ↦ gaussW (2 * t) w) ((1 / 2 : ℝ) • u)]
      ring


/-- The Fourier transform `∫ cos(p·u) κ(u) du` of a continuous compactly supported positive
definite covariance is nonnegative (easy direction of Bochner's theorem). -/
theorem sospec_posdef_fourier {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {X : (Fin d → ℝ) → Ω → ℝ} {κ : (Fin d → ℝ) → ℝ}
    (hX : Measurable (Function.uncurry X)) (hL2 : ∀ z, MemLp (X z) 2 ν)
    (hcov : ∀ z w, ∫ ω, X z ω * X w ω ∂ν = κ (z - w))
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (p : Fin d → ℝ) :
    0 ≤ ∫ u, Real.cos (p ⬝ᵥ u) * κ u := by
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hκc
  have hGc : Continuous fun u : Fin d → ℝ ↦ Real.cos (p ⬝ᵥ u) * κ u :=
    (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)).mul hκ
  have hGB : ∀ u : Fin d → ℝ, |Real.cos (p ⬝ᵥ u) * κ u| ≤ B := fun u ↦ by
    rw [abs_mul]
    calc _ ≤ 1 * |κ u| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ B := by rw [one_mul]; exact (Real.norm_eq_abs _ ▸ hB u)
  have key : ∀ t > 0, 0 ≤ ∫ u, Real.cos (p ⬝ᵥ u) * κ u * Real.exp (-(t / 2) * (u ⬝ᵥ u)) := by
    intro t ht
    have hφc : Continuous (gaussW (d := d) t) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.dotProduct continuous_id))
    have hαφ : ∀ (f : ℝ → ℝ), (∀ x, |f x| ≤ 1) → ∀ z : Fin d → ℝ,
        |gaussW t z * f (p ⬝ᵥ z)| ≤ gaussW t z := fun f hf z ↦ by
      rw [abs_mul, abs_of_pos (gaussW_pos _ _)]
      exact mul_le_of_le_one_right (gaussW_pos _ _).le (hf _)
    have hc := sospec_posdef_aux hX hL2 hcov (integrable_gaussW ht)
      (α := fun z ↦ gaussW t z * Real.cos (p ⬝ᵥ z))
      (hφc.measurable.mul (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)).measurable)
      (hαφ _ Real.abs_cos_le_one)
    have hs := sospec_posdef_aux hX hL2 hcov (integrable_gaussW ht)
      (α := fun z ↦ gaussW t z * Real.sin (p ⬝ᵥ z))
      (hφc.measurable.mul (Real.continuous_sin.comp (continuous_const.dotProduct continuous_id)).measurable)
      (hαφ _ Real.abs_sin_le_one)
    have hint : ∀ α : (Fin d → ℝ) → ℝ, Continuous α → (∀ z, |α z| ≤ gaussW t z) →
        Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ α x.1 * α x.2 * κ (x.1 - x.2))
          (volume.prod volume) := fun α hα hαφ ↦ by
      refine Integrable.mono' (((integrable_gaussW ht).mul_prod (integrable_gaussW ht)).mul_const B)
        ((((hα.comp continuous_fst).mul (hα.comp continuous_snd)).mul
          (hκ.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hαφ _) (hαφ _) (abs_nonneg _) (gaussW_pos _ _).le)
        (Real.norm_eq_abs _ ▸ hB _) (abs_nonneg _) (mul_pos (gaussW_pos _ _) (gaussW_pos _ _)).le
    have hcc : Continuous fun z : Fin d → ℝ ↦ gaussW t z * Real.cos (p ⬝ᵥ z) :=
      hφc.mul (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id))
    have hsc : Continuous fun z : Fin d → ℝ ↦ gaussW t z * Real.sin (p ⬝ᵥ z) :=
      hφc.mul (Real.continuous_sin.comp (continuous_const.dotProduct continuous_id))
    have hsum := integral_add (hint _ hcc (hαφ _ Real.abs_cos_le_one))
      (hint _ hsc (hαφ _ Real.abs_sin_le_one))
    have hpt : ∀ x : (Fin d → ℝ) × (Fin d → ℝ),
        (gaussW t x.1 * Real.cos (p ⬝ᵥ x.1)) * (gaussW t x.2 * Real.cos (p ⬝ᵥ x.2)) * κ (x.1 - x.2) +
          (gaussW t x.1 * Real.sin (p ⬝ᵥ x.1)) * (gaussW t x.2 * Real.sin (p ⬝ᵥ x.2)) * κ (x.1 - x.2) =
        gaussW t x.1 * gaussW t x.2 * (Real.cos (p ⬝ᵥ (x.1 - x.2)) * κ (x.1 - x.2)) := by
      intro x
      rw [dotProduct_sub, Real.cos_sub]; ring
    have h0 : 0 ≤ ∫ x : (Fin d → ℝ) × (Fin d → ℝ), gaussW t x.1 * gaussW t x.2 *
        (Real.cos (p ⬝ᵥ (x.1 - x.2)) * κ (x.1 - x.2)) ∂(volume.prod volume) := by
      simp only [← hpt]
      rw [hsum]
      exact add_nonneg hc hs
    rw [gaussW_shear ht hGc hGB] at h0
    have hC : 0 < ∫ w : Fin d → ℝ, gaussW (2 * t) w :=
      (integral_pos_iff_support_of_nonneg (fun z ↦ (gaussW_pos _ z).le)
        (integrable_gaussW (by positivity))).2 (by
          have : Function.support (gaussW (d := d) (2 * t)) = Set.univ :=
            Set.eq_univ_of_forall fun z ↦ (gaussW_pos _ z).ne'
          rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _))
    exact (mul_nonneg_iff_of_pos_left hC).1 h0
  have hGi : Integrable fun u : Fin d → ℝ ↦ Real.cos (p ⬝ᵥ u) * κ u :=
    hGc.integrable_of_hasCompactSupport hκc.mul_left
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ∫ u, Real.cos (p ⬝ᵥ u) * κ u * Real.exp (-(t / 2) * (u ⬝ᵥ u)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u, Real.cos (p ⬝ᵥ u) * κ u)) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun (t : ℝ) (u : Fin d → ℝ) ↦ Real.cos (p ⬝ᵥ u) * κ u * Real.exp (-(t / 2) * (u ⬝ᵥ u)))
      (f := fun u ↦ Real.cos (p ⬝ᵥ u) * κ u) (l := nhdsWithin 0 (Set.Ioi 0))
      (bound := fun u ↦ ‖Real.cos (p ⬝ᵥ u) * κ u‖) ?_ ?_ hGi.norm ?_
    · simpa using this
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact (hGc.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.dotProduct continuous_id)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have ht' : 0 < t := ht
      nlinarith
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hc : Continuous fun t : ℝ ↦
          Real.cos (p ⬝ᵥ u) * κ u * Real.exp (-(t / 2) * (u ⬝ᵥ u)) := by fun_prop
      have := hc.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ key t ht)

end IntermittentField
