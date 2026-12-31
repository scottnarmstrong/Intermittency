module

public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Energy.Sub.DensityBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform L¹ control of the finite-time error made by changing the spatial test. -/

public section

open MeasureTheory Set
open scoped NNReal
namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The expected absolute difference of two tests is controlled by their spatial L¹ distance. -/
theorem integral_abs_energyM_test_sub_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x, |f x| ≤ 1) (hgB : ∀ x, |g x| ≤ 1)
    (hfs : Function.support f ⊆ A) (hgs : Function.support g ⊆ A)
    (t : ℝ≥0) (i j : Fin d) :
    let Z (ω : Ω) := energyM σS2 σΩ2 β E t f ω i j - energyM σS2 σΩ2 β E t g ω i j
    Integrable Z P ∧ (∫ ω, |Z ω| ∂P) ≤ (d : ℝ) * ∫ x, |f x - g x| := by
  intro Z
  let μ := volume.restrict A
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hb.measure_lt_top (μ := volume)⟩
  let H (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := energyDensity σS2 σΩ2 β E t ω x i j
  have hI {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h) (hh : ∀ x, |h x| ≤ 1) :
      Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) => h p.2 * H p.1 p.2) (P.prod μ) :=
    (memLp_weighted_energyDensity hd hS hΩ hne hk hk1 hE t hm hh i j (q := 1) le_rfl).integrable
      (by simp)
  have hD : Integrable (Function.uncurry fun ω x => (f x - g x) * H ω x) (P.prod μ) := by
    convert (hI hf hfB).sub (hI hg hgB) using 1
    funext p
    simp only [Function.uncurry, sub_mul, Pi.sub_apply]
  have hAs (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : Function.support h ⊆ A) :
      (∫ x, h x) = ∫ x, h x ∂μ := by simpa only [indicator_eq_self.2 hh] using integral_indicator (f := h) hA
  have he : Z =ᵐ[P] fun ω => ∫ x, (f x - g x) * H ω x ∂μ := by
    filter_upwards [(hI hf hfB).prod_right_ae, (hI hg hgB).prod_right_ae] with ω hω hω'
    change (∫ x, f x * H ω x) - (∫ x, g x * H ω x) = _
    rw [hAs _ ((Function.support_mul_subset_left _ _).trans hfs),
      hAs _ ((Function.support_mul_subset_left _ _).trans hgs), ← integral_sub hω hω']
    simp only [sub_mul]
  refine ⟨hD.integral_prod_left.congr he.symm, ?_⟩
  rw [integral_congr_ae (he.mono fun ω hω => congrArg abs hω)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hD.norm.integral_prod_left
    (.of_forall fun ω => by simpa only [Function.uncurry, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (f x - g x) * H ω x))).trans ?_
  simp only [Function.uncurry]
  rw [integral_integral_swap (f := fun ω x => ‖(f x - g x) * H ω x‖) hD.norm]
  have hpoint (x) := (integral_abs_energyDensity_rpow_le hd hS hΩ hne hk hk1 hE t x i j (q := 1) le_rfl).2
  simp only [Real.rpow_one, sub_self, mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one] at hpoint
  simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
  rw [hAs _ (fun x hx => by
    by_contra hn
    exact hx (by simp [Function.notMem_support.1 (fun h => hn (hfs h)),
      Function.notMem_support.1 (fun h => hn (hgs h))])), ← integral_const_mul]
  have hD' := hD.norm.integral_prod_right
  simp_rw [Function.uncurry, Real.norm_eq_abs, abs_mul, integral_const_mul] at hD'
  refine integral_mono hD' ?_ fun x => ?_
  · exact ((integrable_const (2 : ℝ)).mono' ((continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable)
      (.of_forall fun x => by
        simp only [Real.norm_eq_abs, Function.comp_apply, Pi.sub_apply, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (hfB x) (hgB x)).trans_eq (by norm_num)))).const_mul _
  · exact (mul_le_mul_of_nonneg_left (hpoint x) (abs_nonneg _)).trans_eq (mul_comm _ _)

end MatrixChaos.Energy
