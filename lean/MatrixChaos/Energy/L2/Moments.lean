module

public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Energy.Pair.Moment
import MatrixChaos.Separable.Mart.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! # Second moments of the diagonal entries of `𝓜_t(A)`

`N_i := ∫⁻_A 𝓟_t(x)_ii dx` dominates the entries of `𝓜_t(A)`, equals `𝓜_t(A)_ii` almost surely,
and `E[N_i²]` is the integral over `A × A` of the two-point moment of the energy in direction
`e_i` (`sections/09-pf-energy.tex:39-42`). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin d))}

omit [MeasurableSpace Ω] in
/-- The entries of `𝓜_t(A)` are integrals of the density over `A`. -/
theorem energyL2_energyM_apply (hAm : MeasurableSet A) (t : ℝ≥0) (ω : Ω) (i j : Fin d) :
    energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j =
      ∫ x in A, energyDensity σS2 σΩ2 β E' t ω x i j := by
  simp only [energyM, matrixIntegral, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_indicator hAm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x ∈ A <;> simp [h]

omit [MeasurableSpace Ω] in
private theorem energyL2_density_apply (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : energyDensity σS2 σΩ2 β E' t ω x i j =
      Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) * ∑ k, E' t ω x k i * E' t ω x k j := by
  simp only [energyDensity, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul]

omit [MeasurableSpace Ω] in
private theorem energyL2_density_diag_nonneg (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : 0 ≤ energyDensity σS2 σΩ2 β E' t ω x i i := by
  rw [energyL2_density_apply]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => mul_self_nonneg _)

private theorem energyL2_measurable_density (hE' : IsJointVersion hX β E') (t : ℝ≥0)
    (i : Fin d) : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω =>
      ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t p.2 p.1 i i) := by
  refine Measurable.ennreal_ofReal ?_
  simp only [energyL2_density_apply]
  exact (Finset.measurable_sum _ fun k _ =>
    (Separable.sepMart_measurable_entry hE' t k i).mul
      (Separable.sepMart_measurable_entry hE' t k i)).const_mul _

private theorem energyL2_measurable_section (hE' : IsJointVersion hX β E') (t : ℝ≥0)
    (i : Fin d) (ω : Ω) : Measurable fun x => energyDensity σS2 σΩ2 β E' t ω x i i := by
  simp only [energyL2_density_apply]
  exact (Finset.measurable_sum _ fun k _ =>
    ((Separable.sepMart_measurable_entry hE' t k i).comp
        (measurable_prodMk_right (y := ω))).mul
      ((Separable.sepMart_measurable_entry hE' t k i).comp
        (measurable_prodMk_right (y := ω)))).const_mul _

/-- Measurability of `N_i`. -/
theorem energyL2_measurable_lintegral (hE' : IsJointVersion hX β E') (t : ℝ≥0) (i : Fin d) :
    Measurable fun ω =>
      ∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i) :=
  (energyL2_measurable_density hE' t i).lintegral_prod_left'

/-- `|𝓜_t(A)_ij| ≤ N_i + N_j`. -/
theorem energyL2_enorm_energyM_le (hE' : IsJointVersion hX β E') (hAm : MeasurableSet A)
    (t : ℝ≥0) (ω : Ω) (i j : Fin d) :
    ‖energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j‖ₑ ≤
      (∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i)) +
        ∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x j j) := by
  rw [energyL2_energyM_apply hAm,
    ← lintegral_add_left (f := fun x => ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i))
      (energyL2_measurable_section hE' t i ω).ennreal_ofReal]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (energyL2_density_diag_nonneg t ω x i)
    (energyL2_density_diag_nonneg t ω x j)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [energyL2_density_apply, abs_mul, Real.abs_exp, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)) (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (E' t ω x k i - E' t ω x k j),
    sq_nonneg (E' t ω x k i + E' t ω x k j)]

private theorem energyL2_unit (i : Fin d) :
    (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp

/-- At a fixed point the version may be replaced by the chaos itself. -/
private theorem energyL2_ae_density (hE' : IsJointVersion hX β E') (t : ℝ≥0) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i) =
      ENNReal.ofReal (Pi.single i 1 ⬝ᵥ
        (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ Pi.single i 1)) := by
  filter_upwards [hE'.2 t x] with ω hω
  simp only [single_one_dotProduct, mulVec_single_one, col_apply, energyDensity, hω]

private theorem energyL2_quadratic_nonneg (t : ℝ≥0) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (ω : Ω) : 0 ≤ Pi.single i 1 ⬝ᵥ
      (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ Pi.single i 1) := by
  rw [energyDensity_quadratic_eq]
  positivity

private theorem energyL2_lintegral_sq_lintegral {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] {q : Y → Ω → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) :
    ∫⁻ ω, (∫⁻ x, q x ω ∂ρ) ^ 2 ∂P = ∫⁻ p, ∫⁻ ω, q p.1 ω * q p.2 ω ∂P ∂ρ.prod ρ := by
  have hqq : Measurable fun z : (Y × Y) × Ω => q z.1.1 z.2 * q z.1.2 z.2 :=
    (hq.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hq.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [lintegral_lintegral_swap hqq.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable fun x => q x ω := hq.comp measurable_prodMk_right
  rw [lintegral_prod_mul hm.aemeasurable hm.aemeasurable, sq]

private theorem energyL2_ofReal_pair (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsJointVersion hX β E') (t : ℝ≥0)
    (i : Fin d) (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (∫ ω,
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω x *ᵥ
          Pi.single i 1)) *
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω y *ᵥ
          Pi.single i 1)) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i) *
        ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω y i i) ∂P := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integral_energyDensity_pair_le_moment hd hS hΩ hk₀ hk₀1 hX β t x y (energyL2_unit i)).1
    (.of_forall fun ω => mul_nonneg (energyL2_quadratic_nonneg t i x ω)
      (energyL2_quadratic_nonneg t i y ω))]
  refine lintegral_congr_ae ?_
  filter_upwards [energyL2_ae_density hE' t i x, energyL2_ae_density hE' t i y] with ω hx hy
  rw [ENNReal.ofReal_mul (energyL2_quadratic_nonneg t i x ω), ← hx, ← hy]

/-- Measurability of the two-point moment in the two points. -/
theorem energyL2_measurable_pair (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsJointVersion hX β E') (t : ℝ≥0)
    (i : Fin d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (∫ ω,
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.1 *ᵥ
          Pi.single i 1)) *
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.2 *ᵥ
          Pi.single i 1)) ∂P) := by
  simp only [energyL2_ofReal_pair hd hS hΩ hk₀ hk₀1 hE' t i]
  have hq := energyL2_measurable_density hE' t i
  exact Measurable.lintegral_prod_right'
    (f := fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
      ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t z.2 z.1.1 i i) *
        ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t z.2 z.1.2 i i))
    ((hq.comp (measurable_fst.fst.prodMk measurable_snd) :).mul
      (hq.comp (measurable_fst.snd.prodMk measurable_snd) :))

/-- Tonelli: `E[N_i²]` is the integral over `A × A` of the two-point moment. -/
theorem energyL2_lintegral_sq (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsJointVersion hX β E')
    (hAb : Bornology.IsBounded A) (t : ℝ≥0) (i : Fin d) :
    ∫⁻ ω, (∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i)) ^ 2 ∂P =
      ∫⁻ p, ENNReal.ofReal (∫ ω,
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.1 *ᵥ
          Pi.single i 1)) *
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.2 *ᵥ
          Pi.single i 1)) ∂P) ∂((volume.restrict A).prod (volume.restrict A)) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
  refine (energyL2_lintegral_sq_lintegral (volume.restrict A)
    (q := fun x ω => ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i))
    (energyL2_measurable_density hE' t i)).trans (lintegral_congr fun p => ?_)
  exact (energyL2_ofReal_pair hd hS hΩ hk₀ hk₀1 hE' t i p.1 p.2).symm

/-- Almost surely the density is integrable on `A`, so that `N_i = 𝓜_t(A)_ii`. -/
theorem energyL2_ae_lintegral_eq (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsJointVersion hX β E')
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A) (t : ℝ≥0) (i : Fin d) :
    ∀ᵐ ω ∂P, (∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i)) =
      ENNReal.ofReal (energyM σS2 σΩ2 β E' t (A.indicator 1) ω i i) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
  have hq := energyL2_measurable_density hE' t i
  -- the density has mean one at each point
  have h1 (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i) ∂P = 1 := by
    have h := integrable_pow_energyDensity_sepChaos hd hS hΩ hk₀ hk₀1 hX β t x (energyL2_unit i) 1
    simp only [pow_one, Nat.cast_one, sub_self, mul_zero, zero_mul, Real.exp_zero] at h
    rw [lintegral_congr_ae (energyL2_ae_density hE' t i x), ← ofReal_integral_eq_lintegral_ofReal
      h.1 (.of_forall (energyL2_quadratic_nonneg t i x)), h.2, ENNReal.ofReal_one]
  have hfin : ∀ᵐ ω ∂P,
      (∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i)) < ∞ := by
    refine ae_lt_top (energyL2_measurable_lintegral hE' t i) ?_
    rw [← lintegral_lintegral_swap hq.aemeasurable]
    simp only [h1, lintegral_one]
    exact measure_ne_top _ _
  filter_upwards [hfin] with ω hω
  rw [energyL2_energyM_apply hAm, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => energyL2_density_diag_nonneg t ω x i) (energyL2_measurable_section hE' t i ω).aestronglyMeasurable]
  exact (ENNReal.ofReal_toReal hω.ne).symm

end MatrixChaos.Energy
