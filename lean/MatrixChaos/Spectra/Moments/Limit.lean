module

public import MatrixChaos.Spectra.Moments.Mass
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyDir
import MatrixChaos.Common.Radon.Approx
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Common.Radon.Measurable
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Energy.Sub.DensityBounds
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Analysis.Matrix.Order

/-! The mass of an open set for the energy limit is at most the lower limit of the finite-time
masses; measurability and comparison of the trace and the directional masses. -/

public section

open MeasureTheory Matrix Set Filter Topology
open scoped ENNReal NNReal CompactlySupported MatrixOrder

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem trace_energyM_le_traceMass (hE : IsSmoothContVersion hX β E) (t : ℝ≥0) (ω : Ω)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (hfU : ∀ x, x ∉ U → f x = 0) :
    ENNReal.ofReal (energyM σS2 σΩ2 β E t f ω).trace ≤ traceMass σS2 σΩ2 β E t ω U := by
  let D (x : EuclideanSpace ℝ (Fin d)) := energyDensity σS2 σΩ2 β E t ω x
  have hc (i : Fin d) : Continuous fun x => D x i i := by
    have hA : Continuous (E t ω) := continuous_matrix fun a b => (hE.2.1 t ω a b).continuous
    exact ((hA.matrix_transpose.matrix_mul hA).matrix_elem i i).const_smul (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)))
  have hi (i : Fin d) : Integrable fun x => f x * D x i i :=
    (f.continuous.mul (hc i)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hsum : (energyM σS2 σΩ2 β E t f ω).trace = ∫ x, f x * (D x).trace := by
    change ∑ i, ∫ x, f x * D x i i = _
    rw [← integral_finsetSum _ fun i _ => hi i]
    exact integral_congr_ae (.of_forall fun x => (Finset.mul_sum _ _ _).symm)
  have hD0 (x) : 0 ≤ (D x).trace := trace_energyDensity_nonneg E t ω x
  have hint : Integrable fun x => f x * (D x).trace := by
    refine (integrable_finsetSum Finset.univ fun i _ => hi i).congr (.of_forall fun x => ?_)
    exact (Finset.mul_sum _ _ _).symm
  rw [hsum, ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun x => mul_nonneg (h01 x).1 (hD0 x)), traceMass, withDensity_apply _ hU,
    ← lintegral_indicator hU]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hD0 x) (h01 x).2)
  · simp [hfU x hx]

/-- Almost surely the limit mass of every bounded open set is at most the lower limit of the
finite-time masses along the integers. -/
theorem ae_energyLimit_le_liminf_traceMass (hν : IsEnergyLimit hX β ν dens)
    (hE : IsSmoothContVersion hX β E) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → Bornology.IsBounded U →
      ν ω U ≤ liminf (fun n : ℕ => traceMass σS2 σΩ2 β E n ω U) atTop := by
  filter_upwards [hν.2 E hE.1] with ω hω U hU hb
  have := (hν.1 ω).locallyFinite
  obtain ⟨f, _, h01, hf0, hlim, _⟩ := exists_monotone_compactlySupported_of_isOpen hU hb
  have hk (k : ℕ) : ∫⁻ x, ENNReal.ofReal (f k x) ∂ν ω ≤
      liminf (fun n : ℕ => traceMass σS2 σΩ2 β E n ω U) atTop := by
    have ht := (((Continuous.matrix_trace continuous_id).tendsto _).comp
      ((hω (f k) (f k).continuous (f k).hasCompactSupport).comp
        (tendsto_natCast_atTop_atTop (R := ℝ≥0))))
    simp only [Function.comp_def, id_eq,
      (hν.1 ω).trace_matrixIntegral_smul (μ := ν ω) (f k).integrable] at ht
    rw [← ofReal_integral_eq_lintegral_ofReal (f k).integrable (.of_forall fun x => (h01 k x).1),
      ← (ENNReal.tendsto_ofReal ht).liminf_eq]
    exact liminf_le_liminf (.of_forall fun n =>
      trace_energyM_le_traceMass hE n ω (f k) (h01 k) hU.measurableSet (hf0 k))
  calc
    ν ω U = ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂ν ω := by
      rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_congr fun x => ?_
      rw [(ENNReal.tendsto_ofReal (hlim x)).liminf_eq]
      by_cases hx : x ∈ U <;> simp [hx]
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂ν ω) atTop :=
      lintegral_liminf_le fun k => (f k).continuous.measurable.ennreal_ofReal
    _ ≤ _ := (liminf_le_liminf (.of_forall hk)).trans_eq (liminf_const _)

private theorem aemeasurable_matrixIntegral_limit (hν : IsEnergyLimit hX β ν dens)
    (hE : IsSmoothContVersion hX β E) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (i j : Fin d) :
    AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) i j) P := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun (n : ℕ) ω => energyM σS2 σΩ2 β E n f ω i j) (fun n => ?_) ?_
  · exact (((f.continuous.measurable.comp measurable_snd).mul
      (Energy.measurable_energyDensity_apply hE.1.2.2 n i j)).stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable.aemeasurable
  · filter_upwards [hν.2 E hE.1] with ω hω
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hω f f.continuous f.hasCompactSupport) i) j).comp
      tendsto_natCast_atTop_atTop

theorem aemeasurable_energyLimit_apply (hν : IsEnergyLimit hX β ν dens)
    (hE : IsSmoothContVersion hX β E) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    AEMeasurable (fun ω => ν ω A) P :=
  aemeasurable_traceMeasure_apply hν.1 (aemeasurable_matrixIntegral_limit hν hE) hA

theorem aemeasurable_energyDir_apply (hν : IsEnergyLimit hX β ν dens)
    (hE : IsSmoothContVersion hX β E) {ξ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    AEMeasurable (fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ A) P := by
  have hm (i j) := aemeasurable_symRadonApply hν.1 (aemeasurable_matrixIntegral_limit hν hE) hA hb i j
  have he (ω : Ω) : energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ A =
      ENNReal.ofReal (ξ ⬝ᵥ (symRadonApply (ν ω) (dens ω) A *ᵥ ξ)) := by
    have := (hν.1 ω).locallyFinite
    have hq (x) : 0 ≤ ξ ⬝ᵥ (dens ω x *ᵥ ξ) := by
      simpa only [star_trivial] using ((hν.1 ω).posSemidef x).dotProduct_mulVec_nonneg ξ
    have h1 : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (ν ω) :=
      (integrable_indicator_iff hA).2 (integrableOn_const hb.measure_lt_top.ne)
    have hqm : Measurable fun x => ξ ⬝ᵥ (dens ω x *ᵥ ξ) :=
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).measurable.comp
        (hν.1 ω).measurable
    have hfi : Integrable (fun x => A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (ξ ⬝ᵥ (dens ω x *ᵥ ξ))) (ν ω) := by
      refine h1.mul_bdd (c := ∑ j : Fin d, ∑ i : Fin d, |ξ i| * |ξ j|) hqm.aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hq x)]
      exact Direction.direction_density_le (hν.1 ω) ξ x
    rw [symRadonApply_eq_matrixIntegral_indicator hA,
      (hν.1 ω).dotProduct_matrixIntegral_smul_mulVec h1, energyDir, withDensity_apply _ hA,
      ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun x =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x) (hq x)), ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  simp only [he, dotProduct, mulVec]
  exact (Finset.aemeasurable_fun_sum _ fun i _ => (Finset.aemeasurable_fun_sum _ fun j _ =>
    (hm i j).mul_const _).const_mul _).ennreal_ofReal

omit mΩ in
/-- The directional measures are dominated by the trace measure. -/
theorem energyDir_le_trace {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h : IsSymPosRadon ν dens)
    {ξ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) : energyDir ν dens h ξ hξ ≤ ν := by
  have hle (x) : ξ ⬝ᵥ (dens x *ᵥ ξ) ≤ 1 := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (h.posSemidef x).nonneg
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
    have hquad : ξ ⬝ᵥ (dens x *ᵥ ξ) = ∑ i, (B i ⬝ᵥ ξ) ^ 2 := by
      rw [hB, ← mulVec_mulVec, dotProduct_transpose_mulVec]
      exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
    have htr : ∑ i, ∑ j, B i j ^ 2 = 1 := by
      rw [← h.trace_eq_one x, hB, trace_mul_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pow_two _
    have hξ' : ∑ j, ξ j ^ 2 = 1 := by
      rw [← hξ]
      exact Finset.sum_congr rfl fun j _ => pow_two _
    rw [hquad, ← htr]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [hξ', mul_one, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) ξ
  refine (withDensity_mono (.of_forall fun x => ?_)).trans_eq withDensity_one
  exact (ENNReal.ofReal_le_ofReal (hle x)).trans_eq ENNReal.ofReal_one

end MatrixChaos.Spectra
