module

public import Algsuperdiff.Section3.Provider.Corrector.Realization
import Algsuperdiff.Section3.Provider.Corrector.MollifierConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Local convergence of fast stationary L2 approximations -/

public section

open Homogenization MeasureTheory Filter
open Algsuperdiff.Probability.Stationary
open Algsuperdiff.Section3.Provider.Corrector
open scoped ENNReal

namespace AZCondensed

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Vec d) Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableConstVAdd (Vec d) Ω]
  [MeasurableVAdd₂ (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]

/-- Summably fast stationary approximations converge locally in integral norm
for almost every realization, simultaneously on all compact balls. -/
theorem ae_local_integral_norm_realize_sub_tendsto
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {p : Ω → E} {q : ℕ → Ω → E}
    (hp : StronglyMeasurable p) (hq : ∀ n, StronglyMeasurable (q n))
    (herr : ∀ n, eLpNorm (q n - p) 2 μ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ,
      Tendsto (fun n ↦ ∫ x in Metric.closedBall (0 : Vec d) (N : ℝ),
        ‖realize (q n) ω x - realize p ω x‖) atTop (nhds 0) := by
  let D := fun n ↦ q n - p
  have hD (n : ℕ) : StronglyMeasurable (D n) := (hq n).sub hp
  refine ae_all_iff.mpr fun N ↦ ?_
  let ν := volume.restrict (Metric.closedBall (0 : Vec d) (N : ℝ))
  have hν : ν Set.univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  let L := fun n ω ↦ ∫⁻ x, ‖realize (D n) ω x‖ₑ ∂ν
  have hLm (n : ℕ) : Measurable (L n) :=
    ((stronglyMeasurable_uncurry_realize (hD n)).measurable.enorm).lintegral_prod_right'
  have hL (n : ℕ) : ∫⁻ ω, L n ω ∂μ ≤ ν Set.univ * (2⁻¹ : ℝ≥0∞) ^ n := by
    change (∫⁻ ω, ∫⁻ x, ‖realize (D n) ω x‖ₑ ∂ν ∂μ) ≤ _
    rw [lintegral_lintegral_swap (stronglyMeasurable_uncurry_realize (hD n)).measurable.enorm.aemeasurable]
    have htrans (x : Vec d) :
        (∫⁻ ω, ‖realize (D n) ω x‖ₑ ∂μ) = ∫⁻ ω, ‖D n ω‖ₑ ∂μ :=
      (measurePreserving_const_vadd (μ := μ) x).lintegral_comp (hD n).measurable.enorm
    simp_rw [htrans]
    rw [lintegral_const, mul_comm, ← eLpNorm_one_eq_lintegral_enorm (hD n).aestronglyMeasurable]
    gcongr
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (herr n)
  have hfin : ∫⁻ ω, ∑' n, L n ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hLm n).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hL)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top hν (by norm_num)
  filter_upwards [ae_lt_top' (Measurable.tsum hLm).aemeasurable hfin] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simp only [Function.comp_def, ENNReal.toReal_zero] at hto
  refine hto.congr fun n ↦ ?_
  exact (integral_norm_eq_lintegral_enorm (stronglyMeasurable_realize (hD n) ω).aestronglyMeasurable).symm

/-- Pairings against a continuous compactly supported scalar pass to the local
L1 limit of stationary realizations. -/
theorem integral_coord_mul_tendsto_of_local_integral_norm
    {u : Vec d → HilbertVec d} {uₙ : ℕ → Vec d → HilbertVec d}
    (hu : LocallyIntegrable u volume) (hun : ∀ n, LocallyIntegrable (uₙ n) volume)
    (ht : ∀ N : ℕ, Tendsto (fun n ↦ ∫ x in Metric.closedBall (0 : Vec d) (N : ℝ),
      ‖uₙ n x - u x‖) atTop (nhds 0))
    {φ : Vec d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin d) :
    Tendsto (fun n ↦ ∫ x, (uₙ n x).toVec i * φ x) atTop
      (nhds (∫ x, (u x).toVec i * φ x)) := by
  have hφK := hφc.isCompact
  obtain ⟨R, hR⟩ := hφK.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let K := Metric.closedBall (0 : Vec d) (N : ℝ)
  have hsub : tsupport φ ⊆ K := hR.trans (Metric.closedBall_subset_closedBall hN.le)
  obtain ⟨C, hC⟩ := hφK.exists_bound_of_continuousOn hφ.continuousOn
  let L := max C 0
  have hL : 0 ≤ L := le_max_right _ _
  let π := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d ↦ ℝ) i
  have hint (v : Vec d → HilbertVec d) (hv : LocallyIntegrable v volume) :
      Integrable (fun x ↦ (v x).toVec i * φ x) volume := by
    have hproj : LocallyIntegrable (fun x ↦ (v x).toVec i) volume := by
      refine hv.mono (π.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using HilbertVec.abs_apply_le_norm (v x) i
    exact hproj.integrable_smul_right_of_hasCompactSupport hφ hφc
  have hbound (n : ℕ) : |(∫ x, (uₙ n x).toVec i * φ x) -
      ∫ x, (u x).toVec i * φ x| ≤ L * ∫ x in K, ‖uₙ n x - u x‖ := by
    rw [← integral_sub (hint _ (hun n)) (hint _ hu)]
    have he : ∀ x, (uₙ n x).toVec i * φ x - (u x).toVec i * φ x =
        (uₙ n x - u x).toVec i * φ x := by
      intro x
      change (uₙ n x).toVec i * φ x - (u x).toVec i * φ x =
        ((uₙ n x).toVec i - (u x).toVec i) * φ x
      ring
    simp_rw [he]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x ↦
      (uₙ n x - u x).toVec i * φ x) (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h)), mul_zero])]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((((hun n).sub hu).integrableOn_isCompact (isCompact_closedBall _ _)).norm.const_mul L) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    by_cases hxt : x ∈ tsupport φ
    · rw [norm_mul, Real.norm_eq_abs]
      calc
        |(uₙ n x - u x).toVec i| * ‖φ x‖ ≤ ‖uₙ n x - u x‖ * L :=
          mul_le_mul (HilbertVec.abs_apply_le_norm _ _) ((hC x hxt).trans (le_max_left _ _))
            (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_comm _ _
    · rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
  have hh := (ht N).const_mul L
  rw [mul_zero] at hh
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n) hh

end AZCondensed
