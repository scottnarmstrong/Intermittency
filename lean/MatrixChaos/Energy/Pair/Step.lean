module

public import MatrixChaos.Energy.Pair.Decorrelation
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Frozen.exists_isSlBrownian
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Probability.Independence.Integration

/-! # A uniform lower bound across one band

With probability at least one half both inverse band matrices have bounded
operator norm. That event is independent of the past, even when the two band
matrices are dependent.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

open Separable

variable {d : ℕ} {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem measurable_pairInvNorm :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => matrixOpNorm A⁻¹) := by
  apply continuous_energyPair_matrixOpNorm.measurable.comp
  change Measurable (fun (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) => A⁻¹ i j)
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine continuous_id.matrix_det.measurable.inv.mul ?_
  apply Continuous.measurable
  apply Continuous.matrix_det
  unfold Matrix.updateRow
  fun_prop

private theorem exists_pairInvNorm_bound (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (β : ℝ) :
    ∃ (K : ℝ) (_ : 1 ≤ K) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (G : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ) (_ : IsProbabilityMeasure P₀)
      (hG : IsSlBrownian P₀ G σS2 σΩ2),
      3 / 4 ≤ P₀.real {ω | matrixOpNorm (leftBrownian hG β 1 ω)⁻¹ ≤ K} := by
  obtain ⟨Ω₀, m₀, P₀, G, hprob, hG⟩ := exists_isSlBrownian hd hS hΩ
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let U (ω : Ω₀) := matrixOpNorm (leftBrownian hG β 1 ω)⁻¹
  have hU : Measurable U := measurable_pairInvNorm.comp (leftBrownian hG β 1).measurable
  let μ := P₀.map U
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 hprob
  have ht := tendsto_measure_Iic_atTop μ
  rw [measure_univ] at ht
  have hthree : ENNReal.ofReal (3 / 4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h' := (ht.eventually_const_lt hthree).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨K, hK, hK₁⟩ := h'.exists
  refine ⟨K, hK₁, Ω₀, m₀, P₀, G, hprob, hG, ?_⟩
  have hK' : ENNReal.ofReal (3 / 4) ≤ P₀ {ω | U ω ≤ K} := by
    change ENNReal.ofReal (3 / 4) ≤ P₀ (U ⁻¹' Set.Iic K)
    rw [← Measure.map_apply hU measurableSet_Iic]
    exact hK.le
  have h := ENNReal.toReal_mono (measure_ne_top P₀ _) hK'
  simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 4 : ℝ))] using h

private theorem pair_band_norm_lower {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {K : ℝ} (hK : matrixOpNorm A⁻¹ ≤ K) (v : Fin d → ℝ) :
    euclidNorm v ≤ K * euclidNorm (A *ᵥ v) := by
  have h := euclidNorm_mulVec_le_matrixOpNorm A⁻¹ (A *ᵥ v)
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec] at h
  exact h.trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))

/-- The expected energy product loses at most a uniform positive factor across
one unit band. -/
theorem exists_mul_integral_energyDensity_pair_le_succ (hd : 2 ≤ d) {σS2 σΩ2 : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (β : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ k₀ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK1 k₀ → k₀ 0 = 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (s : ℝ≥0) (e : Fin d → ℝ), e ⬝ᵥ e = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin d),
        κ * (∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) s ω x *ᵥ e)) *
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) s ω y *ᵥ e)) ∂P) ≤
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) (s + 1) ω x *ᵥ e)) *
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) (s + 1) ω y *ᵥ e)) ∂P := by
  obtain ⟨K, hK, Ω₀, m₀, P₀, G, hprob, hG, htail⟩ := exists_pairInvNorm_bound hd hS.le hΩ β
  let c := tensorC σS2 σΩ2 * β ^ 2
  let factor := Real.exp (-c) / K ^ 2
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 ≤ c := by unfold c tensorC; positivity
  have hfactor : 0 < factor := by dsimp [factor]; positivity
  have hfactor₁ : factor ≤ 1 := (div_le_one (by positivity)).2
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)).trans (one_le_pow₀ hK))
  refine ⟨factor ^ 2 / 2, by positivity, ?_, ?_⟩
  · have := pow_le_one₀ hfactor.le hfactor₁ (n := 2)
    linarith
  intro k₀ hk hk₀1 Ω mΩ P inst X hX s e he x y
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let z (i : Bool) : EuclideanSpace ℝ (Fin d) := if i then y else x
  let A (ω : Ω) (i : Bool) :=
    sepChaos (isSepNoise_restart hX s hk.1) β 1 (Real.exp (s : ℝ) • z i) ω
  let m : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap A inferInstance
  let 𝓕 := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hind : Indep (m ()) (𝓕 s) P := by
    simpa only [A, m, add_tsub_cancel_left] using
      indep_sepChaos_band_past hX hk hk₀1 β (s := s) (t := s + 1) le_self_add z
  let U (i : Bool) (ω : Ω) := matrixOpNorm (A ω i)⁻¹
  let S (i : Bool) : Set Ω := {ω | U i ω ≤ K}
  let good := S false ∩ S true
  have hA : Measurable A := measurable_pi_iff.mpr fun i =>
    (sepChaos (isSepNoise_restart hX s hk.1) β 1 (Real.exp (s : ℝ) • z i)).measurable
  have hAm : Measurable[m ()] A := Measurable.of_comap_le le_rfl
  have hUm (i : Bool) : Measurable[m ()] (U i) :=
    measurable_pairInvNorm.comp ((measurable_pi_apply i).comp hAm)
  have hSm (i : Bool) : MeasurableSet[m ()] (S i) := measurableSet_le (hUm i) measurable_const
  have hgood : MeasurableSet[m ()] good := (hSm false).inter (hSm true)
  have hSambient (i : Bool) : MeasurableSet (S i) := hA.comap_le _ (hSm i)
  have hSprob (i : Bool) : 3 / 4 ≤ P.real (S i) := by
    have hId : IdentDistrib (fun ω => A ω i) (leftBrownian hG β 1) P P₀ := by
      simpa only [A, add_tsub_cancel_left] using
        identDistrib_sepChaos_band hX hk hk₀1 hG β s (s + 1) (z i)
    have hEq := (hId.comp measurable_pairInvNorm).measure_mem_eq
      (s := Set.Iic K) measurableSet_Iic
    exact htail.trans_eq (congrArg ENNReal.toReal hEq.symm)
  have hprobGood : 1 / 2 ≤ P.real good := by
    have h := measureReal_union_add_inter (μ := P) (s := S false) (hSambient true)
    have hu : P.real (S false ∪ S true) ≤ 1 := measureReal_le_one
    linarith only [h, hu, hSprob false, hSprob true]
  let F (t : ℝ≥0) (i : Bool) (ω : Ω) :=
    e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω (z i) *ᵥ e)
  let p (t : ℝ≥0) (ω : Ω) := F t false ω * F t true ω
  have hf (t : ℝ≥0) (i : Bool) (ω : Ω) : 0 ≤ F t i ω := by
    dsimp only [F]
    rw [energyDensity_quadratic_eq]
    positivity
  have hFm (i : Bool) : Measurable[𝓕 s] (F s i) := by
    simp_rw [F, energyDensity_quadratic_eq]
    exact (measurable_energyPair_quadratic σS2 σΩ2 β s e).comp
      (measurable_energyPair_sepChaos_past hd hS hΩ hk hk₀1 hX β s (z i))
  have hpm : Measurable[𝓕 s] (p s) := (hFm false).mul (hFm true)
  have hip (t : ℝ≥0) : Integrable (p t) P :=
    (integral_energyDensity_pair_le_moment hd hS hΩ hk hk₀1 hX β t x y he).1
  let I := good.indicator (fun _ : Ω => (1 : ℝ))
  have hIi : I ⟂ᵢ[P] p s := indep_of_indep_of_le hind
    (measurable_const.indicator hgood).comap_le hpm.comap_le
  have hIa : Measurable I := measurable_const.indicator (hA.comap_le _ hgood)
  have hII : Integrable I P := (integrable_const _).indicator (hA.comap_le _ hgood)
  have hmul := hIi.integral_fun_mul_eq_mul_integral hIa.aestronglyMeasurable
    (hip s).aestronglyMeasurable
  have hI : ∫ ω, I ω ∂P = P.real good := integral_indicator_one (hA.comap_le _ hgood)
  rw [hI] at hmul
  have hnext (i : Bool) : ∀ᵐ ω ∂P, ω ∈ S i → factor * F s i ω ≤ F (s + 1) i ω := by
    filter_upwards [sepChaos_restart_ae hX hk hk₀1 β s 1 (z i),
      sepChaos_ae_det_ne_zero hd hS hΩ hk hk₀1
        (isSepNoise_restart hX s hk.1) β 1 (Real.exp (s : ℝ) • z i)] with ω hR hA₀ hmem
    let v := sepChaos hX β s (z i) ω *ᵥ e
    have hlen := pair_band_norm_lower hA₀ (show matrixOpNorm (A ω i)⁻¹ ≤ K from hmem) v
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlen 2
    simp only [F, energyDensity_quadratic_eq, hR, ← mulVec_mulVec, NNReal.coe_add, NNReal.coe_one]
    change factor * (Real.exp (-(c * s)) * euclidNorm v ^ 2) ≤
      Real.exp (-(c * ((s : ℝ) + 1))) * euclidNorm (A ω i *ᵥ v) ^ 2
    rw [show -(c * ((s : ℝ) + 1)) = -(c * s) + -c by ring, Real.exp_add]
    dsimp only [factor]
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hKp)]
    calc
      _ = (Real.exp (-(c * s)) * Real.exp (-c)) * euclidNorm v ^ 2 := by ring
      _ ≤ (Real.exp (-(c * s)) * Real.exp (-c)) * (K * euclidNorm (A ω i *ᵥ v)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hle : (fun ω => factor ^ 2 * (I ω * p s ω)) ≤ᵐ[P] p (s + 1) := by
    filter_upwards [hnext false, hnext true] with ω hx hy
    by_cases hw : ω ∈ good
    · simp only [I, Set.indicator_of_mem hw, one_mul, p]
      rw [show factor ^ 2 * (F s false ω * F s true ω) =
        (factor * F s false ω) * (factor * F s true ω) by ring]
      exact mul_le_mul (hx hw.1) (hy hw.2) (mul_nonneg hfactor.le (hf s true ω)) (hf _ _ _)
    · simp only [I, Set.indicator_of_notMem hw, zero_mul, mul_zero, p]
      exact mul_nonneg (hf _ _ _) (hf _ _ _)
  have hleI := integral_mono_ae ((hIi.integrable_mul hII (hip s)).const_mul (factor ^ 2))
    (hip (s + 1)) hle
  rw [integral_const_mul] at hleI
  simp only [Pi.mul_apply, hmul] at hleI
  have hp₀ : 0 ≤ ∫ ω, p s ω ∂P :=
    integral_nonneg fun ω => mul_nonneg (hf _ _ ω) (hf _ _ ω)
  change factor ^ 2 / 2 * (∫ ω, p s ω ∂P) ≤ ∫ ω, p (s + 1) ω ∂P
  calc
    _ = factor ^ 2 * ((1 / 2) * ∫ ω, p s ω ∂P) := by ring
    _ ≤ factor ^ 2 * (P.real good * ∫ ω, p s ω ∂P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprobGood hp₀) (sq_nonneg _)
    _ ≤ _ := hleI

end MatrixChaos.Energy
