module

public import MatrixChaos.Separable.Dist.Localization
import MatrixChaos.Separable.Dist.Covariance
import MatrixChaos.Separable.KernelEst.Log
import MatrixChaos.Separable.KernelEst.Integrability
import MatrixChaos.Common.Sobolev.Bessel.Bound
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring

/-! The two-point Bessel estimate and the Cauchy limit in Theorem 4.4(i) (08:28–33). -/

public section

open MeasureTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem sepDist_pairing_sub
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    {a b : Space d → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, Integrable (fun x => χ x * a x i j))
    (hb : ∀ i j, Integrable (fun x => χ x * b x i j)) :
    funPairing (testMatrix (testSmul χ Φ)) (fun x => a x - b x) =
      funPairing (testMatrix (testSmul χ Φ)) a - funPairing (testMatrix (testSmul χ Φ)) b := by
  simp only [funPairing_testSmul]
  unfold funPairing
  have h (g : Space d → Matrix (Fin d) (Fin d) ℝ)
      (hg : ∀ i j, Integrable (fun x => χ x * g x i j)) :
      Integrable (fun x => frob (testMatrix Φ x) (χ x • g x)) := by
    simp_rw [frob_eq_sum_entries, testMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    obtain ⟨C, hC⟩ := (Φ i j).hasCompactSupport.exists_bound_of_continuous (Φ i j).continuous
    exact (hg i j).bdd_mul (Φ i j).continuous.aestronglyMeasurable (.of_forall hC)
  rw [← integral_sub (h a ha) (h b hb)]
  congr 1
  funext x
  simp only [frob_eq_sum_entries, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]

private theorem sepDist_bessel_integral_tendsto_zero
    (hd : 1 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    {α s : ℝ} (hα₀ : 0 ≤ α) (hs : α / 2 < s) (hsd : 2 * s < d)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤) :
    Tendsto (fun u : ℝ≥0 × ℝ≥0 => ∫ p : Space d × Space d,
      |χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) *
        (d * (Real.exp (α * kernelK k₀ u.1 p.1 p.2) -
          Real.exp (α * kernelK k₀ u.2 p.1 p.2)))|) (atTop ×ˢ atTop) (𝓝 0) := by
  let γ := (d : ℝ) - 2 * s
  obtain ⟨B, c, hc, hB⟩ := besselKernel_le (d := d) (by linarith : 0 < s)
  simp only [min_eq_left (sub_nonpos.mpr hsd.le), ite_eq_right hsd.ne, sub_zero] at hB
  have hγ : 2 * s - (d : ℝ) = -γ := by dsimp [γ]; ring
  simp only [hγ] at hB
  obtain ⟨A, hA⟩ := exp_kernelK_bounds hk₀ hk₀1
  obtain ⟨L, hL⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let K := tsupport χ
  let w (p : Space d × Space d) := (min ‖p.1 - p.2‖ 1) ^ (-(α + γ))
  let C := L * L * (max B 0) * (d * (2 * Real.exp (α * A)))
  let F (u : ℝ≥0 × ℝ≥0) (p : Space d × Space d) :=
    |χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) *
      (d * (Real.exp (α * kernelK k₀ u.1 p.1 p.2) -
        Real.exp (α * kernelK k₀ u.2 p.1 p.2)))|
  have hwm : Integrable ((K ×ˢ K).indicator w) :=
    (integrable_indicator_iff
      (χ.hasCompactSupport.measurableSet.prod χ.hasCompactSupport.measurableSet)).mpr (integrableOn_min_norm_sub_rpow_neg hd χ.hasCompactSupport
        (by dsimp [γ]; linarith only [hs] : α + γ < d))
  have hk (u : ℝ≥0) : Measurable (fun p : Space d × Space d => kernelK k₀ u p.1 p.2) :=
    (continuous_kernelK hk₀.1).measurable.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hmeas (u : ℝ≥0 × ℝ≥0) : Measurable (F u) := by
    apply continuous_abs.measurable.comp
    exact (((χ.continuous.measurable.comp measurable_fst).mul
      (χ.continuous.measurable.comp measurable_snd)).mul
      ((measurable_besselKernel s).comp (measurable_fst.sub measurable_snd))).mul
      (measurable_const.mul (((hk u.1).const_mul α).exp.sub ((hk u.2).const_mul α).exp))
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ p : Space d × Space d ∂(volume : Measure (Space d × Space d)), p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    have hm : MeasurableSet {p : Space d × Space d | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    refine (Measure.ae_prod_iff_ae_ae hm).2 (.of_forall fun x => ?_)
    change ∀ᵐ y ∂(volume : Measure (Space d)), x ≠ y
    apply ae_iff.2
    have he : {y : Space d | ¬ (x ≠ y)} = {x} := by ext y; simp [eq_comm]
    rw [he, measure_singleton]
  have hbound (u : ℝ≥0 × ℝ≥0) : ∀ᵐ p ∂volume, ‖F u p‖ ≤ C * (K ×ˢ K).indicator w p := by
    filter_upwards [hne] with p hp
    by_cases hmem : p ∈ K ×ˢ K
    · have hpos : 0 < min ‖p.1 - p.2‖ 1 :=
        lt_min (norm_pos_iff.2 (sub_ne_zero.2 hp)) one_pos
      have hb : besselKernel d s (p.1 - p.2) ≤ max B 0 * (min ‖p.1 - p.2‖ 1) ^ (-γ) := by
        refine (hB _ (sub_ne_zero.2 hp)).trans ?_
        calc
          _ ≤ (max B 0 * (min ‖p.1 - p.2‖ 1) ^ (-γ)) *
                Real.exp (-(c * ‖p.1 - p.2‖)) := by gcongr; exact le_max_left _ _
          _ ≤ _ := mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg _))))
      have he (v : ℝ≥0) := (hA α hα₀ v p.1 p.2 hp).2
      have habs : |Real.exp (α * kernelK k₀ u.1 p.1 p.2) -
          Real.exp (α * kernelK k₀ u.2 p.1 p.2)| ≤
            2 * Real.exp (α * A) * (min ‖p.1 - p.2‖ 1) ^ (-α) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), two_mul, add_mul]
        exact add_le_add (he _) (he _)
      rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_abs]
      calc
        F u p ≤ (L * L) * (max B 0 * (min ‖p.1 - p.2‖ 1) ^ (-γ)) *
            (d * (2 * Real.exp (α * A) * (min ‖p.1 - p.2‖ 1) ^ (-α))) := by
          simp only [F, abs_mul, abs_of_nonneg (besselKernel_nonneg _ _),
            abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          rw [← Real.norm_eq_abs (χ p.1), ← Real.norm_eq_abs (χ p.2)]
          exact mul_le_mul
            (mul_le_mul (mul_le_mul (hL _) (hL _) (norm_nonneg _) hL₀) hb
              (besselKernel_nonneg _ _) (mul_nonneg hL₀ hL₀))
            (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg d))
            (mul_nonneg (Nat.cast_nonneg d) (abs_nonneg _)) (by positivity)
        _ = _ := by
          dsimp [C, w]
          rw [neg_add, Real.rpow_add hpos]
          ring
    · have hz : χ p.1 = 0 ∨ χ p.2 = 0 := by
        by_contra! h
        exact hmem ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩
      rcases hz with h | h <;> simp [F, indicator_of_notMem hmem, h]
  have hlim : ∀ᵐ p ∂volume, Tendsto (fun u => F u p) (atTop ×ˢ atTop) (𝓝 0) := by
    filter_upwards [hne] with p hp
    have H := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_kernelK_atTop hk₀ hp).const_mul α)
    have HH := (H.comp tendsto_fst).sub (H.comp tendsto_snd)
    simpa only [F, Function.comp_apply, sub_self, mul_zero, abs_zero] using
      ((HH.const_mul (d : ℝ)).const_mul (χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2))).abs
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun u => (hmeas u).aestronglyMeasurable)
      (.of_forall hbound) (hwm.const_mul C) hlim

private theorem sepDist_cauchy_below_half_dimension (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E')
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ)
    (hs : β ^ 2 * tensorC σS2 σΩ2 / 2 < s) (hsd : 2 * s < d) :
    Tendsto (fun u : ℝ≥0 × ℝ≥0 => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
      funPairing (testMatrix (testSmul χ Φ)) (E' u.1 ω) -
        funPairing (testMatrix (testSmul χ Φ)) (E' u.2 ω)) ^ 2 ∂P)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let α := β ^ 2 * tensorC σS2 σΩ2
  have hα₀ : 0 ≤ α := mul_nonneg (sq_nonneg _) (add_nonneg hS hΩ)
  have hs₀ : 0 < s := by linarith only [hα₀, hs]
  let F (u : ℝ≥0 × ℝ≥0) (p : Space d × Space d) :=
    |χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) *
      (d * (Real.exp (α * kernelK k₀ u.1 p.1 p.2) -
        Real.exp (α * kernelK k₀ u.2 p.1 p.2)))|
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp
    (sepDist_bessel_integral_tendsto_zero (by omega : 1 ≤ d) hk₀ hk₀1 hα₀ hs hsd χ)
  simp only [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) ?_
  rintro ⟨t, r⟩
  let g (ω : Ω) (x : Space d) := E' t ω x - E' r ω x
  have hloc := sepDist_localLp hd hS hΩ hne hk₀ hk₀1 hE'
  have hg : ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => χ x * g ω x i j) ∧
      MemLp (fun x => χ x * g ω x i j) 2 := by
    filter_upwards [hloc t χ, hloc r χ] with ω ht hr i j
    have he : (fun x => χ x * g ω x i j) =
        (fun x => χ x * E' t ω x i j) - (fun x => χ x * E' r ω x i j) :=
      funext fun x => mul_sub (χ x) (E' t ω x i j) (E' r ω x i j)
    rw [he]
    exact ⟨(ht i j).1.sub (hr i j).1, (ht i j).2.sub (hr i j).2⟩
  have hpair : ∀ᵐ ω ∂P, ∀ Φ, funPairing (testMatrix (testSmul χ Φ)) (g ω) =
      funPairing (testMatrix (testSmul χ Φ)) (E' t ω) -
        funPairing (testMatrix (testSmul χ Φ)) (E' r ω) := by
    filter_upwards [hloc t χ, hloc r χ] with ω ht hr Φ
    exact sepDist_pairing_sub χ Φ (fun i j => (ht i j).1) (fun i j => (hr i j).1)
  have hE := lintegral_sobolevNegNorm_sq_le_bessel hs₀ χ hg
    (sepDist_integrable_bessel_increment hd hS hΩ hne hk₀ hk₀1 hE' r t χ hs₀)
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hE.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [hpair] with ω hω
    simp_rw [hω]
  · have hcov {a b : ℝ≥0} (hab : a ≤ b) :=
      sepDist_integral_increment hd hS hΩ hne hk₀ hk₀1 hE' hab
    have hpoint (p : Space d × Space d) :
        |χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) *
          (∫ ω, frob (g ω p.1) (g ω p.2) ∂P)| = F (t, r) p := by
      rcases le_total r t with hrt | htr
      · simpa only [g, F] using congrArg (fun z => |χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) * z|)
          (hcov hrt p.1 p.2)
      · have he (ω : Ω) : frob (g ω p.1) (g ω p.2) =
            frob (E' r ω p.1 - E' t ω p.1) (E' r ω p.2 - E' t ω p.2) := by
          simp only [frob_eq_sum_entries, g, Matrix.sub_apply]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [he, hcov htr]
        simp only [F, abs_mul]
        rw [abs_sub_comm (Real.exp (α * kernelK k₀ r p.1 p.2))]
    exact (le_abs_self _).trans <| abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall hpoint))

/-- The time slices are Cauchy in mean-square local Sobolev norm above the chaos threshold. -/
theorem sepDist_cauchy (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ)
    (hs : β ^ 2 * tensorC σS2 σΩ2 / 2 < s) :
    Tendsto (fun u : ℝ≥0 × ℝ≥0 => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
      funPairing (testMatrix (testSmul χ Φ)) (E' u.1 ω) -
        funPairing (testMatrix (testSmul χ Φ)) (E' u.2 ω)) ^ 2 ∂P)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨r, hr, htop⟩ := exists_between (lt_min hs (by linarith only [hα] :
    β ^ 2 * tensorC σS2 σΩ2 / 2 < (d : ℝ) / 2))
  have hrs := htop.trans_le (min_le_left s ((d : ℝ) / 2))
  have hrd := htop.trans_le (min_le_right s ((d : ℝ) / 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (sepDist_cauchy_below_half_dimension hd hS hΩ hne hk₀ hk₀1 hE' χ r hr
      (by linarith only [hrd])) (fun _ => zero_le)
  intro u
  exact lintegral_mono fun ω => pow_le_pow_left' (sobolevNegNorm_mono hrs.le _) 2

end MatrixChaos.Separable
