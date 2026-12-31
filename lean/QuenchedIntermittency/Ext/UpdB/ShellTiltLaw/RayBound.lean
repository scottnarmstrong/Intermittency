module

public import AnomalousScaling.Prelim.Shell.Solution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Pointwise bounds of functions with zero trace along rays

Step D4 of `sections/13-bshells.tex`. If the gradient of `v ∈ H¹₀(U)` is at most `h` and the integral
of `h` along a coordinate ray from `x`, the ray depending on `x`, is at most `g x`, then `|v| ≤ g`
almost everywhere: the smooth approximations of `v` vanish at the ends of the rays. This replaces the
duality argument with odd reflections of the source.
-/

public section

open MeasureTheory Homogenization Filter Topology Set
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} {U : Set (Vec d)}

/-- The value of a test function is at most the integral of its derivative along a ray. -/
private theorem enorm_le_ray {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (x e : Vec d) (he : e ≠ 0) :
    ‖φ x‖ₑ ≤ ∫⁻ t in Iic (0 : ℝ), ‖fderiv ℝ φ (x + t • e) e‖ₑ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ φ (x + t • e)) (fderiv ℝ φ (x + t • e) e) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
  have hcd : ContDiff ℝ 1 fun t : ℝ ↦ φ (x + t • e) :=
    (hφ.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hcs : HasCompactSupport fun t : ℝ ↦ φ (x + t • e) :=
    hc.comp_isClosedEmbedding ((Homeomorph.addLeft x).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left he))
  have h := hcs.enorm_le_lintegral_Ici_deriv hcd 0
  simpa only [zero_smul, add_zero, (hd _).deriv] using h

/-- On a finite measure space convergence in `L²` gives convergence in `L¹`. -/
private theorem tendsto_lintegral_enorm_of_eLpNorm_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hc : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 := ENNReal.Tendsto.mul_const h (.inr hc)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← eLpNorm_one_eq_lintegral_enorm (hf n)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hf n)

/-- **The ray bound.** Let `v ∈ H¹₀(U)`, `U` open and bounded, with `|∂ᵢ v| ≤ h` almost everywhere,
and let `U` be the set of points `x` with a coordinate ray on which `h` has integral at most `g x`.
Then `|v| ≤ g` almost everywhere in `U`. -/
theorem ae_abs_le_of_ray (hU : IsOpen U) (hUb : Bornology.IsBounded U) (v : H10Function U)
    {h g : Vec d → ℝ} (hh : Measurable h) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hv : ∀ i, ∀ᵐ x ∂volume.restrict U, |v.grad x i| ≤ h x)
    (hray : ∀ x ∈ U, ∃ (i : Fin d) (s : SignType), s ≠ 0 ∧
      ∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal (h (x + t • ((s : ℝ) • basisVec i))) ≤
        ENNReal.ofReal (g x)) :
    ∀ᵐ x ∂volume.restrict U, |v.toFun x| ≤ g x := by
  classical
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 < T ∧ ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ T := by
    obtain ⟨T, hT⟩ := hUb.exists_norm_le
    exact ⟨2 * |T| + 1, by positivity, fun x hx y hy ↦ (norm_sub_le _ _).trans (by
      linarith only [hT x hx, hT y hy, le_abs_self T])⟩
  let q (n : ℕ) (i : Fin d) (y : Vec d) : ℝ≥0∞ :=
    ‖fderiv ℝ (v.approx n) y (basisVec i)‖ₑ - ENNReal.ofReal (h y)
  have hdc (n : ℕ) (i : Fin d) : Continuous fun y ↦ fderiv ℝ (v.approx n) y (basisVec i) :=
    ((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hqm (n : ℕ) (i : Fin d) : Measurable (q n i) :=
    (hdc n i).measurable.enorm.sub hh.ennreal_ofReal
  have hq0 (n : ℕ) (i : Fin d) (y : Vec d) (hy : y ∉ U) : q n i y = 0 := by
    have h1 : fderiv ℝ (v.approx n) y = 0 := by
      by_contra h2
      exact hy (v.approx_support_subset n (support_fderiv_subset ℝ h2))
    simp [q, h1]
  let N (n : ℕ) (i : Fin d) : ℝ≥0∞ :=
    ∫⁻ y in U, ‖fderiv ℝ (v.approx n) y (basisVec i) - v.grad y i‖ₑ
  have hqN (n : ℕ) (i : Fin d) : ∫⁻ y, q n i y ≤ N n i := by
    rw [← setLIntegral_eq_of_support_subset (s := U) fun y hy ↦ by_contra fun h ↦ hy (hq0 n i y h)]
    refine lintegral_mono_ae ((hv i).mono fun y hy ↦ tsub_le_iff_left.2 ?_)
    refine le_trans ?_ (add_le_add_left (show ‖v.grad y i‖ₑ ≤ ENNReal.ofReal (h y) by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hy) _)
    simpa using enorm_add_le (v.grad y i) (fderiv ℝ (v.approx n) y (basisVec i) - v.grad y i)
  have hN (i : Fin d) : Tendsto (fun n ↦ N n i) atTop (𝓝 0) := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    exact tendsto_lintegral_enorm_of_eLpNorm_two (μ := volume.restrict U) (fun n ↦
      ((hdc n i).aestronglyMeasurable.sub (v.gradMemL2 i).aestronglyMeasurable))
      (v.tendsto_approx_grad i)
  have hN' : Tendsto (fun n ↦ ∫⁻ y in U, ‖v.approx n y - v.toFun y‖ₑ) atTop (𝓝 0) := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    exact tendsto_lintegral_enorm_of_eLpNorm_two (μ := volume.restrict U) (fun n ↦
      ((v.approx_smooth n).continuous.aestronglyMeasurable (μ := volume.restrict U)).sub
        v.memL2.aestronglyMeasurable)
      v.tendsto_approx
  let I (n : ℕ) (x : Vec d) : ℝ≥0∞ := ∑ i : Fin d, ∑ s : SignType,
    ∫⁻ t in Icc (-T) 0, q n i (x + t • ((s : ℝ) • basisVec i))
  have hI (n : ℕ) : ∫⁻ x in U, I n x ≤ ∑ i : Fin d, ∑ _s : SignType, ENNReal.ofReal T * N n i := by
    have hm (i : Fin d) (s : SignType) : Measurable fun p : Vec d × ℝ ↦
        q n i (p.1 + p.2 • ((s : ℝ) • basisVec i)) :=
      (hqm n i).comp (measurable_fst.add (measurable_snd.smul_const _))
    simp only [I]
    rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_fun_sum _ fun s _ ↦
      (hm i s).lintegral_prod_right']
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [lintegral_finsetSum _ fun s _ ↦ (hm i s).lintegral_prod_right']
    refine Finset.sum_le_sum fun s _ ↦ (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_lintegral_swap (hm i s).aemeasurable]
    simp only [lintegral_add_right_eq_self (q n i)]
    rw [setLIntegral_const, Real.volume_Icc, zero_sub, neg_neg, mul_comm]
    exact mul_le_mul_right (hqN n i) _
  have hpt (n : ℕ) : ∀ x ∈ U, ‖v.toFun x‖ₑ - ENNReal.ofReal (g x) ≤
      ‖v.approx n x - v.toFun x‖ₑ + I n x := by
    intro x hx
    obtain ⟨i, s, hs, hi⟩ := hray x hx
    have hb : ‖(basisVec i : Vec d)‖ = 1 := by
      rw [basisVec]; exact (Pi.norm_single (G := fun _ : Fin d ↦ ℝ) (i := i) 1).trans norm_one
    have hs1 : |(s : ℝ)| = 1 := by cases s <;> simp_all
    set e : Vec d := (s : ℝ) • basisVec i with he
    have he1 : ‖e‖ = 1 := by rw [he, norm_smul, hb, mul_one, Real.norm_eq_abs, hs1]
    have h1 := enorm_le_ray (v.approx_smooth n) (v.approx_hasCompactSupport n) x e
      (norm_ne_zero_iff.1 (he1 ▸ one_ne_zero))
    have h2 (t : ℝ) : ‖fderiv ℝ (v.approx n) (x + t • e) e‖ₑ ≤
        ENNReal.ofReal (h (x + t • e)) + q n i (x + t • e) := by
      refine le_trans (le_of_eq ?_) le_add_tsub
      rw [he, map_smul, ← he, enorm_smul, Real.enorm_eq_ofReal_abs, hs1, ENNReal.ofReal_one,
        one_mul]
    have h3 : ∫⁻ t in Iic (0 : ℝ), q n i (x + t • e) ≤ I n x := by
      have h4 : ∫⁻ t in Iic (0 : ℝ), q n i (x + t • e) ≤ ∫⁻ t in Icc (-T) 0, q n i (x + t • e) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Icc (-T) 0
        · rw [indicator_of_mem ht, indicator_of_mem (mem_Iic.2 ht.2)]
        · by_cases ht0 : t ∈ Iic (0 : ℝ)
          · rw [indicator_of_mem ht0, hq0 n i _ fun h5 ↦ ht ⟨?_, ht0⟩]
            · exact zero_le
            · have h6 := hT x hx _ h5
              rw [add_sub_cancel_left, norm_smul, he1, mul_one] at h6
              exact neg_le_of_abs_le h6
          · rw [indicator_of_notMem ht0]
            exact zero_le
      refine h4.trans ((Finset.single_le_sum (f := fun s : SignType ↦
        ∫⁻ t in Icc (-T) 0, q n i (x + t • ((s : ℝ) • basisVec i)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ s)).trans ?_)
      exact Finset.single_le_sum (f := fun i : Fin d ↦ ∑ s : SignType,
        ∫⁻ t in Icc (-T) 0, q n i (x + t • ((s : ℝ) • basisVec i)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have hq : Measurable fun t : ℝ ↦ q n i (x + t • e) :=
      (hqm n i).comp (measurable_const.add (measurable_id.smul_const e))
    have h5 : ‖v.approx n x‖ₑ ≤ ENNReal.ofReal (g x) + I n x :=
      (h1.trans (lintegral_mono h2)).trans
        ((lintegral_add_right _ hq).trans_le (add_le_add hi h3))
    rw [tsub_le_iff_right]
    calc ‖v.toFun x‖ₑ ≤ ‖v.approx n x - v.toFun x‖ₑ + ‖v.approx n x‖ₑ := by
          rw [← enorm_neg (v.approx n x - v.toFun x), neg_sub]
          simpa using enorm_add_le (v.toFun x - v.approx n x) (v.approx n x)
      _ ≤ _ := by rw [add_assoc, add_comm (I n x)]; exact add_le_add_right h5 _
  have hzero : ∫⁻ x in U, (‖v.toFun x‖ₑ - ENNReal.ofReal (g x)) = 0 := by
    refine le_antisymm (ge_of_tendsto' (f := fun n ↦ (∫⁻ y in U, ‖v.approx n y - v.toFun y‖ₑ) +
      ∑ i : Fin d, ∑ _s : SignType, ENNReal.ofReal T * N n i) (x := atTop) ?_ fun n ↦ ?_) zero_le
    · have h1 : Tendsto (fun n ↦ ∑ i : Fin d, ∑ _s : SignType, ENNReal.ofReal T * N n i) atTop
          (𝓝 (∑ _i : Fin d, ∑ _s : SignType, ENNReal.ofReal T * 0)) :=
        tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun s _ ↦
          ENNReal.Tendsto.const_mul (hN i) (.inr ENNReal.ofReal_ne_top)
      simpa using hN'.add h1
    · refine (setLIntegral_mono' hU.measurableSet (hpt n)).trans ?_
      have h1 : AEMeasurable (fun x ↦ ‖v.approx n x - v.toFun x‖ₑ) (volume.restrict U) :=
        ((v.approx_smooth n).continuous.aestronglyMeasurable.sub v.memL2.aestronglyMeasurable).enorm
      rw [lintegral_add_left' h1]
      exact add_le_add_right (hI n) _
  have hae := (lintegral_eq_zero_iff' (v.memL2.aestronglyMeasurable.enorm.sub
    hg.ennreal_ofReal.aemeasurable)).1 hzero
  filter_upwards [hae] with x hx
  have h1 : ‖v.toFun x‖ₑ ≤ ENNReal.ofReal (g x) := tsub_eq_zero_iff_le.1 hx
  rw [Real.enorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (hg0 x)).1 h1

end QuenchedIntermittency.ShellTiltLaw
