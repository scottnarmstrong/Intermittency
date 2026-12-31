module

public import SpontaneousStochasticity.Compare.WeakSpatialDerivative
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Transfer of the stationary weak limit to each spatial test -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Grad MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_test_window {ψ : Vec d → ℝ} (hc : HasCompactSupport ψ) (i : Fin d) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∉ Metric.closedBall (0 : Vec d) r,
      ψ x = 0 ∧ euclideanCoordDeriv i ψ x = 0 ∧
        ∀ δ : ℝ, |δ| ≤ 1 → ψ (euclideanCoordShift (-δ) i x) = 0 := by
  obtain ⟨R, hR, hsub⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 (0 : Vec d)
  let r := R + ‖basisVec i‖
  refine ⟨r, add_pos_of_pos_of_nonneg hR (norm_nonneg _), fun x hx => ?_⟩
  have hxR : x ∉ tsupport ψ := fun h =>
    hx (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (norm_nonneg _)) (hsub h))
  refine ⟨Function.notMem_support.mp (fun h => hxR (subset_tsupport _ h)), ?_, ?_⟩
  · change fderiv ℝ ψ x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hxR]
    rfl
  · intro δ hδ
    apply Function.notMem_support.mp
    intro hs
    have hu := hsub (subset_tsupport _ hs)
    have hu' : ‖x + (-δ) • basisVec i‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, euclideanCoordShift] using hu
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ R + ‖basisVec i‖
    have h : ‖(-δ) • basisVec i‖ ≤ ‖basisVec i‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) hδ
    calc
      ‖x‖ = ‖(x + (-δ) • basisVec i) - (-δ) • basisVec i‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + (-δ) • basisVec i‖ + ‖(-δ) • basisVec i‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hu' h

private theorem comparison_integrable_mul_supported {W : Set (Vec d)} (hW : MeasurableSet W)
    {f u : Vec d → ℝ} (hf : IntegrableOn f W) (hu : Measurable u)
    {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C) (hs : ∀ x ∉ W, u x = 0) :
    Integrable (fun x => f x * u x) := by
  rw [← integrable_indicator_iff hW] at hf
  have he : (fun x => f x * u x) = fun x => (W.indicator f) x * u x := by
    funext x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx]
    · rw [hs x hx, mul_zero, mul_zero]
  rw [he]
  exact hf.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hC)

private theorem comparison_weak_test_integrable {η : Measure (Vec d)} [IsProbabilityMeasure η]
    (hP : ShellLaw d gamma cstar P) (F : Lp ℝ 2 P.toMeasure)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ j, ‖g j‖ ≤ B)
    {u : Vec d → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, ‖u x‖ ≤ D) :
    Integrable (fun q : ShellSequence d × Vec d => g q.1 * (shellRealization (⇑F) q.1 q.2 * u q.2))
      (P.toMeasure.prod η) := by
  have hF := memLp_shellRealization (Lp.memLp F) hP η
  have hFi := hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have he := hFi.mul_bdd (hu.comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun q : ShellSequence d × Vec d => hD q.2)
  exact he.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun q : ShellSequence d × Vec d => hB q.1)

private theorem comparison_weak_test_convergence (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (F : Lp ℝ 2 P.toMeasure) (i : Fin d) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ j, ‖g j‖ ≤ B)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, δ n ≠ 0) :
    Tendsto (fun n => ∫ q : ShellSequence d × Vec d,
      g q.1 * (shellRealization (⇑F) q.1 q.2 * euclideanBackwardDifferenceQuotient (δ n) i ψ q.2)
        ∂(P.toMeasure.prod η))
      atTop (𝓝 (∫ q : ShellSequence d × Vec d,
        g q.1 * (shellRealization (⇑F) q.1 q.2 * euclideanCoordDeriv i ψ q.2) ∂(P.toMeasure.prod η))) := by
  obtain ⟨D, hD, htest⟩ := comparison_backward_test_uniform_bound i hψ hc
  have hF := memLp_shellRealization (Lp.memLp F) hP η
  have hFi := hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine tendsto_integral_of_dominated_convergence
    (fun q : ShellSequence d × Vec d => B * (‖shellRealization (⇑F) q.1 q.2‖ * D)) ?_ ?_ ?_ ?_
  · intro n
    exact (comparison_weak_test_integrable hP F hg hB
      (contDiff_euclideanBackwardDifferenceQuotient hψ (δ n) i).continuous.measurable
      (fun x => by simpa only [Real.norm_eq_abs] using htest (δ n) x)).aestronglyMeasurable
  · exact (hFi.norm.mul_const D).const_mul B
  · intro n
    exact Eventually.of_forall fun q => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (hB _) (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using htest (δ n) q.2) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hB q.1))
  · exact Eventually.of_forall fun q =>
      (tendsto_comparison_backward_test i (hψ.differentiable (by simp)) q.2 hδ hδ₀).const_mul _
        |>.const_mul _

private theorem comparison_weak_test_fubini {η : Measure (Vec d)} [IsProbabilityMeasure η]
    (hP : ShellLaw d gamma cstar P) (F : Lp ℝ 2 P.toMeasure)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ j, ‖g j‖ ≤ B)
    {u : Vec d → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, ‖u x‖ ≤ D) :
    (∫ q : ShellSequence d × Vec d,
      (g q.1 * u q.2) * shellRealization (⇑F) q.1 q.2 ∂(P.toMeasure.prod η)) =
      ∫ j, g j * (∫ x, shellRealization (⇑F) j x * u x ∂η) ∂P.toMeasure := by
  calc
    _ = ∫ q : ShellSequence d × Vec d,
      g q.1 * (shellRealization (⇑F) q.1 q.2 * u q.2) ∂(P.toMeasure.prod η) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by ring
    _ = _ := by
      rw [integral_prod _ (comparison_weak_test_integrable hP F hg hB hu hD)]
      simp_rw [integral_const_mul]

/-- Every weak stationary L² limit of the coordinate difference quotients
satisfies the distributional identity for each fixed smooth spatial test. -/
theorem ae_comparison_weak_derivative_fixed_test (hP : ShellLaw d gamma cstar P)
    (F z : Lp ℝ 2 P.toMeasure) (i : Fin d) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, δ n ≠ 0) (hδ₁ : ∀ n, |δ n| ≤ 1)
    (hweak : ∀ L : Lp ℝ 2 P.toMeasure →L[ℝ] ℝ,
      Tendsto (fun n => L (comparisonDifferenceQuotient hP (δ n • basisVec i) (δ n) F))
        atTop (𝓝 (L z)))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ∀ᵐ j ∂P.toMeasure, (∫ x, shellRealization (⇑F) j x * euclideanCoordDeriv i ψ x) =
      -(∫ x, shellRealization (⇑z) j x * ψ x) := by
  obtain ⟨r, hr, hW⟩ := comparison_test_window hc i
  let W := Metric.closedBall (0 : Vec d) r
  let μ : Measure (Vec d) := volume.restrict W
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Vec d) r).measure_lt_top.ne
  let ν : FiniteMeasure (Vec d) := ⟨μ, inferInstance⟩
  let η := ν.normalize.toMeasure
  have hn : ν ≠ 0 := by
    intro hn
    have hz : μ Set.univ = 0 := by
      change ν.toMeasure Set.univ = 0
      rw [hn]
      rfl
    rw [Measure.restrict_apply_univ] at hz
    exact (Metric.measure_closedBall_pos volume (0 : Vec d) hr).ne' hz
  have hint (u : Vec d → ℝ) : (∫ x, u x ∂η) = (ν.mass : ℝ)⁻¹ * ∫ x in W, u x := by
    change (∫ x, u x ∂ν.normalize.toMeasure) = _
    rw [ν.toMeasure_normalize_eq_of_nonzero hn, integral_smul_nnreal_measure]
    rfl
  have hmass : (ν.mass : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast ν.mass_nonzero_iff.mpr hn)
  obtain ⟨Cψ, hCψ⟩ := hc.exists_bound_iteratedFDeriv hψ 0
  have hψb (x : Vec d) : ‖ψ x‖ ≤ Cψ := by
    simpa only [norm_iteratedFDeriv_zero] using hCψ.2 0 le_rfl x
  obtain ⟨Cd, hCd⟩ := hc.exists_bound_iteratedFDeriv hψ 1
  let D := Cd * ‖basisVec i‖
  have hdvb (x : Vec d) : ‖euclideanCoordDeriv i ψ x‖ ≤ D := by
    change ‖fderiv ℝ ψ x (basisVec i)‖ ≤ _
    exact ((fderiv ℝ ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_iteratedFDeriv_one] using hCd.2 1 le_rfl x) (norm_nonneg _))
  have hdvm : Measurable (euclideanCoordDeriv i ψ) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  let A (j : ShellSequence d) := ∫ x, shellRealization (⇑F) j x * euclideanCoordDeriv i ψ x ∂η
  let B (j : ShellSequence d) := ∫ x, shellRealization (⇑z) j x * ψ x ∂η
  have hiA : Integrable A P.toMeasure := by
    simpa only [A, one_mul] using
      (comparison_weak_test_integrable (η := η) hP F (g := fun _ => 1)
        measurable_const (fun _ => le_rfl) hdvm hdvb).integral_prod_left
  have hiB : Integrable B P.toMeasure := by
    simpa only [B, one_mul] using
      (comparison_weak_test_integrable (η := η) hP z (g := fun _ => 1)
        measurable_const (fun _ => le_rfl) hψ.continuous.measurable hψb).integral_prod_left
  have hlocal := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable
    (Lp.memLp F) μ
  have hevery {g : ShellSequence d → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ j, ‖g j‖ ≤ M) :
      (∫ j, g j * B j ∂P.toMeasure) = -(∫ j, g j * A j ∂P.toMeasure) := by
    have htest : MemLp (fun q : ShellSequence d × Vec d => g q.1 * ψ q.2) 2 (P.toMeasure.prod η) := by
      apply MemLp.of_bound ((hg.comp measurable_fst).mul
        (hψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (M * Cψ)
      exact Eventually.of_forall fun q => by
        change ‖g q.1 * ψ q.2‖ ≤ M * Cψ
        rw [norm_mul]
        exact mul_le_mul (hM q.1) (hψb q.2) (norm_nonneg _) ((norm_nonneg _).trans (hM q.1))
    have hleft := comparison_spatial_test_weak_tendsto hP η _ z hweak htest
    have hright := comparison_weak_test_convergence hP η F i hψ hc hg hM hδ hδ₀
    rw [comparison_weak_test_fubini (η := η) hP z hg hM hψ.continuous.measurable hψb] at hleft
    have hright' : Tendsto (fun n => -(∫ q : ShellSequence d × Vec d,
        g q.1 * (shellRealization (⇑F) q.1 q.2 *
          euclideanBackwardDifferenceQuotient (δ n) i ψ q.2) ∂(P.toMeasure.prod η)))
      atTop (𝓝 (-(∫ j, g j * A j ∂P.toMeasure))) := by
      have hh := comparison_weak_test_fubini (η := η) hP F hg hM hdvm hdvb
      have hI : (∫ q : ShellSequence d × Vec d,
          g q.1 * (shellRealization (⇑F) q.1 q.2 * euclideanCoordDeriv i ψ q.2)
            ∂(P.toMeasure.prod η)) = ∫ j, g j * A j ∂P.toMeasure := by
        rw [← hh]
        exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      rw [hI] at hright
      exact hright.neg
    apply tendsto_nhds_unique hleft
    refine hright'.congr' (Eventually.of_forall fun n => ?_)
    let V := comparisonDifferenceQuotient hP (δ n • basisVec i) (δ n) F
    obtain ⟨E, _, hE⟩ := comparison_backward_test_uniform_bound i hψ hc
    let ψn := euclideanBackwardDifferenceQuotient (δ n) i ψ
    have hψn : Measurable ψn :=
      (contDiff_euclideanBackwardDifferenceQuotient hψ (δ n) i).continuous.measurable
    have hψnb (x : Vec d) : ‖ψn x‖ ≤ E := by simpa only [Real.norm_eq_abs] using hE (δ n) x
    have hb (j : ShellSequence d) (hj : MemLp (shellRealization (⇑F) j) 2 μ) :
        (∫ x, euclideanForwardDifferenceQuotient (δ n) i (shellRealization (⇑F) j) x *
          ψ x ∂η) = -(∫ x, shellRealization (⇑F) j x * ψn x ∂η) := by
      let f := shellRealization (⇑F) j
      have hf : IntegrableOn f W := hj.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hs₁ (x : Vec d) (hx : x ∉ W) : ψ x = 0 := (hW x hx).1
      have hs₂ (x : Vec d) (hx : x ∉ W) : ψ (euclideanCoordShift (-δ n) i x) = 0 :=
        (hW x hx).2.2 _ (hδ₁ n)
      have hi₁ := comparison_integrable_mul_supported Metric.isClosed_closedBall.measurableSet hf
        hψ.continuous.measurable hψb hs₁
      have hi₂ := comparison_integrable_mul_supported Metric.isClosed_closedBall.measurableSet hf
        (contDiff_comp_euclideanCoordShift hψ (-δ n) i).continuous.measurable
        (fun x => hψb _) hs₂
      rw [hint, hint, ← mul_neg]
      congr 1
      have he₁ : (∫ x in W, euclideanForwardDifferenceQuotient (δ n) i f x * ψ x) =
          ∫ x, euclideanForwardDifferenceQuotient (δ n) i f x * ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs₁ x hx, mul_zero]
      have he₂ : (∫ x in W, f x * ψn x) = ∫ x, f x * ψn x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp only [ψn, euclideanBackwardDifferenceQuotient_apply, hs₁ x hx, hs₂ x hx,
            sub_zero, zero_div, mul_zero]
      rw [he₁, he₂]
      exact comparison_integral_difference_summation_by_parts i (δ n) f ψ hi₁ hi₂
    have hL := comparison_weak_test_fubini (η := η) hP V hg hM hψ.continuous.measurable hψb
    have hR := comparison_weak_test_fubini (η := η) hP F hg hM hψn hψnb
    have hmul : (∫ q : ShellSequence d × Vec d,
        g q.1 * (shellRealization (⇑F) q.1 q.2 * ψn q.2) ∂(P.toMeasure.prod η)) =
        ∫ q : ShellSequence d × Vec d, (g q.1 * ψn q.2) *
          shellRealization (⇑F) q.1 q.2 ∂(P.toMeasure.prod η) :=
      integral_congr_ae (Eventually.of_forall fun q => by ring)
    change -(∫ q : ShellSequence d × Vec d,
      g q.1 * (shellRealization (⇑F) q.1 q.2 * ψn q.2) ∂(P.toMeasure.prod η)) =
      ∫ q : ShellSequence d × Vec d, g q.1 * ψ q.2 * shellRealization (⇑V) q.1 q.2
        ∂(P.toMeasure.prod η)
    rw [hmul, hR, hL, ← integral_neg]
    apply integral_congr_ae
    have hdq : Function.uncurry (shellRealization (⇑V)) =ᵐ[P.toMeasure.prod η]
        Function.uncurry (fun j => euclideanForwardDifferenceQuotient (δ n) i (shellRealization (⇑F) j)) :=
      ae_comparison_realization_difference hP η F i (δ n)
    filter_upwards [hlocal, Measure.ae_ae_eq_of_ae_eq_uncurry hdq] with j hj hq
    have he : (∫ x, shellRealization (⇑V) j x * ψ x ∂η) =
        ∫ x, euclideanForwardDifferenceQuotient (δ n) i (shellRealization (⇑F) j) x * ψ x ∂η :=
      integral_congr_ae (hq.mono fun x hx => congrArg (fun v => v * ψ x) hx)
    rw [he, hb j hj, mul_neg]
  have heq : A =ᵐ[P.toMeasure] fun j => -B j := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq A _ hiA hiB.neg
    intro S hS _
    let g : ShellSequence d → ℝ := S.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hS
    have hM (j : ShellSequence d) : ‖g j‖ ≤ 1 := by
      by_cases hj : j ∈ S <;> simp [g, hj]
    have h := hevery hg hM
    have hind (u : ShellSequence d → ℝ) (j : ShellSequence d) :
        g j * u j = S.indicator u j := by
      by_cases hj : j ∈ S <;> simp [g, hj]
    change (∫ j in S, A j ∂P.toMeasure) = ∫ j in S, -B j ∂P.toMeasure
    rw [integral_neg]
    simp_rw [hind, integral_indicator hS] at h
    linarith
  filter_upwards [heq] with j hj
  change (∫ x, shellRealization (⇑F) j x * euclideanCoordDeriv i ψ x ∂η) =
    -(∫ x, shellRealization (⇑z) j x * ψ x ∂η) at hj
  rw [hint, hint, ← mul_neg] at hj
  have hj' := mul_left_cancel₀ hmass hj
  have hA := setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) (μ := volume)
    (f := fun x => shellRealization (⇑F) j x * euclideanCoordDeriv i ψ x) fun x hx => by
      rw [(hW x hx).2.1, mul_zero]
  have hB := setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) (μ := volume)
    (f := fun x => shellRealization (⇑z) j x * ψ x) fun x hx => by rw [(hW x hx).1, mul_zero]
  rwa [hA, hB] at hj'

end SpontaneousStochasticity.Compare
