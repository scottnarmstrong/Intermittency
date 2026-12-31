module

public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.KernelEst.Integrability
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Triadic.Mart.Pair
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! # A kernel for the [CRV13] setting

Data as in `IsCRVData` (`sections/01-statements.tex:495`), taken from the separable chaos: for a
radial kernel `k₀` satisfying (K2) with `κ₀ = 1`, take `L = e⁻¹`,
`K_ε(z) = g_* K_{log(1/ε)}(z, 0)` and `K(z) = g_* ∫_0^∞ k₀(e^s z) ds`, the latter written through
the explicit continuous remainder `∫_{|z| ∧ 1}^1 (k₀(u e) - 1) / u du` of the logarithm. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The autocorrelation of a radial function is radial. -/
private theorem crv_kernel_radial (h : SatisfiesK2 k₀ 1 φ) (hr : IsRadial φ)
    {y z : EuclideanSpace ℝ (Fin d)} (hyz : ‖y‖ = ‖z‖) : k₀ y = k₀ z := by
  obtain ⟨-, -, -, -, -, -, hk⟩ := h
  let R := (ℝ ∙ (y - z))ᗮ.reflection
  have hR : R y = z := Submodule.reflection_sub hyz
  have hφ (w : EuclideanSpace ℝ (Fin d)) : φ (R w) = φ w := hr _ _ (R.norm_map w)
  have hmp : MeasurePreserving R := R.measurePreserving
  rw [hk, hk, ← hR, ← hmp.integral_comp R.toHomeomorph.measurableEmbedding
    (fun w => φ w * φ (w - R y))]
  simp only [← map_sub, hφ]

/-- `K_t(z, 0) ≤ log₊(1/|z|)`, uniformly in `t`. -/
private theorem crv_kernelK_le (h : SatisfiesK2 k₀ 1 φ) (t : ℝ≥0)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    kernelK k₀ t z 0 ≤ max (Real.log (1 / ‖z‖)) 0 := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  let r : ℝ≥0 := (max (Real.log (1 / ‖z‖)) 0).toNNReal
  have hr : (r : ℝ) = max (Real.log (1 / ‖z‖)) 0 := Real.coe_toNNReal _ (le_max_right _ _)
  rw [← hr]
  rcases le_total t r with htr | hrt
  · exact (Separable.kernelK_mem_Icc_of_satisfiesK2 h t z 0).2.trans
      (by simpa using htr)
  · rw [Separable.kernelK_eq_of_satisfiesK2 h hrt]
    · simpa using (Separable.kernelK_mem_Icc_of_satisfiesK2 h r z 0).2
    · rw [sub_zero, ← Real.le_log_iff_exp_le hz', hr, one_div, Real.log_inv]
      exact neg_le.1 (le_max_left _ _)

/-- `log₊(1/|x - y|)` is integrable on products of compact sets. -/
private theorem crv_integrableOn_log (hd : 2 ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      max (Real.log (1 / ‖p.1 - p.2‖)) 0) (S ×ˢ S) (volume.prod volume) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  let B := closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)
  have hB : (interior B).Nonempty :=
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self (lt_max_of_lt_right one_pos))⟩
  have hi := (Separable.integrable_norm_sub_rpow_neg_iff (d := d) (by omega)
    (isCompact_closedBall _ _) hB (1 / 2)).2
    (by have : (2 : ℝ) ≤ d := mod_cast hd
        linarith)
  have hSB : S ⊆ B := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine Integrable.mono' ((hi.mono_set (prod_mono hSB hSB)).const_mul 2)
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  have h := Real.log_le_rpow_div (x := 1 / ‖p.1 - p.2‖) (by positivity) (ε := 1 / 2) (by norm_num)
  rw [one_div ‖p.1 - p.2‖, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
    div_div_eq_mul_div, div_one, mul_comm] at h
  rwa [one_div ‖p.1 - p.2‖]

/-- `(x, y) ↦ k₀(a (x - y))` pairs nonnegatively with `f ⊗ f`. -/
private theorem crv_pairing_nonneg (h : SatisfiesK2 k₀ 1 φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (a : ℝ) :
    0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      k₀ (a • (p.1 - p.2)) * f p.1 * f p.2 ∂(volume.prod volume) := by
  have hk (x y : EuclideanSpace ℝ (Fin d)) :
      k₀ (a • (x - y)) = ∫ w, φ (w - a • x) * φ (w - a • y) := by
    rw [smul_sub, Kernel.k2_apply_sub h, one_mul]
  obtain ⟨-, hφ, hφc, -⟩ := h
  have hφ' := hφ.continuous
  let G (w x : EuclideanSpace ℝ (Fin d)) := φ (w - a • x) * f x
  let F (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    G q.2 q.1.1 * G q.2 q.1.2
  have hF : Integrable F ((volume.prod volume).prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (((hfc.isCompact.prod hfc.isCompact)).prod
      ((hφc.isCompact.prod (hfc.isCompact.image (continuous_const_smul a))).image
        continuous_add)) fun q hq => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have hx := subset_tsupport f (right_ne_zero_of_mul h1)
    have hy := subset_tsupport f (right_ne_zero_of_mul h2)
    exact hq ⟨⟨hx, hy⟩, (q.2 - a • q.1.1, a • q.1.1),
      ⟨subset_tsupport φ (left_ne_zero_of_mul h1), q.1.1, hx, rfl⟩, sub_add_cancel _ _⟩
  have heq (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      k₀ (a • (p.1 - p.2)) * f p.1 * f p.2 = ∫ w, F (p, w) := by
    rw [hk, mul_assoc, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w => by simp only [F, G]; ring)
  simp only [heq]
  rw [integral_integral_swap (f := fun p w => F (p, w)) hF]
  refine integral_nonneg fun w => ?_
  simp only [F, Pi.zero_apply]
  rw [integral_prod_mul (G w) (G w)]
  exact mul_self_nonneg _

/-- The truncated kernel `K_t(·, 0)` is of positive type. -/
private theorem crv_kernelK_pairing_nonneg (h : SatisfiesK2 k₀ 1 φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (t : ℝ≥0) :
    0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      kernelK k₀ t (p.1 - p.2) 0 * f p.1 * f p.2 ∂(volume.prod volume) := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  let F (s : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    k₀ (Real.exp s • (p.1 - p.2)) * f p.1 * f p.2
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.prod volume)) := by
    have hff : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        |f p.1| * |f p.2|) (volume.prod volume) :=
      (hf.integrable_of_hasCompactSupport hfc).abs.mul_prod
        (hf.integrable_of_hasCompactSupport hfc).abs
    refine Integrable.mono' (hff.comp_snd _)
      (by unfold F; fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
      (.of_forall fun q => ?_)
    have h1 : |k₀ (Real.exp q.1 • (q.2.1 - q.2.2))| ≤ 1 := by
      rw [abs_of_nonneg (Kernel.k2_nonneg h _)]
      have := Triadic.abs_kernel_le_at_zero (Kernel.k2_isPosDefKernel h)
        (Real.exp q.1 • (q.2.1 - q.2.2))
      rw [Kernel.k2_apply_zero h] at this
      exact (le_abs_self _).trans this
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) h1
  have heq (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      kernelK k₀ t (p.1 - p.2) 0 * f p.1 * f p.2 = ∫ s in Ioc (0 : ℝ) t, F s p := by
    rw [kernelK, intervalIntegral.integral_of_le t.coe_nonneg, mul_assoc, ← integral_mul_const]
    simp only [sub_zero, F, mul_assoc]
  simp only [heq]
  rw [← integral_integral_swap (f := F) hF]
  exact integral_nonneg fun s => crv_pairing_nonneg h hf hfc _

/-- A radial (K2) kernel with `κ₀ = 1` gives data as in `IsCRVData`, with `L = e⁻¹` and cut-off
kernels `K_ε = g_* K_{log(1/ε)}(·, 0)`. -/
theorem exists_isCRVData_kernelK (hd : 2 ≤ d) (h : SatisfiesK2 k₀ 1 φ) (hr : IsRadial φ)
    {gstar : ℝ} (hg : 0 < gstar) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ,
      IsCRVData (1 / ((d : ℝ) - 1)) gstar (Real.exp (-1)) K
        (fun ε z => gstar * kernelK k₀ (-Real.log ε).toNNReal z 0) := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero h
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let κ (u : ℝ) : ℝ := k₀ (u • e)
  have hκ : Continuous κ := hk.comp (by fun_prop)
  have hrad (a : ℝ) (ha : 0 ≤ a) (z : EuclideanSpace ℝ (Fin d)) : k₀ (a • z) = κ (a * ‖z‖) :=
    crv_kernel_radial h hr (by
      rw [norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg (mul_nonneg ha (norm_nonneg _))])
  have hκ1 (u : ℝ) (hu : 1 ≤ u) : κ u = 0 :=
    Kernel.k2_eq_zero h (by rwa [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)])
  -- the integrand of the remainder is bounded, as `k₀` is Lipschitz
  obtain ⟨C, hC0, hC⟩ := Kernel.k2_exists_abs_sub_le h
  let w (u : ℝ) : ℝ := (κ u - 1) / u
  have hw (u : ℝ) : ‖w u‖ ≤ C := by
    rcases eq_or_ne u 0 with rfl | hu
    · simpa [w] using hC0
    have h1 := hC (u • e) 0
    rw [hk0, sub_zero, norm_smul, he, mul_one] at h1
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hu)]
    exact h1
  have hwi (a b : ℝ) : IntervalIntegrable w volume a b :=
    (intervalIntegrable_const (c := C)).mono_fun'
      ((hκ.measurable.sub_const 1).div measurable_id).aestronglyMeasurable (.of_forall hw)
  let ρ (r : ℝ) : ℝ := ∫ u in (min r 1)..1, w u
  have hρ : Continuous ρ := by
    have hρe : ρ = fun r => -∫ u in (1 : ℝ)..(min r 1), w u :=
      funext fun r => intervalIntegral.integral_symm _ _
    rw [hρe]
    exact ((intervalIntegral.continuous_primitive hwi 1).comp
      (continuous_id.min continuous_const)).neg
  have hρb (r : ℝ) (hr0 : 0 ≤ r) : ‖ρ r‖ ≤ C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hw u).trans
      (mul_le_of_le_one_right hC0 ?_)
    have := le_min hr0 zero_le_one
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
    linarith
  -- the truncated kernel is the logarithm plus the remainder outside the cut-off
  have hmain (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) (hz : Real.exp (-t) ≤ ‖z‖) :
      kernelK k₀ t z 0 = max (Real.log (1 / ‖z‖)) 0 + ρ ‖z‖ := by
    have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz
    have hK : kernelK k₀ t z 0 = ∫ s in (0 : ℝ)..t, κ (Real.exp s * ‖z‖) := by
      simp only [kernelK, sub_zero, hrad _ (Real.exp_pos _).le]
    rcases le_or_gt 1 ‖z‖ with h1 | h1
    · have hlog : Real.log (1 / ‖z‖) ≤ 0 := by
        rw [one_div, Real.log_inv, neg_nonpos]
        exact Real.log_nonneg h1
      rw [Separable.kernelK_eq_zero_of_satisfiesK2 h t (by simpa using h1), max_eq_right hlog]
      simp [ρ, min_eq_right h1]
    have htop : 1 ≤ Real.exp t * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hz (Real.exp_pos t).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hsub : ∫ s in (0 : ℝ)..t, κ (Real.exp s * ‖z‖)
        = ∫ u in ‖z‖..(Real.exp t * ‖z‖), κ u / u := by
      have := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := t)
        (f := fun s => Real.exp s * ‖z‖) (f' := fun s => Real.exp s * ‖z‖)
        (g := fun u => κ u / u) (fun s _ => (Real.hasDerivAt_exp s).mul_const _)
        (by fun_prop) (hκ.continuousOn.div continuousOn_id fun u hu => by
          obtain ⟨s, -, rfl⟩ := hu
          exact (mul_pos (Real.exp_pos s) hz0).ne')
      simp only [Real.exp_zero, one_mul, Function.comp_def] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun s _ =>
        (div_mul_cancel₀ _ (mul_pos (Real.exp_pos s) hz0).ne').symm
    have hint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        IntervalIntegrable (fun u => κ u / u) volume a b :=
      (hκ.continuousOn.div continuousOn_id fun u hu =>
        ((lt_min ha hb).trans_le hu.1).ne').intervalIntegrable
    have htail : ∫ u in (1 : ℝ)..(Real.exp t * ‖z‖), κ u / u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        (by simp)
      rw [uIcc_of_le htop] at hu
      simp [hκ1 u hu.1]
    have hinv : IntervalIntegrable (fun u : ℝ => 1 / u) volume ‖z‖ 1 :=
      intervalIntegral.intervalIntegrable_one_div
        (fun u hu => ((lt_min hz0 one_pos).trans_le hu.1).ne') continuousOn_id
    have hlog : 0 ≤ Real.log (1 / ‖z‖) :=
      Real.log_nonneg (by rw [le_div_iff₀ hz0]; linarith)
    rw [hK, hsub, ← intervalIntegral.integral_add_adjacent_intervals
      (hint _ 1 hz0 one_pos) (hint 1 _ one_pos (by linarith)), htail, add_zero, max_eq_left hlog,
      ← integral_one_div_of_pos hz0 one_pos]
    simp only [ρ, min_eq_left h1.le]
    rw [← intervalIntegral.integral_add hinv (hwi _ _)]
    exact intervalIntegral.integral_congr fun u _ => by simp only [w]; ring
  let K (z : EuclideanSpace ℝ (Fin d)) : ℝ := gstar * (max (Real.log (1 / ‖z‖)) 0 + ρ ‖z‖)
  -- `q` is the difference of `log₊(1/r)` and `log₊(e⁻¹/r)`
  let q (r : ℝ) : ℝ := -Real.log (max (Real.exp (-1)) (min r 1))
  have hqpos (r : ℝ) : 0 < max (Real.exp (-1)) (min r 1) := lt_max_of_lt_left (Real.exp_pos _)
  have hq : Continuous q :=
    ((continuous_const.max (continuous_id.min continuous_const)).log fun r => (hqpos r).ne').neg
  have hqb (r : ℝ) : |q r| ≤ 1 := by
    have h1 : -1 ≤ Real.log (max (Real.exp (-1)) (min r 1)) :=
      (Real.le_log_iff_exp_le (hqpos r)).2 (le_max_left _ _)
    have h2 : Real.log (max (Real.exp (-1)) (min r 1)) ≤ 0 :=
      Real.log_nonpos (hqpos r).le
        (max_le (Real.exp_le_one_iff.2 (by norm_num)) (min_le_right _ _))
    rw [abs_le]
    constructor <;> simp only [q] <;> linarith
  have hqe (r : ℝ) (hr0 : 0 < r) :
      max (Real.log (1 / r)) 0 = max (Real.log (Real.exp (-1) / r)) 0 + q r := by
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [one_div, Real.log_inv, Real.log_div (Real.exp_pos _).ne' hr0.ne', Real.log_exp]
    simp only [q]
    rcases le_total r (Real.exp (-1)) with h1 | h1
    · have h2 : Real.log r ≤ -1 := (Real.log_le_iff_le_exp hr0).2 h1
      rw [min_eq_left (h1.trans he1), max_eq_left h1, Real.log_exp,
        max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have h2 : -1 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 h1
    rw [max_eq_right (show -1 - Real.log r ≤ 0 by linarith), zero_add]
    rcases le_total r 1 with h3 | h3
    · rw [min_eq_left h3, max_eq_right h1,
        max_eq_left (neg_nonneg.2 (Real.log_nonpos hr0.le h3))]
    · rw [min_eq_right h3, max_eq_right he1, Real.log_one, neg_zero,
        max_eq_right (neg_nonpos.2 (Real.log_nonneg h3))]
  refine ⟨K, ⟨right_mem_Ioc.2 ?_, hg, Real.exp_pos _, ?_, ?_, ?_, ?_⟩⟩
  · have : (2 : ℝ) ≤ d := mod_cast hd
    exact lt_trans (by norm_num) (one_div_pos.2 (by linarith : (0 : ℝ) < d - 1))
  · refine ⟨fun z => gstar * (ρ ‖z‖ + q ‖z‖),
      continuous_const.mul ((hρ.comp continuous_norm).add (hq.comp continuous_norm)),
      ⟨gstar * (C + 1), fun z => ?_⟩, fun z hz => ?_⟩
    · rw [abs_mul, abs_of_pos hg]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (hρb _ (norm_nonneg _)) (hqb _))) hg.le
    · simp only [K, hqe _ (norm_pos_iff.2 hz)]
      ring
  · intro f hf hfc
    have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
    -- domination: all the kernels vanish off the support of `f ⊗ f` and are `≤ log₊ + const`
    let D (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (max (Real.log (1 / ‖p.1 - p.2‖)) 0 + C) * (|f p.1| * |f p.2|)
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hD : Integrable D (volume.prod volume) := by
      have hsupp : Function.support D ⊆ tsupport f ×ˢ tsupport f := fun p hp => by
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hp)
        exact ⟨subset_tsupport f (abs_ne_zero.1 h1), subset_tsupport f (abs_ne_zero.1 h2)⟩
      refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
      have hS := hfc.isCompact.prod hfc.isCompact
      refine Integrable.mono' (((crv_integrableOn_log hd hfc.isCompact).add
        (integrableOn_const (C := C) hS.measure_lt_top.ne)).mul_const (M * M))
        (by unfold D; fun_prop : Measurable D).aestronglyMeasurable (.of_forall fun p => ?_)
      have h1 : 0 ≤ max (Real.log (1 / ‖p.1 - p.2‖)) 0 + C := add_nonneg (le_max_right _ _) hC0
      rw [Real.norm_of_nonneg (mul_nonneg h1 (by positivity))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0) h1
    have hne : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume.prod volume,
        p.1 ≠ p.2 := by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
      refine (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (.of_forall fun x => ?_)
      filter_upwards [Measure.ae_ne volume x] with y hy using hy.symm
    have hKb (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (a : ℝ)
        (ha : |a| ≤ max (Real.log (1 / ‖p.1 - p.2‖)) 0 + C) :
        ‖gstar * a * f p.1 * f p.2‖ ≤ gstar * D p := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hg]
      simp only [D, mul_assoc]
      gcongr
    have hKm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        => K (p.1 - p.2) * f p.1 * f p.2) (volume.prod volume) := by
      have := hρ.measurable
      unfold K
      fun_prop
    have hKi : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        K (p.1 - p.2) * f p.1 * f p.2) (volume.prod volume) := by
      refine Integrable.mono' (hD.const_mul gstar) hKm (.of_forall fun p => hKb p _ ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ (hρb _ (norm_nonneg _)))
      rw [abs_of_nonneg (le_max_right _ _)]
    rw [integral_integral (f := fun x y => K (x - y) * f x * f y) hKi]
    have hlim : Tendsto (fun n : ℕ => ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        gstar * kernelK k₀ n (p.1 - p.2) 0 * f p.1 * f p.2 ∂(volume.prod volume)) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K (p.1 - p.2) * f p.1 * f p.2 ∂(volume.prod volume))) := by
      refine tendsto_integral_of_dominated_convergence (fun p => gstar * D p) (fun n => ?_)
        (hD.const_mul gstar) (fun n => ?_) ?_
      · have : Continuous fun z : EuclideanSpace ℝ (Fin d) => kernelK k₀ n z 0 :=
          (Separable.continuous_kernelK hk).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        exact (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) => gstar * kernelK k₀ n (p.1 - p.2) 0 * f p.1 * f p.2
          ).aestronglyMeasurable
      · filter_upwards [hne] with p hp
        refine hKb p _ ?_
        rw [abs_of_nonneg (Separable.kernelK_mem_Icc_of_satisfiesK2 h _ _ _).1]
        exact (crv_kernelK_le h _ (sub_ne_zero.2 hp)).trans (le_add_of_nonneg_right hC0)
      · filter_upwards [hne] with p hp
        have hz : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
          (-Real.log ‖p.1 - p.2‖)] with n hn
        rw [hmain n]
        rw [NNReal.coe_natCast, ← Real.le_log_iff_exp_le hz]
        exact neg_le.1 hn
    refine ge_of_tendsto' hlim fun n => ?_
    simp only [mul_assoc gstar, mul_assoc _ (f _) (f _)]
    rw [integral_const_mul]
    simp only [← mul_assoc (kernelK k₀ _ _ _)]
    exact mul_nonneg hg.le (crv_kernelK_pairing_nonneg h hf hfc _)
  · intro ε hε z hz
    have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε.1).2 hε.2
    have ht : ((-Real.log ε).toNNReal : ℝ) = -Real.log ε := Real.coe_toNNReal _ (by linarith)
    simp only [K]
    rw [hmain]
    rw [ht, neg_neg, Real.exp_log hε.1]
    exact hz.le
  · intro ε hε
    have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε.1).2 hε.2
    have ht : ((-Real.log ε).toNNReal : ℝ) = -Real.log ε := Real.coe_toNNReal _ (by linarith)
    simp only [kernelK, sub_self, smul_zero, intervalIntegral.integral_const, hk0, sub_zero,
      smul_eq_mul, mul_one, ht]
    rw [Real.log_div (Real.exp_pos _).ne' hε.1.ne', Real.log_exp]
    ring

end MatrixChaos.Comparisons
