module

public import IntermittentField.Second.Pathwise.Equation
public import QuenchedIntermittency.Frozen.Defs.restrictShell
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import SpontaneousStochasticity.Gaussian.Field.ShellField
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial homotopy on the centred cube

The radial integral (9.7) lifts a divergence-free vector field to a skew field.
The divergence convention sums derivatives in the first matrix index.
-/

public section

open MeasureTheory Set Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

noncomputable section

variable {d : ℕ}

private abbrev unitInterval := Icc (0 : ℝ) 1

private def radialAverage {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : V → E) (x : V) : E :=
  ∫ t in unitInterval, t ^ k • f (t • x)

private theorem radialAverage_hasFDerivAt {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) {f : V → E} (hf : ContDiff ℝ 1 f) (x : V) :
    HasFDerivAt (radialAverage k f) (radialAverage (k + 1) (fderiv ℝ f) x) x := by
  let F (x : V) (t : ℝ) := t ^ k • f (t • x)
  let G (x : V) (t : ℝ) := t ^ (k + 1) • fderiv ℝ f (t • x)
  have hc := hf.continuous
  have hc' := hf.continuous_fderiv one_ne_zero
  have hF : ∀ x, Continuous (F x) := fun x ↦ by
    dsimp [F]
    fun_prop
  have hG : Continuous (Function.uncurry G) := by
    dsimp [Function.uncurry, G]
    fun_prop
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds x
  have hI : IsCompact unitInterval := isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.prod hI).bddAbove_image hG.norm.continuousOn
  have hb (p : V × ℝ) (hp : p ∈ K ×ˢ unitInterval) : ‖G p.1 p.2‖ ≤ C := by
    apply hC
    exact ⟨p, hp, rfl⟩
  change HasFDerivAt (fun y ↦ ∫ t in unitInterval, F y t) (∫ t in unitInterval, G x t) x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
    (μ := volume.restrict unitInterval) (bound := fun _ ↦ C) hKn
    (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable)
    ((hF x).continuousOn.integrableOn_compact hI)
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrableOn_const (C := C) hI.measure_ne_top) ?_
  · exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun t ht y hy ↦ hb (y, t) ⟨hy, ht⟩)
  · refine Eventually.of_forall fun t y _ ↦ ?_
    have hf' := (hf.differentiable one_ne_zero (t • y)).hasFDerivAt
    have hs := ((t • ContinuousLinearMap.id ℝ (V))).hasFDerivAt (x := y)
    refine (((hf'.comp y hs).const_smul (t ^ k))).congr_fderiv ?_
    ext v
    simp [G, pow_succ, mul_smul]

private theorem radialAverage_continuous {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) {f : V → E} (hf : Continuous f) : Continuous (radialAverage k f) := by
  refine continuous_parametric_integral_of_continuous (f := fun x t ↦ t ^ k • f (t • x))
    ?_ isCompact_Icc
  fun_prop

private theorem radialAverage_contDiff_two {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) {f : V → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (radialAverage k f) := by
  have hf₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have h₁ := radialAverage_hasFDerivAt k hf₁
  have h₂ := radialAverage_hasFDerivAt (k + 1) hg
  have h₁eq : fderiv ℝ (radialAverage k f) = radialAverage (k + 1) (fderiv ℝ f) :=
    funext fun x ↦ (h₁ x).fderiv
  have h₂eq : fderiv ℝ (radialAverage (k + 1) (fderiv ℝ f)) =
      radialAverage (k + 1 + 1) (fderiv ℝ (fderiv ℝ f)) := funext fun x ↦ (h₂ x).fderiv
  refine (contDiff_succ_iff_fderiv.mpr ⟨fun x ↦ (h₁ x).differentiableAt, by simp, ?_⟩ :
    ContDiff ℝ (1 + 1) (radialAverage k f))
  rw [h₁eq, contDiff_one_iff_fderiv, h₂eq]
  exact ⟨fun x ↦ (h₂ x).differentiableAt, radialAverage_continuous _ (hg.continuous_fderiv one_ne_zero)⟩

/-- The skew matrix given by the radial integral (9.7). -/
@[expose] def radialHomotopy (w : Vec d → Vec d) (x : Vec d) (i j : Fin d) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (d - 2) * (x i * w (t • x) j - x j * w (t • x) i)

private theorem radialHomotopy_eq (w : Vec d → Vec d) (hw : Continuous w)
    (x : Vec d) (i j : Fin d) :
    radialHomotopy w x i j =
      x i * radialAverage (d - 2) (fun y ↦ w y j) x -
        x j * radialAverage (d - 2) (fun y ↦ w y i) x := by
  have hi (a : Fin d) : Continuous (fun t : ℝ ↦ t ^ (d - 2) * w (t • x) a) := by fun_prop
  rw [radialHomotopy, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [radialAverage, smul_eq_mul, ← integral_const_mul]
  rw [← integral_sub ((hi j).const_mul _ |>.continuousOn.integrableOn_compact isCompact_Icc)
    ((hi i).const_mul _ |>.continuousOn.integrableOn_compact isCompact_Icc)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)

private theorem radialHomotopy_entry_contDiff {w : Vec d → Vec d} (hw : ContDiff ℝ 2 w)
    (i j : Fin d) : ContDiff ℝ 2 (fun x ↦ radialHomotopy w x i j) := by
  simp only [radialHomotopy_eq w hw.continuous]
  exact ((contDiff_apply ℝ ℝ i).mul (radialAverage_contDiff_two _ (contDiff_pi.mp hw j))).sub
    ((contDiff_apply ℝ ℝ j).mul (radialAverage_contDiff_two _ (contDiff_pi.mp hw i)))

private theorem radialAverage_fderiv_apply {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (k : ℕ) (x v : Vec d) :
    fderiv ℝ (radialAverage k f) x v =
      ∫ t in unitInterval, t ^ (k + 1) * fderiv ℝ f (t • x) v := by
  rw [(radialAverage_hasFDerivAt k hf x).fderiv, radialAverage]
  have hc := hf.continuous_fderiv one_ne_zero
  have hc' : Continuous (fun t : ℝ ↦ t ^ (k + 1) • fderiv ℝ f (t • x)) := by fun_prop
  rw [ContinuousLinearMap.integral_apply (hc'.continuousOn.integrableOn_compact isCompact_Icc) v]
  rfl

private theorem radialHomotopy_partial {w : Vec d → Vec d} (hw : ContDiff ℝ 1 w)
    (x : Vec d) (i j : Fin d) :
    fderiv ℝ (fun y ↦ radialHomotopy w y i j) x (Pi.single i 1) =
      radialAverage (d - 2) (fun y ↦ w y j) x -
        (if j = i then 1 else 0) * radialAverage (d - 2) (fun y ↦ w y i) x +
      (x i * (∫ t in unitInterval, t ^ (d - 2 + 1) *
        fderiv ℝ (fun y ↦ w y j) (t • x) (Pi.single i 1)) -
        x j * (∫ t in unitInterval, t ^ (d - 2 + 1) *
        fderiv ℝ (fun y ↦ w y i) (t • x) (Pi.single i 1))) := by
  have h (a : Fin d) :=
    radialAverage_hasFDerivAt (d - 2) (contDiff_pi.mp hw a) x
  have hcoord (a : Fin d) : HasFDerivAt (fun y : Vec d ↦ y a)
      (ContinuousLinearMap.proj a : Vec d →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj a : Vec d →L[ℝ] ℝ).hasFDerivAt
  have h' := ((hcoord i).mul (h j)).sub ((hcoord j).mul (h i))
  have h'' := h'.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ radialHomotopy_eq w hw.continuous y i j)
  rw [h''.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, ite_true,
    smul_eq_mul]
  have hi := radialAverage_fderiv_apply (contDiff_pi.mp hw i) (d - 2) x (Pi.single i 1)
  have hj := radialAverage_fderiv_apply (contDiff_pi.mp hw j) (d - 2) x (Pi.single i 1)
  rw [(h i).fderiv] at hi
  rw [(h j).fderiv] at hj
  rw [hi, hj]
  ring

private theorem radialAverage_endpoint {w : Vec d → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) (x : Vec d) :
    (n + 1 : ℝ) * radialAverage n w x +
      (∫ t in unitInterval, t ^ (n + 1) * fderiv ℝ w (t • x) x) = w x := by
  have hc := hw.continuous
  have hd := hw.continuous_fderiv one_ne_zero
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) * w (s • x))
      ((n + 1 : ℝ) * (t ^ n * w (t • x)) +
        t ^ (n + 1) * fderiv ℝ w (t • x) x) t := by
    have hr : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    have H := (hasDerivAt_pow (n + 1) t).mul
      ((hw.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t hr)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Function.comp_apply] at H
    exact H.congr_deriv (by ring)
  have h₀ : Continuous (fun t : ℝ ↦ (n + 1 : ℝ) * (t ^ n * w (t • x))) := by fun_prop
  have h₁ : Continuous (fun t : ℝ ↦ t ^ (n + 1) * fderiv ℝ w (t • x) x) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((h₀.add h₁).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_add (h₀.continuousOn.integrableOn_compact isCompact_Icc)
      (h₁.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul] at hFTC
  simpa [radialAverage, smul_eq_mul] using hFTC

private theorem radial_segment_mem {x : Vec d} (hx : x ∈ Metric.closedBall 0 (1 / 2))
    {t : ℝ} (ht : t ∈ unitInterval) : t • x ∈ Metric.closedBall 0 (1 / 2) := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.1 hx)

/-- The divergence of the radial homotopy is the original divergence-free field on the cube. -/
theorem sopathDiv_radialHomotopy {w : Vec d → Vec d} (hd : 2 ≤ d) (hw : ContDiff ℝ 1 w)
    (hdiv : ∀ x ∈ Metric.closedBall (0 : Vec d) (1 / 2),
      ∑ i, fderiv ℝ (fun y ↦ w y i) x (Pi.single i 1) = 0)
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) (1 / 2)) :
    IntermittentField.sopathDiv (radialHomotopy w) x = w x := by
  classical
  funext j
  let k := d - 2
  set D : Fin d → Fin d → ℝ → ℝ :=
    fun a i t ↦ t ^ (k + 1) * fderiv ℝ (fun y ↦ w y a) (t • x) (Pi.single i 1) with hDef
  have hD (a i : Fin d) : IntegrableOn (D a i) unitInterval := by
    have hd' := (contDiff_pi.mp hw a).continuous_fderiv one_ne_zero
    have hc : Continuous (D a i) := by rw [hDef]; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hzero : (∑ i, ∫ t in unitInterval, D i i t) = 0 := by
    rw [← integral_finsetSum _ (fun i _ ↦ hD i i)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [hDef, ← Finset.mul_sum, hdiv _ (radial_segment_mem hx ht), mul_zero]
  have hxsum : (∑ i, x i • (Pi.single i 1 : Vec d)) = x := by
    ext i
    simp [Pi.single_apply]
  have hsum : (∑ i, x i * ∫ t in unitInterval, D j i t) =
       ∫ t in unitInterval, t ^ (k + 1) * fderiv ℝ (fun y ↦ w y j) (t • x) x := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ ↦ (hD j i).const_mul (x i))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hDef]
    conv_lhs =>
      arg 2
      intro i
      rw [mul_left_comm]
    rw [← Finset.mul_sum]
    congr 1
    let L := fderiv ℝ (fun y ↦ w y j) (t • x)
    change (∑ i, x i * L (Pi.single i 1)) = L x
    rw [← show L (∑ i, x i • (Pi.single i 1 : Vec d)) = L x from congrArg L hxsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [IntermittentField.sopathDiv, radialHomotopy_partial hw, ← show k = d - 2 from rfl,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hzero, mul_zero, sub_zero, hsum]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, one_mul]
    have hdim : (d : ℝ) = (k : ℝ) + 2 := by
      exact_mod_cast (show d = k + 2 by dsimp [k]; omega)
    rw [hdim]
    rw [← radialAverage_endpoint (contDiff_pi.mp hw j) k x]
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp


private theorem radialAverage_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : Vec d → E} {C : ℝ} {x : Vec d}
    (hx : x ∈ Metric.closedBall 0 (1 / 2))
    (hf : ∀ y ∈ Metric.closedBall 0 (1 / 2), ‖f y‖ ≤ C) :
    ‖radialAverage k f x‖ ≤ C := by
  calc
    ‖radialAverage k f x‖ ≤ C * volume.real unitInterval := by
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
        (hf _ (radial_segment_mem hx ht))
    _ = C := by simp [unitInterval, Measure.real, Real.volume_Icc]

private theorem radialAverage_iterated_bound {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f)
    (k : ℕ) {C : ℝ} {x : Vec d} (hx : x ∈ Metric.closedBall 0 (1 / 2))
    (h : ∀ m : ℕ, m ≤ 2 → ∀ y ∈ Metric.closedBall 0 (1 / 2),
      ‖iteratedFDeriv ℝ m f y‖ ≤ C) {m : ℕ} (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (radialAverage k f) x‖ ≤ C := by
  have hf₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have heq : fderiv ℝ (radialAverage k f) = radialAverage (k + 1) (fderiv ℝ f) :=
    funext fun y ↦ (radialAverage_hasFDerivAt k hf₁ y).fderiv
  interval_cases m
  · rw [norm_iteratedFDeriv_zero]
    exact radialAverage_norm_le k hx (fun y hy ↦ by simpa using h 0 (by omega) y hy)
  · rw [norm_iteratedFDeriv_one, heq]
    exact radialAverage_norm_le _ hx (fun y hy ↦ by simpa using h 1 (by omega) y hy)
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), heq, norm_iteratedFDeriv_one,
      (radialAverage_hasFDerivAt (k + 1) hg x).fderiv]
    refine radialAverage_norm_le _ hx fun y hy ↦ ?_
    have hh := h 2 le_rfl y hy
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hh

private theorem radialHomotopy_mul_bound {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin d) (k : ℕ) {C : ℝ} {x : Vec d} (hx : x ∈ Metric.closedBall 0 (1 / 2))
    (h : ∀ m : ℕ, m ≤ 2 → ∀ y ∈ Metric.closedBall 0 (1 / 2),
      ‖iteratedFDeriv ℝ m f y‖ ≤ C) {m : ℕ} (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (fun y ↦ y i * radialAverage k f y) x‖ ≤ (5 / 2) * C := by
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y ↦ by
    change ‖y i‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using norm_le_pi_norm y i
  have hxL : |L x| ≤ 1 / 2 :=
    (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
  have h₀ : |radialAverage k f x| ≤ C := by
    simpa using radialAverage_iterated_bound hf k hx h (m := 0) (by omega)
  have h₁ : ‖fderiv ℝ (radialAverage k f) x‖ ≤ C := by
    simpa using radialAverage_iterated_bound hf k hx h (m := 1) (by omega)
  have h₂ := radialAverage_iterated_bound hf k hx h (m := 2) le_rfl
  have hL₂ : iteratedFDeriv ℝ 2 L x = 0 := by
    ext v
    have hLc : fderiv ℝ (L : Vec d → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    simp [iteratedFDeriv_two_apply, hLc]
  have hb := norm_iteratedFDeriv_mul_le L.contDiff (radialAverage_contDiff_two k hf) x
    (n := m) (by exact_mod_cast hm)
  change ‖iteratedFDeriv ℝ m (fun y ↦ L y * radialAverage k f y) x‖ ≤ _
  refine hb.trans ?_
  have hC : 0 ≤ C := (abs_nonneg _).trans h₀
  interval_cases m <;>
    simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, L.fderiv, hL₂]
  · have hh : |L x| * |radialAverage k f x| ≤ (1 / 2) * C := by gcongr
    linarith
  · have hleft : |L x| * ‖fderiv ℝ (radialAverage k f) x‖ ≤ (1 / 2) * C := by gcongr
    have hright : ‖L‖ * |radialAverage k f x| ≤ 1 * C := by gcongr
    linarith
  · have hleft : |L x| * ‖iteratedFDeriv ℝ 2 (radialAverage k f) x‖ ≤ (1 / 2) * C := by gcongr
    have hright : 2 * ‖L‖ * ‖fderiv ℝ (radialAverage k f) x‖ ≤ 2 * 1 * C := by gcongr
    linarith

private theorem radialHomotopy_entry_bound {w : Vec d → Vec d} (hw : ContDiff ℝ 2 w)
    (i j : Fin d) {C : ℝ} {x : Vec d} (hx : x ∈ Metric.closedBall 0 (1 / 2))
    (h : ∀ m : ℕ, m ≤ 2 → ∀ y ∈ Metric.closedBall 0 (1 / 2),
      ‖iteratedFDeriv ℝ m w y‖ ≤ C) {m : ℕ} (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (fun y ↦ radialHomotopy w y i j) x‖ ≤ 5 * C := by
  have ha (a : Fin d) (n : ℕ) (hn : n ≤ 2) (y : Vec d) (hy : y ∈ Metric.closedBall 0 (1 / 2)) :
      ‖iteratedFDeriv ℝ n (fun z ↦ w z a) y‖ ≤ C := by
    let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z ↦ by
      change ‖z a‖ ≤ 1 * ‖z‖
      simpa only [one_mul] using norm_le_pi_norm z a
    refine (L.norm_iteratedFDeriv_comp_left hw.contDiffAt (by exact_mod_cast hn)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h n hn y hy)
  have hi := radialHomotopy_mul_bound (contDiff_pi.mp hw j) i (d - 2) hx (fun n hn ↦ ha j n hn) hm
  have hj := radialHomotopy_mul_bound (contDiff_pi.mp hw i) j (d - 2) hx (fun n hn ↦ ha i n hn) hm
  let A (y : Vec d) := y i * radialAverage (d - 2) (fun z ↦ w z j) y
  let B (y : Vec d) := y j * radialAverage (d - 2) (fun z ↦ w z i) y
  have hA : ContDiff ℝ (m : WithTop ℕ∞) A :=
    ((contDiff_apply ℝ ℝ i).mul (radialAverage_contDiff_two _ (contDiff_pi.mp hw j))).of_le
      (by exact_mod_cast hm)
  have hB : ContDiff ℝ (m : WithTop ℕ∞) B :=
    ((contDiff_apply ℝ ℝ j).mul (radialAverage_contDiff_two _ (contDiff_pi.mp hw i))).of_le
      (by exact_mod_cast hm)
  have he : (fun y ↦ radialHomotopy w y i j) = A - B :=
    funext fun y ↦ radialHomotopy_eq w hw.continuous y i j
  rw [he, iteratedFDeriv_sub hA hB]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem radialHomotopy_skew (w : Vec d → Vec d) (hw : Continuous w)
    (x : Vec d) (i j : Fin d) : radialHomotopy w x i j = -radialHomotopy w x j i := by
  simp only [radialHomotopy_eq w hw]
  ring

private theorem radialHomotopy_norm {w : Vec d → Vec d} (hw : ContDiff ℝ 2 w)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, m ≤ 2 → ∀ y ∈ Metric.closedBall 0 (1 / 2),
      ‖iteratedFDeriv ℝ m w y‖ ≤ C) (H : ShellField d)
    (hH : ⇑H.val.1 = radialHomotopy w) : ‖restrictShell H‖ ≤ 5 * C := by
  have hpos : 0 ≤ 5 * C := mul_nonneg (by norm_num) hC
  have hent (m : ℕ) (hm : m ≤ 2)
      (x : Metric.closedBall (0 : Vec d) (1 / 2)) (i j : Fin d)
      (v : Fin m → Vec d) (hv : ∀ a, ‖v a‖ ≤ 1) :
      ‖iteratedFDeriv ℝ m (fun y ↦ H y i j) x v‖ ≤ 5 * C := by
    have hc : (fun y ↦ H y i j) = fun y ↦ radialHomotopy w y i j := by
      exact congrArg (fun (f : Vec d → Mat d) y ↦ f y i j) hH
    rw [hc]
    let T := iteratedFDeriv ℝ m (fun y ↦ radialHomotopy w y i j) x.val
    calc
      ‖T v‖ ≤ ‖T‖ * ∏ a, ‖v a‖ := T.le_opNorm v
      _ ≤ ‖T‖ * 1 := by gcongr; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun a _ ↦ hv a)
      _ ≤ 5 * C := by rw [mul_one]; exact radialHomotopy_entry_bound hw i j x.property h hm
  have hentry (i j : Fin d) (m : ℕ) (hm : m ≤ 2) (x : Vec d) :
      iteratedFDeriv ℝ m (fun y ↦ H y i j) x =
        (((ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m H.val.1 x)) := by
    let L : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))
    exact L.iteratedFDeriv_comp_left (x := x) H.contDiff_two.contDiffAt (by exact_mod_cast hm)
  have hD (x : Vec d) : fderiv ℝ H.val.1 x = H.deriv x := (H.hasFDerivAt x).fderiv
  have hD2 (x : Vec d) : fderiv ℝ (fderiv ℝ H.val.1) x = H.secondDeriv x := by
    rw [show fderiv ℝ H.val.1 = H.deriv from funext hD]
    exact (H.deriv_hasFDerivAt x).fderiv
  change max ‖(restrictShellTriple H).1‖
      (max ‖(restrictShellTriple H).2.1‖ ‖(restrictShellTriple H).2.2‖) ≤ 5 * C
  refine max_le ?_ (max_le ?_ ?_)
  · refine (ContinuousMap.norm_le _ hpos).2 fun x ↦
      (pi_norm_le_iff_of_nonneg hpos).2 fun i ↦ (pi_norm_le_iff_of_nonneg hpos).2 fun j ↦ ?_
    change ‖H x.val i j‖ ≤ 5 * C
    let v : Fin 0 → Vec d := fun a ↦ Fin.elim0 a
    simpa only [iteratedFDeriv_zero_apply] using
      hent 0 (by omega) x i j v (fun a ↦ Fin.elim0 a)
  · refine (ContinuousMap.norm_le _ hpos).2 fun x ↦
      (pi_norm_le_iff_of_nonneg hpos).2 fun l ↦
      (pi_norm_le_iff_of_nonneg hpos).2 fun i ↦ (pi_norm_le_iff_of_nonneg hpos).2 fun j ↦ ?_
    have hb (a : Fin d) : ‖(Pi.single a 1 : Vec d)‖ ≤ 1 := by simp [Pi.norm_single]
    have e := hent 1 (by omega) x i j (fun _ ↦ Pi.single l 1) (fun _ ↦ hb l)
    rw [hentry i j 1 (by omega)] at e
    let v : Fin 1 → Vec d := fun _ ↦ Pi.single l 1
    change ‖(iteratedFDeriv ℝ 1 (⇑H.val.1) x.val v) i j‖ ≤ 5 * C at e
    change ‖H.deriv x.val (Pi.single l 1) i j‖ ≤ 5 * C
    have e₁ : iteratedFDeriv ℝ 1 (⇑H.val.1) x.val v = H.deriv x.val (Pi.single l 1) :=
      (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := ⇑H.val.1) (x := x.val) v).trans
        (congrArg (fun L : Vec d →L[ℝ] Mat d ↦ L (Pi.single l 1)) (hD x.val))
    exact (congrArg (fun A : Mat d ↦ ‖A i j‖ ≤ 5 * C) e₁).mp e
  · refine (ContinuousMap.norm_le _ hpos).2 fun x ↦
      (pi_norm_le_iff_of_nonneg hpos).2 fun l ↦ (pi_norm_le_iff_of_nonneg hpos).2 fun m ↦
      (pi_norm_le_iff_of_nonneg hpos).2 fun i ↦ (pi_norm_le_iff_of_nonneg hpos).2 fun j ↦ ?_
    have hb (a : Fin d) : ‖(Pi.single a 1 : Vec d)‖ ≤ 1 := by simp [Pi.norm_single]
    let v : Fin 2 → Vec d := ![Pi.single m 1, Pi.single l 1]
    have hv (a : Fin 2) : ‖v a‖ ≤ 1 := by fin_cases a <;> simp [v, hb]
    have e := hent 2 le_rfl x i j v hv
    rw [hentry i j 2 le_rfl] at e
    change ‖(iteratedFDeriv ℝ 2 (⇑H.val.1) x.val v) i j‖ ≤ 5 * C at e
    change ‖H.secondDeriv x.val (Pi.single m 1) (Pi.single l 1) i j‖ ≤ 5 * C
    have e₁ : iteratedFDeriv ℝ 2 (⇑H.val.1) x.val v =
        H.secondDeriv x.val (Pi.single m 1) (Pi.single l 1) :=
      (iteratedFDeriv_two_apply (𝕜 := ℝ) (⇑H.val.1) x.val v).trans
        (congrArg (fun L : Vec d →L[ℝ] Vec d →L[ℝ] Mat d ↦ L (v 0) (v 1)) (hD2 x.val))
    exact (congrArg (fun A : Mat d ↦ ‖A i j‖ ≤ 5 * C) e₁).mp e

/-- On the centred cube the radial integral gives the required skew representative with its
`𝓑` norm bounded by five times a common bound for the three derivative norms of `w`. -/
theorem exists_radialHomotopyShell (d : ℕ) (hd : 2 ≤ d) (w : Vec d → Vec d)
    (hw : ContDiff ℝ 2 w)
    (hdiv : ∀ x ∈ Metric.closedBall (0 : Vec d) (1 / 2),
      ∑ i, fderiv ℝ (fun y ↦ w y i) x (Pi.single i 1) = 0) :
    ∃ H : ShellField d, ⇑H.val.1 = radialHomotopy w ∧
      (∀ x ∈ Metric.closedBall (0 : Vec d) (1 / 2), IntermittentField.sopathDiv H.val.1 x = w x) ∧
      ∀ C : ℝ, 0 ≤ C →
        (∀ m : ℕ, m ≤ 2 → ∀ x ∈ Metric.closedBall (0 : Vec d) (1 / 2),
          ‖iteratedFDeriv ℝ m w x‖ ≤ C) →
        ‖restrictShell H‖ ≤ 5 * C := by
  have hcd : ContDiff ℝ 2 (radialHomotopy w) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ radialHomotopy_entry_contDiff hw i j
  let H := SpontaneousStochasticity.Gaussian.shellFieldOfContDiff _ hcd
    (radialHomotopy_skew w hw.continuous)
  have hH : ⇑H.val.1 = radialHomotopy w := funext fun x ↦
    SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_apply _ _ x
  refine ⟨H, hH, ?_, fun _ hC h ↦ radialHomotopy_norm hw hC h H hH⟩
  intro x hx
  rw [hH]
  exact sopathDiv_radialHomotopy hd (hw.of_le (by norm_num)) hdiv hx

end

end QuenchedIntermittency.Gaussian
