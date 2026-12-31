module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Common.EulerInhom.Coupled
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.Moments.Mean
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Kernel.K2
import MatrixChaos.Triadic.Mart.Pair
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Spatial increments of separable chaos

The second-order bound on the kernel controls the difference of the Gaussian drivers.
The common-partition Euler estimate then passes to the limit by Fatou's lemma.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem xversion_lipschitz_fderiv (hk : SatisfiesK2 k₀ 1 φ) :
    ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ k₀) := by
  have hc := contDiff_of_satisfiesK2 hk
  have hg := (contDiff_infty_iff_fderiv.mp hc).2
  exact hg.lipschitzWith_of_hasCompactSupport
    ((hasCompactSupport_of_satisfiesK2 hk).fderiv (𝕜 := ℝ)) (by simp)

private theorem xversion_kernel_quadratic (hk : SatisfiesK2 k₀ 1 φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, |1 - k₀ z| ≤ C * (min ‖z‖ 1) ^ 2 := by
  have hc := contDiff_of_satisfiesK2 hk
  obtain ⟨L, hgL⟩ := xversion_lipschitz_fderiv hk
  have hk0 := Kernel.k2_apply_zero hk
  have hmax : IsLocalMax k₀ 0 := .of_forall fun z => (le_abs_self _).trans
    (Triadic.abs_kernel_le_at_zero (Kernel.k2_isPosDefKernel hk) z)
  have hg0 : fderiv ℝ k₀ 0 = 0 := hmax.fderiv_eq_zero
  let C := max (L : ℝ) 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  refine ⟨C, le_max_right _ _, fun z => ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [min_eq_left hz, ← hk0, abs_sub_comm, ← Real.norm_eq_abs]
    have hb (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ Metric.closedBall 0 ‖z‖) :
        ‖fderiv ℝ k₀ w‖ ≤ C * ‖z‖ := by
      have hh := hgL.norm_sub_le w 0
      rw [hg0, sub_zero, sub_zero] at hh
      exact hh.trans (mul_le_mul (le_max_left _ _)
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw) (norm_nonneg _) hC)
    simpa only [sub_zero, pow_two, mul_assoc] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hc.differentiable (by simp) w) hb
        (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
  · rw [min_eq_right hz.le, Kernel.k2_eq_zero hk hz.le]
    rw [sub_zero, abs_one, one_pow, mul_one]
    exact le_max_right _ _

private theorem xversion_kernel_gap (hk : SatisfiesK2 k₀ 1 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T s : ℝ≥0, s ≤ T → ∀ x y,
      |(s : ℝ) - kernelK k₀ s x y| ≤
        C * (min (Real.exp T * ‖x - y‖) 1) ^ 2 * s := by
  obtain ⟨C, hC, h⟩ := xversion_kernel_quadratic hk
  refine ⟨C, zero_le_one.trans hC, fun T s hs x y => ?_⟩
  have hcont := (contDiff_of_satisfiesK2 hk).continuous
  have heq : (s : ℝ) - kernelK k₀ s x y =
      ∫ u in (0 : ℝ)..(s : ℝ), (1 - k₀ (Real.exp u • (x - y))) := by
    have hi : Continuous (fun u : ℝ => k₀ (Real.exp u • (x - y))) :=
      hcont.comp (Real.continuous_exp.smul (continuous_const (y := x - y)))
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 s)
      (hi.intervalIntegrable 0 s)]
    simp [kernelK]
  rw [heq, ← Real.norm_eq_abs]
  have hb (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) s) :
      ‖1 - k₀ (Real.exp u • (x - y))‖ ≤ C * (min (Real.exp T * ‖x - y‖) 1) ^ 2 := by
    rw [Real.norm_eq_abs]
    refine (h _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [Set.uIcc_of_le s.coe_nonneg] at hu
    gcongr
    exact hu.2.trans (NNReal.coe_le_coe.mpr hs)
  simpa only [sub_zero, abs_of_nonneg s.coe_nonneg, mul_comm (s : ℝ)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => hb u (Set.uIoc_subset_uIcc hu))

omit [IsProbabilityMeasure P] in
private theorem xversion_driver_pair (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) :
    IsGaussianProcess (fun s : Set.Iic T => fun ω => (β • X s ω x, β • X s ω y)) P ∧
    HasIndepIncrements (fun s : Set.Iic T => fun ω => (β • X s ω x, β • X s ω y)) P := by
  constructor
  · classical
    have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ)
        (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
    change IsGaussianProcess (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
      (fun s : Set.Iic T => fun ω => (β • X s ω x, β • X s ω y)) P
    refine hg.of_isGaussianProcess fun s => ?_
    let I : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {((s : ℝ≥0), x), ((s : ℝ≥0), y)}
    exact ⟨I, β • ((ContinuousLinearMap.proj ⟨(s, x), by simp [I]⟩).prod
      (ContinuousLinearMap.proj ⟨(s, y), by simp [I]⟩)), fun _ => rfl⟩
  · let ev : (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) →+
        (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
      { toFun := fun f => (β • f x, β • f y)
        map_zero' := by simp
        map_add' := fun f g => by simp [smul_add] }
    have hi := hX.hasIndepIncrements.map' (f := ev)
      (((measurable_pi_apply x).const_smul β).prodMk ((measurable_pi_apply y).const_smul β))
    exact fun n t ht => hi n (fun i => (t i : ℝ≥0)) ht

private theorem xversion_driver_sq (hk : SatisfiesK2 k₀ 1 φ) (σS2 σΩ2 β : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsSepNoise P X σS2 σΩ2 k₀ → ∀ T s : ℝ≥0, s ≤ T → ∀ x y i j,
      ∫ ω, (β • X s ω x - β • X s ω y) i j ^ 2 ∂P ≤
        (L * min (Real.exp T * ‖x - y‖) 1) ^ 2 * s := by
  obtain ⟨C, hC, hgap⟩ := xversion_kernel_gap hk
  let K := ⨆ i : Fin d, ⨆ j : Fin d, |isoTensor d σS2 σΩ2 i j i j|
  have hK : 0 ≤ K := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨Real.sqrt (2 * β ^ 2 * K * C), Real.sqrt_nonneg _, fun {Ω} _ {P X} hX T s hs x y i j => ?_⟩
  have hentry : |isoTensor d σS2 σΩ2 i j i j| ≤ K :=
    le_ciSup_of_le (Finite.bddAbove_range _) i (le_ciSup (f := fun l => |isoTensor d σS2 σΩ2 i l i l|) (Finite.bddAbove_range _) j)
  let a : Ω → ℝ := fun ω => X s ω x i j
  let b : Ω → ℝ := fun ω => X s ω y i j
  have ha : MemLp a 2 P := ((hX.isSlBrownian_apply (Kernel.k2_apply_zero hk) x).cov s).1 i j |>.1
  have hb : MemLp b 2 P := ((hX.isSlBrownian_apply (Kernel.k2_apply_zero hk) y).cov s).1 i j |>.1
  have hdiag (z : EuclideanSpace ℝ (Fin d)) : kernelK k₀ s z z = s := by
    simp [kernelK, Kernel.k2_apply_zero hk]
  change (∫ ω, (β * a ω - β * b ω) ^ 2 ∂P) ≤ _
  simp_rw [show ∀ ω, (β * a ω - β * b ω) ^ 2 =
    β ^ 2 * (a ω * a ω + b ω * b ω - (a ω * b ω + b ω * a ω)) by intro ω; ring]
  rw [integral_const_mul,
    integral_sub (f := fun ω => a ω * a ω + b ω * b ω)
      (g := fun ω => a ω * b ω + b ω * a ω)
      ((ha.integrable_mul ha).add (hb.integrable_mul hb))
      ((ha.integrable_mul hb).add (hb.integrable_mul ha)),
    integral_add (f := fun ω => a ω * a ω) (g := fun ω => b ω * b ω)
      (ha.integrable_mul ha) (hb.integrable_mul hb),
    integral_add (f := fun ω => a ω * b ω) (g := fun ω => b ω * a ω)
      (ha.integrable_mul hb) (hb.integrable_mul ha)]
  dsimp only [a, b]
  simp only [hX.cov, min_self, hdiag]
  let m := min (Real.exp T * ‖x - y‖) 1
  have hgap' : |(s : ℝ) - kernelK k₀ s x y| + |(s : ℝ) - kernelK k₀ s y x| ≤
      2 * (C * m ^ 2 * s) := by
    have h := hgap T s hs y x
    rw [norm_sub_rev] at h
    linarith only [hgap T s hs x y, h]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = β ^ 2 * (isoTensor d σS2 σΩ2 i j i j *
        ((s - kernelK k₀ s x y) + (s - kernelK k₀ s y x))) := by ring
    _ ≤ β ^ 2 * (|isoTensor d σS2 σΩ2 i j i j| *
        (|(s : ℝ) - kernelK k₀ s x y| + |(s : ℝ) - kernelK k₀ s y x|)) := by
      gcongr β ^ 2 * ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
      exact abs_add_le _ _
    _ ≤ β ^ 2 * (K * (2 * (C * m ^ 2 * s))) := by gcongr
    _ = _ := by dsimp only [m]; ring

private theorem xversion_uniformPartition_le (T : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    (uniformPartition T N).Pairwise (· ≤ ·) ∧ ∀ s ∈ uniformPartition T N, s ≤ T := by
  rcases eq_zero_or_pos T with rfl | hT
  · simp [uniformPartition]
  · have h := isPartition_uniformPartition hT hN
    exact ⟨h.2.2.imp fun hs => hs.le, fun s hs => h.le_of_mem hs⟩

private theorem xversion_integrable_prod_sub {B B' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {C : ℝ} {T : ℝ≥0} {Sig Sig' : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB : IsEulerDriver P T C B Sig) (hB' : IsEulerDriver P T C B' Sig')
    {π : List ℝ≥0} (hπ : ∀ t ∈ π, t ≤ T) {q : ℝ} (hq : 2 ≤ q) :
    Integrable (fun ω => frobNorm (eulerProd B π ω - eulerProd B' π ω) ^ q) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hm := (hB.measurable_eulerProd π).sub (hB'.measurable_eulerProd π)
  refine integrable_frobNorm_rpow_of_entries hq hm.aemeasurable fun i j => ?_
  have h := (hB.memLp_eulerProd hπ i j ENNReal.ofReal_ne_top).sub
    (hB'.memLp_eulerProd hπ i j (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q),
    Matrix.sub_apply, Pi.sub_apply] using h.integrable_norm_rpow'

omit [IsProbabilityMeasure P] in
private theorem xversion_limit_sub {A B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {U V : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : TendstoInL2 P A atTop U)
    (hB : TendstoInL2 P B atTop V) {q c : ℝ} (hq : 0 ≤ q)
    (hi : ∀ n, Integrable (fun ω => frobNorm (A n ω - B n ω) ^ q) P)
    (hle : ∀ n, (∫ ω, frobNorm (A n ω - B n ω) ^ q ∂P) ≤ c) :
    Integrable (fun ω => frobNorm (U ω - V ω) ^ q) P ∧
      ∫ ω, frobNorm (U ω - V ω) ^ q ∂P ≤ c := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hconv := tendstoInMeasure_prodMk hA.tendstoInMeasure hB.tendstoInMeasure
  obtain ⟨j, _, hj⟩ := hconv.exists_seq_tendsto_ae
  have hc := continuous_frobNorm_rpow (d := d) hq
  exact integrable_integral_le_of_ae_tendsto (fun n => hi (j n))
    (fun _ => .of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hc.measurable.aestronglyMeasurable.comp_aemeasurable (hA.aemeasurable.sub hB.aemeasurable))
    (.of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hj.mono fun ω hω => by
      have hOf : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
        continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
      have hU := (hOf.comp continuous_fst).continuousAt.tendsto.comp hω
      have hV := (hOf.comp continuous_snd).continuousAt.tendsto.comp hω
      simpa only [Function.comp_def, Matrix.of_apply, Equiv.apply_symm_apply] using
        hc.continuousAt.tendsto.comp (hU.sub hV))
    (fun n => hle (j n)) tendsto_const_nhds

/-- On a bounded time interval the spatial increment moment is bounded uniformly in the
spatial points, with the Lipschitz scale truncated at one. -/
theorem integral_frobNorm_rpow_sepChaos_sub_le_on (hk : SatisfiesK2 k₀ 1 φ)
    (σS2 σΩ2 β : ℝ) {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      ∀ hX : IsSepNoise P X σS2 σΩ2 k₀, ∀ t : ℝ≥0, t ≤ T → ∀ x y,
      Integrable (fun ω => frobNorm (sepChaos hX β t x ω - sepChaos hX β t y ω) ^ q) P ∧
      ∫ ω, frobNorm (sepChaos hX β t x ω - sepChaos hX β t y ω) ^ q ∂P ≤
        C * (min (Real.exp T * ‖x - y‖) 1) ^ q := by
  obtain ⟨L, hL, hdiff⟩ := xversion_driver_sq hk σS2 σΩ2 β
  let K := β ^ 2 * ⨆ i : Fin d, ⨆ j : Fin d, ⨆ k : Fin d, ⨆ l : Fin d,
    |isoTensor d σS2 σΩ2 i j k l|
  obtain ⟨C, hC⟩ := integral_frobNorm_rpow_eulerProd_sub_le (d := d) hq K T
  have hq0 : 0 ≤ q := by linarith
  refine ⟨max C 0 * L ^ q, mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL _), ?_⟩
  intro Ω _ P _ X hX t ht x y
  let B (z : EuclideanSpace ℝ (Fin d)) := fun s ω => β • X s ω z
  let π := fun n : ℕ => uniformPartition t (2 ^ n)
  let W z := fun n => eulerProd (B z) (π n)
  let m := min (Real.exp T * ‖x - y‖) 1
  have hm : 0 ≤ m := le_min (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) zero_le_one
  have hD (z : EuclideanSpace ℝ (Fin d)) :=
    (hX.isSlBrownian_apply (Kernel.k2_apply_zero hk) z).isEulerDriver β T
  have hπ (n : ℕ) := xversion_uniformPartition_le t (show 0 < (2 : ℕ) ^ n by positivity)
  have hπT (n : ℕ) : ∀ s ∈ π n, s ≤ T := fun s hs => ((hπ n).2 s hs).trans ht
  have hW (z : EuclideanSpace ℝ (Fin d)) :
      TendstoInL2 P (W z) atTop (sepChaos hX β t z) := by
    simpa only [W, B, π, eulerProduct_eq_eulerProd] using (sepChaos_spec hX β t z).1
  refine xversion_limit_sub (hW x) (hW y) hq0
    (fun n => xversion_integrable_prod_sub (hD x) (hD y) (hπT n) hq) (fun n => ?_)
  have hp := xversion_driver_pair hX β x y T
  refine (hC P _ _ _ _ (π n) (L * m) (hD x) (hD y) hp.1 hp.2
    (fun s hs i j => hdiff hX T s hs x y i j) (hπ n).1 (hπT n)).trans ?_
  rw [abs_of_nonneg (mul_nonneg hL hm), Real.mul_rpow hL hm, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hm _))

end MatrixChaos.Separable
