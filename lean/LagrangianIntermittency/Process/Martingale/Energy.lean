module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Dirichlet.Martingale
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Process.Martingale.Source
import LagrangianIntermittency.Sobolev.Square.Equation
import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The energy identity at rational times (Step 3 of Proposition 4.4(d), 07:55)

For `u = u_m[ξ]`, `T = T(□_m)`, `A_t = ∫_0^{t∧T} 2ν|∇u|²(X_s) ds` and `ω ∈ Ω_♮`: for almost every
`x ∈ □_m`, simultaneously for all rational `t ≥ 0`, `𝔼^x[A_t] < ∞` and
`𝔼^x[u²(X_{t∧T})] - u(x)² = 𝔼^x[A_t]`. The continuous sources of Step 2 approximate `2ν|∇u|²` in
`L¹`, and the subinvariance of Lebesgue measure turns the `L¹` errors into a.e. convergence.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The time integral up to `t ∧ T(U)` of a nonnegative observable is measurable in the path. -/
private theorem ljmartA_measurable_occupation {U : Set (Vec d)} (hU : IsOpen U)
    {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) (t : ℝ≥0) :
    Measurable fun p : ContinuousPath (Vec d) ↦
      ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), φ (p s.toNNReal) := by
  have hset : MeasurableSet {z : ContinuousPath (Vec d) × ℝ |
      z.2 ∈ Ico (0 : ℝ) (stoppedTime U t z.1)} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd
      (measurable_coe_nnreal_real.comp ((Paths.measurable_stoppedTime hU t).comp measurable_fst)))
  have hev : Measurable fun z : ContinuousPath (Vec d) × ℝ ↦ φ (z.1 z.2.toNNReal) :=
    hφ.comp (ContinuousEval.continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have h := (hev.indicator hset).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : ContinuousPath (Vec d) ↦
        ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), φ (p s.toNNReal)) =
      fun p ↦ ∫⁻ s : ℝ, {z : ContinuousPath (Vec d) × ℝ |
        z.2 ∈ Ico (0 : ℝ) (stoppedTime U t z.1)}.indicator
          (fun z ↦ φ (z.1 z.2.toNNReal)) (p, s) := by
    funext p
    rw [← lintegral_indicator measurableSet_Ico]
    rfl
  rw [heq]
  exact h

/-- **Step 3 of Proposition 4.4(d)** (07:55): for almost every `x ∈ □_m`, simultaneously for all
rational `t ≥ 0`, `𝔼^x[A_t] < ∞` and `𝔼^x[u²(X_{t∧T})] - u(x)² = 𝔼^x[A_t]`. -/
theorem ljmartA_energy [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) :
    let U : Set (Vec d) := cube 0 m
    let u : Vec d → ℝ := continuousSolution M m ξ ω
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    ∀ᵐ x ∂volume.restrict U, ∀ t : ℚ≥0,
      (∫⁻ p, pathDissipation U M.nu g t p ∂(L x).toMeasure) < ⊤ ∧
        (∫ p, u (p (stoppedTime U t p)) ^ 2 ∂(L x).toMeasure) - u x ^ 2 =
          (∫⁻ p, pathDissipation U M.nu g t p ∂(L x).toMeasure).toReal := by
  intro U u g L
  rw [ae_all_iff]
  intro q
  set t : ℝ≥0 := (q : ℝ≥0) with ht
  have hUm : MeasurableSet U := (cube_isDomain (0 : Vec d) m).1.measurableSet
  have hUo : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have hQ : U = openCube 0 ((3 : ℝ) ^ m) := IntermittentField.ivcell_cube_eq_openCube 0 m
  have hr : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  -- the kernel `x ↦ 𝖯^x_ω`
  obtain ⟨_, hM⟩ := ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω).1 hω).1.1
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x ↦ (L x).toMeasure, measurable_subtype_coe.comp hM.1⟩
  -- the dissipation density
  set f : Vec d → ℝ := fun x ↦ 2 * M.nu * vecNormSq (g x) with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (mul_nonneg zero_le_two M.nu_pos.le) (vecNormSq_nonneg _)
  have hgm : Measurable g := by
    exact measurable_const.add (Lp.stronglyMeasurable _).measurable
  have hfm : Measurable f := by
    have h : Measurable fun x ↦ vecNormSq (g x) := by
      unfold vecNormSq vecDot
      exact Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
    exact measurable_const.mul h
  have hfi : Integrable f (volume.restrict U) := Sobolev.ljsq_integrable_dissipation M m ξ ω
  have hA : ∀ p, pathDissipation U M.nu g t p =
      ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), ENNReal.ofReal (f (p s.toNNReal)) := fun _ ↦ rfl
  have hAm : Measurable fun p ↦ pathDissipation U M.nu g t p :=
    ljmartA_measurable_occupation hUo hfm.ennreal_ofReal t
  have hsub (φ : Vec d → ℝ≥0∞) (hφ : Measurable φ) :
      (∫⁻ x in U, ∫⁻ p, {p : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator (fun p ↦ φ (p t)) p
            ∂(L x).toMeasure) ≤ ∫⁻ x in U, φ x ∧
        (∫⁻ x in U, ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), φ (p s.toNNReal))
          ∂(L x).toMeasure) ≤ t * ∫⁻ x in U, φ x := by
    rw [hQ]
    exact ljdual_subinvariance hd hγ M m hω 0 hr φ hφ t
  -- `𝔼^x[A_t] < ∞` for a.e. `x`
  have hAfin : ∀ᵐ x ∂volume.restrict U,
      ∫⁻ p, pathDissipation U M.nu g t p ∂(L x).toMeasure < ⊤ := by
    refine ae_lt_top (hAm.lintegral_kernel (κ := κ)) (ne_top_of_le_ne_top ?_
      (hsub _ hfm.ennreal_ofReal).2)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hfi.lintegral_lt_top).ne
  -- continuous sources
  obtain ⟨C, hC0, hsource⟩ := ljmartA_source hd hγ M m hω ξ
  have happrox (k : ℕ) : ∃ f₀ : Vec d →ᵇ ℝ,
      ∫ x in U, |f x - f₀ x| ≤ (1 / 2 : ℝ) ^ k := by
    obtain ⟨f₀, h, -⟩ := hfi.exists_boundedContinuous_integral_sub_le
      (ε := (1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨f₀, by simpa only [Real.norm_eq_abs] using h⟩
  choose f₀ hf₀ using happrox
  choose E hEc hE0 hdyn hEle using fun k ↦ hsource (f₀ k)
  -- the error functions
  set R : ℕ → Vec d → ℝ≥0∞ := fun k x ↦
    ‖E k x‖ₑ +
      (∫⁻ p, {p : ContinuousPath (Vec d) |
        (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator (fun p ↦ ‖E k (p t)‖ₑ) p
          ∂(L x).toMeasure) +
      ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p),
        ‖f₀ k (p s.toNNReal) - f (p s.toNNReal)‖ₑ) ∂(L x).toMeasure with hR
  have hdm (k : ℕ) : Measurable fun y ↦ ‖f₀ k y - f y‖ₑ :=
    ((f₀ k).continuous.measurable.sub hfm).enorm
  have hm2 (k : ℕ) : Measurable fun x ↦ ∫⁻ p, {p : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator (fun p ↦ ‖E k (p t)‖ₑ) p
        ∂(L x).toMeasure :=
    Measurable.lintegral_kernel (κ := κ)
      (((hEc k).measurable.enorm.comp
        (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable).indicator
          (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hUo)))
  have hm3 (k : ℕ) : Measurable fun x ↦ ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p),
      ‖f₀ k (p s.toNNReal) - f (p s.toNNReal)‖ₑ) ∂(L x).toMeasure :=
    Measurable.lintegral_kernel (κ := κ) (ljmartA_measurable_occupation hUo (hdm k) t)
  have hm1 (k : ℕ) : Measurable fun x ↦ ‖E k x‖ₑ := (hEc k).measurable.enorm
  have hRm (k : ℕ) : Measurable (R k) := ((hm1 k).add (hm2 k)).add (hm3 k)
  have hRint (k : ℕ) : ∫⁻ x in U, R k x ≤
      (ENNReal.ofReal C + ENNReal.ofReal C + t) * (2⁻¹ : ℝ≥0∞) ^ k := by
    have hhalf : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    have hI : ∫ x in U, |f x - f₀ k x| ≤ (1 / 2 : ℝ) ^ k := hf₀ k
    have hEi : Integrable (E k) (volume.restrict U) := by
      obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure
        |>.exists_bound_of_continuousOn (hEc k).continuousOn
      exact Integrable.of_bound (hEc k).aestronglyMeasurable B
        ((ae_restrict_mem hUm).mono fun x hx ↦ hB x (subset_closure hx))
    have h1 : ∫⁻ x in U, ‖E k x‖ₑ ≤ ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hEi, ← hhalf, ← ENNReal.ofReal_mul hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Real.norm_eq_abs]
      exact (hEle k).trans (mul_le_mul_of_nonneg_left hI hC0)
    have h2 : ∫⁻ x in U, ‖f₀ k x - f x‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      have hi : Integrable (fun x ↦ f₀ k x - f x) (volume.restrict U) :=
        ((f₀ k).integrable _).sub hfi
      rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ← hhalf]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hI)
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_sub_comm])
    have hm12 : Measurable fun x ↦ ‖E k x‖ₑ + ∫⁻ p, {p : ContinuousPath (Vec d) |
        (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator (fun p ↦ ‖E k (p t)‖ₑ) p
          ∂(L x).toMeasure := (hm1 k).add (hm2 k)
    simp only [hR]
    rw [lintegral_add_left hm12, lintegral_add_left (hm1 k), add_mul, add_mul]
    refine add_le_add (add_le_add h1 ((hsub _ (hEc k).measurable.enorm).1.trans h1)) ?_
    exact (hsub _ (hdm k)).2.trans (mul_le_mul_right h2 _)
  have hR0 : ∀ᵐ x ∂volume.restrict U, Tendsto (fun k ↦ R k x) atTop (𝓝 0) := by
    have hsum : ∫⁻ x in U, ∑' k, R k x ≠ ⊤ := by
      rw [lintegral_tsum fun k ↦ (hRm k).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hRint)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.coe_ne_top⟩) ENNReal.ofNat_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum hRm) hsum] with x hx
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  filter_upwards [hAfin, hR0, ae_restrict_mem hUm] with x hxA hxR hx
  refine ⟨hxA, ?_⟩
  set μ := (L x).toMeasure with hμ
  set D : ℝ := (∫ p, u (p (stoppedTime U t p)) ^ 2 ∂μ) - u x ^ 2 -
    (∫⁻ p, pathDissipation U M.nu g t p ∂μ).toReal with hD
  have hstart : ∀ᵐ p ∂μ, p 0 = x := ljmartA_ae_start hd hγ _ m hω x
  have hDR (k : ℕ) : ‖D‖ₑ ≤ R k x := by
    have hmem : ∀ᵐ p ∂μ, p (stoppedTime U t p) ∈ closure U :=
      hstart.mono fun p hp ↦ ljmartA_stopped_mem_closure (hp.symm ▸ hx) t
    have hbdd {F : Vec d → ℝ} (hF : Continuous F) :
        Integrable (fun p : ContinuousPath (Vec d) ↦ F (p (stoppedTime U t p))) μ := by
      obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure
        |>.exists_bound_of_continuousOn hF.continuousOn
      exact Integrable.of_bound (hF.measurable.comp
        (Paths.measurable_eval_stoppedTime hUo t)).aestronglyMeasurable B
        (hmem.mono fun p hp ↦ hB _ hp)
    have huc : Continuous u := (Paths.isContinuousRep_continuousSolution M m ξ ω).1
    set J : ContinuousPath (Vec d) → ℝ := fun p ↦
      ∫ s in Ico (0 : ℝ) (stoppedTime U t p), f₀ k (p s.toNNReal) with hJ
    have hJi : Integrable J μ := by
      have hJm : StronglyMeasurable J := by
        have h := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
          (f := fun z : ContinuousPath (Vec d) × ℝ ↦
            {z : ContinuousPath (Vec d) × ℝ | z.2 ∈ Ico (0 : ℝ) (stoppedTime U t z.1)}.indicator
              (fun z ↦ f₀ k (z.1 z.2.toNNReal)) z)
          ((((f₀ k).continuous.measurable.comp (ContinuousEval.continuous_eval.measurable.comp
            (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))).indicator
            ((measurableSet_le measurable_const measurable_snd).inter
              (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp
                ((Paths.measurable_stoppedTime hUo t).comp
                  measurable_fst))))).stronglyMeasurable)
        have hJeq : J = fun p ↦ ∫ s : ℝ,
            {z : ContinuousPath (Vec d) × ℝ | z.2 ∈ Ico (0 : ℝ) (stoppedTime U t z.1)}.indicator
              (fun z ↦ f₀ k (z.1 z.2.toNNReal)) (p, s) := by
          funext p
          rw [hJ]
          dsimp only
          rw [← integral_indicator measurableSet_Ico]
          rfl
        rw [hJeq]
        exact h
      refine Integrable.of_bound hJm.aestronglyMeasurable (‖f₀ k‖ * t) (ae_of_all _ fun p ↦ ?_)
      refine (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
        fun s _ ↦ (f₀ k).norm_coe_le_norm _).trans ?_
      rw [Real.volume_real_Ico_of_le (NNReal.coe_nonneg _), sub_zero]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ljdir_stoppedTime_le _ t p))
        (norm_nonneg _)
    have hAae : ∀ᵐ p ∂μ, pathDissipation U M.nu g t p < ⊤ := ae_lt_top hAm hxA.ne
    have hAi : Integrable (fun p ↦ (pathDissipation U M.nu g t p).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hAm.aemeasurable hxA.ne
    have hsplit : D = E k x + -(∫ p, E k (p (stoppedTime U t p)) ∂μ) +
        ∫ p, (J p - (pathDissipation U M.nu g t p).toReal) ∂μ := by
      have h := hdyn k x hx t
      rw [integral_add (hbdd (F := fun y ↦ u y ^ 2) (huc.pow 2)) (hbdd (hEc k))] at h
      rw [integral_sub hJi hAi, integral_toReal hAm.aemeasurable hAae, hD]
      linear_combination h
    -- the value at the stopped time vanishes once the path has left `U`
    have h2 : ‖∫ p, E k (p (stoppedTime U t p)) ∂μ‖ₑ ≤
        ∫⁻ p, {p : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator (fun p ↦ ‖E k (p t)‖ₑ) p ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [hstart] with p hp
      by_cases hT : (t : ℝ≥0∞) < ContinuousPath.exitTime U p
      · have hst : stoppedTime U t p = t := by
          rw [stoppedTime, min_eq_left hT.le, ENNReal.toNNReal_coe]
        rw [indicator_of_mem (show p ∈ {p : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime U p} from hT), hst]
      · have hTt := not_lt.1 hT
        have hfr := ContinuousPath.coordinate_exitTime_mem_frontier U hUo p (hp.symm ▸ hx)
          (ne_top_of_le_ne_top ENNReal.coe_ne_top hTt)
        rw [hUo.frontier_eq] at hfr
        rw [stoppedTime, min_eq_right hTt, hE0 k _ hfr.2, enorm_zero]
        exact zero_le
    have h3 : ‖∫ p, (J p - (pathDissipation U M.nu g t p).toReal) ∂μ‖ₑ ≤
        ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p),
          ‖f₀ k (p s.toNNReal) - f (p s.toNNReal)‖ₑ) ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [hAae] with p hp
      have hsm : Measurable fun s : ℝ ↦ p s.toNNReal :=
        (map_continuous p).measurable.comp measurable_real_toNNReal
      have hfs : Integrable (fun s : ℝ ↦ f (p s.toNNReal))
          (volume.restrict (Ico (0 : ℝ) (stoppedTime U t p))) :=
        (lintegral_ofReal_ne_top_iff_integrable (hfm.comp hsm).aestronglyMeasurable
          (ae_of_all _ fun s ↦ hf0 _)).1 (hA p ▸ hp.ne)
      have hf₀s : Integrable (fun s : ℝ ↦ f₀ k (p s.toNNReal))
          (volume.restrict (Ico (0 : ℝ) (stoppedTime U t p))) :=
        Integrable.of_bound ((f₀ k).continuous.measurable.comp hsm).aestronglyMeasurable ‖f₀ k‖
          (ae_of_all _ fun s ↦ (f₀ k).norm_coe_le_norm _)
      have hAr : (pathDissipation U M.nu g t p).toReal =
          ∫ s in Ico (0 : ℝ) (stoppedTime U t p), f (p s.toNNReal) := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s ↦ hf0 _)
          hfs.aestronglyMeasurable, hA p]
      rw [hAr, hJ]
      dsimp only
      rw [← integral_sub hf₀s hfs]
      exact enorm_integral_le_lintegral_enorm _
    rw [hsplit]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans ?_) h3)
    rw [enorm_neg]
    exact add_le_add le_rfl h2
  have h0 : ‖D‖ₑ = 0 := nonpos_iff_eq_zero.1 (ge_of_tendsto' hxR hDR)
  rw [enorm_eq_zero] at h0
  exact sub_eq_zero.1 h0

end LagrangianIntermittency.Process
