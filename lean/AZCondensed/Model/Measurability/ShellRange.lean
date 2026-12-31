module

public import AZCondensed.Frozen.Defs.PointRangeDependence
import Algsuperdiff.Probability.RefinedIndependence
import Algsuperdiff.Probability.IndependenceMap
import Algsuperdiff.Section3.Provider.BadEvents.LocalMeasurability
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Range of dependence of the lower shells

Adapted from `AnomalousScaling/Prelim/Pullback/Independence.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise Topology
open Filter TopologicalSpace
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section5.Support (vecNorm_smul vecNorm_le_sqrt_dim_mul_norm)

namespace AZCondensed.Model

variable {d : ℕ}

private abbrev pointSigma (U : Set (Vec d)) : MeasurableSpace (ShellField d) :=
  ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance

private theorem pointSigma_le (U : Set (Vec d)) :
    pointSigma U ≤ (inferInstance : MeasurableSpace (ShellField d)) :=
  iSup₂_le fun x _ ↦ (ShellField.continuous_eval x).measurable.comap_le

private theorem measurable_pointSigma {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) :
    Measurable[pointSigma U] fun j : ShellField d ↦ j x :=
  Measurable.of_comap_le (le_iSup₂ (f := fun x _ ↦
    MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance) x hx)

private theorem measurable_scale_pointSigma (γ : ℝ) (k : ℤ) (U : Set (Vec d)) :
    Measurable[pointSigma (((3 : ℝ) ^ k)⁻¹ • U), pointSigma U]
      (ShellField.triadicScale (d := d) γ k) := by
  refine Measurable.of_comap_le ?_
  simp only [pointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun x hx ↦ Measurable.comap_le ?_
  change Measurable[pointSigma (((3 : ℝ) ^ k)⁻¹ • U)]
    (fun j ↦ ShellField.triadicScale γ k j x)
  simp_rw [ShellField.triadicScale_apply]
  refine @Measurable.of_eval _ _ _ (pointSigma (((3 : ℝ) ^ k)⁻¹ • U)) _ _ fun i ↦
    @Measurable.of_eval _ _ _ (pointSigma (((3 : ℝ) ^ k)⁻¹ • U)) _ _ fun j ↦ ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_pointSigma (Set.smul_mem_smul_set hx)))).const_mul _

private theorem indep_shell_point (M : ABKModel d) (hrange : PointRangeDependence M) (k : ℤ)
    {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hdist : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y)) :
    Indep ((pointSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((pointSigma V).comap fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure := by
  set c : ℝ := (3 : ℝ) ^ k
  have hc : 0 < c := zpow_pos (by norm_num) _
  have h := hrange (c⁻¹ • U) (c⁻¹ • V) (hU.const_smul₀ _) (hV.const_smul₀ _) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← smul_sub, Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hc), inv_mul_eq_div, le_div_iff₀ hc]
    exact hdist x hx y hy)
  have hzero : Indep ((pointSigma (c⁻¹ • U)).comap fun ω : ℤ → ShellField d ↦ ω 0)
      ((pointSigma (c⁻¹ • V)).comap fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
    simpa only [pointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def] using h
  have h₀ := (Algsuperdiff.Probability.indep_comap_iff_indep_map
    (ShellField.measurable_zeroShellMap (d := d)).aemeasurable
    (pointSigma_le (c⁻¹ • U)) (pointSigma_le (c⁻¹ • V))).1 hzero
  have h₁ := indep_of_indep_of_le_right
    (indep_of_indep_of_le_left h₀ (measurable_scale_pointSigma M.gamma k U).comap_le)
    (measurable_scale_pointSigma M.gamma k V).comap_le
  have h₂ := (Algsuperdiff.Probability.indep_comap_iff_indep_map
    (ShellField.measurable_triadicScale (d := d) M.gamma k).aemeasurable
    (pointSigma_le U) (pointSigma_le V)).1 h₁
  have hmap := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  change M.P.toMeasure.map (fun ω ↦ ω k) =
    (M.P.toMeasure.map fun ω ↦ ω 0).map (ShellField.triadicScale M.gamma k) at hmap
  rw [← hmap] at h₂
  exact (Algsuperdiff.Probability.indep_comap_iff_indep_map
    (ShellField.measurable_shellCoordinate (d := d) k).aemeasurable
    (pointSigma_le U) (pointSigma_le V)).2 h₂

/-- Lemma 3.4 (range). The joint point information of the shells of scale at most l is independent
on Borel sets separated by at least √d 3^l. -/
theorem indep_lowerShellPoints (M : ABKModel d) (hrange : PointRangeDependence M)
    (l : ℤ) {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hdist : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ l ≤ Book.Ch02.vecNorm (x - y)) :
    Indep (⨆ k ≤ l, ⨆ x ∈ U, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)
      (⨆ k ≤ l, ⨆ y ∈ V, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance) M.P.toMeasure := by
  have hind : iIndepFun (fun k : Set.Iic l ↦ fun ω : ℤ → ShellField d ↦ ω k)
      M.P.toMeasure := M.shellPrefix.independent.precomp Subtype.val_injective
  have h := Algsuperdiff.Probability.indep_iSup_of_indep_of_iIndep
    ((iIndepFun_iff_iIndep _ _ _).1 hind) (fun k ↦ (measurable_pi_apply k.val).comap_le)
    (fun _ ↦ MeasurableSpace.comap_mono (pointSigma_le U))
    (fun _ ↦ MeasurableSpace.comap_mono (pointSigma_le V))
    (fun k : Set.Iic l ↦ indep_shell_point M hrange k hU hV fun x hx y hy ↦
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) k.property)
        (Real.sqrt_nonneg _)).trans (hdist x hx y hy))
  simpa only [pointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, iSup_subtype, Set.mem_Iic] using h


private theorem lihLocalSigma_le_pointSigma {U : Set (Vec d)} (hU : MeasurableSet U) :
    ShellField.lihLocalSigma U ≤ pointSigma U := by
  let : MeasurableSpace (ShellField d) := pointSigma U
  have hm : Measurable[pointSigma U, LocalSigmaR U] (ShellField.forgetShell (d := d)) := by
    refine measurable_generateFrom ?_
    rintro _ ⟨i, j, φ, hφ, hsupp, t, ht, rfl⟩
    have hEval : Measurable (fun p : U × ShellField d ↦ p.2 p.1 i j) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun x : U ↦ fun a : ShellField d ↦ a x i j)
        (fun a ↦ ((continuous_apply j).comp ((continuous_apply i).comp
          a.1.1.continuous)).comp continuous_subtype_val)
        (fun x ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_pointSigma x.property)))
    let μ := Measure.comap (Subtype.val : U → Vec d) volume
    have : SigmaFinite μ := by
      apply SigmaFinite.of_map μ (measurable_subtype_coe (p := fun x ↦ x ∈ U)).aemeasurable
      rw [map_comap_subtype_coe hU]
      infer_instance
    have hInt : Measurable (fun a : ShellField d ↦
        ∫ x : U, a x i j * φ x ∂μ) :=
      ((hEval.comp measurable_swap).mul
        (hφ.measurable.comp (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    have hEq : (fun a : ShellField d ↦ entryTestR i j φ (ShellField.forgetShell a)) =
        fun a ↦ ∫ x : U, a x i j * φ x ∂μ := by
      funext a
      rw [entryTestR, show (∫ x : U, a x i j * φ x ∂μ) =
        ∫ x in U, a x i j * φ x from integral_subtype_comap hU (fun x ↦ a x i j * φ x)]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hzero : φ x = 0 := by
          by_contra hn
          exact hx (hsupp hn)
        rw [hzero, mul_zero]
    change MeasurableSet ((fun a : ShellField d ↦ entryTestR i j φ (a.forgetShell)) ⁻¹' t)
    rw [hEq]
    exact hInt ht
  exact hm.comap_le

private theorem indepFun_of_pointwise_tendsto
    {Ω A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MetrizableSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    {X : ℕ → Ω → A} {Y : ℕ → Ω → B} {x : Ω → A} {y : Ω → B}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx : Measurable x) (hy : Measurable y)
    (hxt : ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (x ω)))
    (hyt : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (y ω)))
    (hind : ∀ n, IndepFun (X n) (Y n) μ) : IndepFun x y μ := by
  refine indepFun_of_bcf hx.aemeasurable hy.aemeasurable fun f g ↦ ?_
  have hF : Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (x ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
      (ae_of_all _ fun ω ↦ (f.continuous.tendsto _).comp (hxt ω))
  have hG : Tendsto (fun n ↦ ∫ ω, g (Y n ω) ∂μ) atTop (𝓝 (∫ ω, g (y ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
      (fun n ↦ (g.continuous.measurable.comp (hY n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
      (ae_of_all _ fun ω ↦ (g.continuous.tendsto _).comp (hyt ω))
  have hFG : Tendsto (fun n ↦ ∫ ω, f (X n ω) * g (Y n ω) ∂μ) atTop
      (𝓝 (∫ ω, f (x ω) * g (y ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖ * ‖g‖)
      (fun n ↦ ((f.continuous.measurable.comp (hX n)).mul
        (g.continuous.measurable.comp (hY n))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _))
      (ae_of_all _ fun ω ↦ ((f.continuous.tendsto _).comp (hxt ω)).mul
        ((g.continuous.tendsto _).comp (hyt ω)))
  have heq : ∀ n, (∫ ω, f (X n ω) * g (Y n ω) ∂μ) =
      (∫ ω, f (X n ω) ∂μ) * ∫ ω, g (Y n ω) ∂μ := fun n ↦
    ((hind n).comp f.continuous.measurable g.continuous.measurable).integral_fun_mul_eq_mul_integral
      (f.continuous.measurable.comp (hX n)).aestronglyMeasurable
      (g.continuous.measurable.comp (hY n)).aestronglyMeasurable
  simpa only [Function.comp_apply, Pi.mul_apply] using tendsto_nhds_unique hFG
    ((hF.mul hG).congr (fun n ↦ (heq n).symm))

private theorem separated_thickening {U V : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d ≤ vecNorm (x - y)) :
    ∀ x ∈ Metric.thickening (ε / 3) ((1 + ε) • U),
      ∀ y ∈ Metric.thickening (ε / 3) ((1 + ε) • V), Real.sqrt d ≤ vecNorm (x - y) := by
  intro x hx y hy
  obtain ⟨_, ⟨u, hu, rfl⟩, hxu⟩ := Metric.mem_thickening_iff.1 hx
  obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := Metric.mem_thickening_iff.1 hy
  have h1 := vecNorm_le_sqrt_dim_mul_norm (x - (1 + ε) • u)
  have h2 := vecNorm_le_sqrt_dim_mul_norm ((1 + ε) • v - y)
  rw [← dist_eq_norm] at h1 h2
  rw [dist_comm] at h2
  have ht : vecNorm ((1 + ε) • u - (1 + ε) • v) ≤
      vecNorm (x - (1 + ε) • u) + vecNorm (x - y) +
        vecNorm ((1 + ε) • v - y) := by
    unfold vecNorm
    simp only [WithLp.toLp_sub]
    rw [norm_sub_rev (WithLp.toLp 2 x) (WithLp.toLp 2 ((1 + ε) • u))]
    calc
      _ ≤ ‖WithLp.toLp 2 ((1 + ε) • u) - WithLp.toLp 2 x‖ +
          ‖WithLp.toLp 2 x - WithLp.toLp 2 ((1 + ε) • v)‖ := by simpa only [dist_eq_norm] using dist_triangle (WithLp.toLp 2 ((1 + ε) • u)) (WithLp.toLp 2 x) (WithLp.toLp 2 ((1 + ε) • v))
      _ ≤ _ := by
        have h := dist_triangle (WithLp.toLp 2 x) (WithLp.toLp 2 y)
          (WithLp.toLp 2 ((1 + ε) • v))
        simp only [dist_eq_norm] at h
        rw [norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 ((1 + ε) • v))] at h
        linarith
  rw [← smul_sub, vecNorm_smul, abs_of_pos (by linarith)] at ht
  have hs := mul_le_mul_of_nonneg_left (hsep u hu v hv) (show 0 ≤ 1 + ε by linarith)
  have h3 := mul_le_mul_of_nonneg_left hxu.le (Real.sqrt_nonneg (d : ℝ))
  have h4 := mul_le_mul_of_nonneg_left hyv.le (Real.sqrt_nonneg (d : ℝ))
  nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (d : ℝ))]

private theorem measurable_dilated_eval {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    {x : Vec d} (hx : x ∈ U) :
    Measurable[ShellField.lihLocalSigma (Metric.thickening (ε / 3) ((1 + ε) • U))]
      (fun a : ShellField d ↦ a ((1 + ε) • x)) := by
  let W := Metric.thickening (ε / 3) ((1 + ε) • U)
  let : MeasurableSpace (ShellField d) := ShellField.lihLocalSigma W
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Algsuperdiff.Section3.Provider.BadEvents.measurable_entry_eval_lihLocalSigma
      (r := ε / 4) (by positivity) ?_ i j
  intro y hy
  exact Metric.mem_thickening_iff.2 ⟨_, Set.smul_mem_smul_set hx,
    (Metric.mem_closedBall.1 hy).trans_lt (by linarith)⟩

/-- Assumption 2.1 (range equivalence). The integral and point formulations of finite range of
dependence are equivalent for the continuous zero shell. -/
theorem pointRangeDependence_iff_integral (M : ABKModel d) :
    PointRangeDependence M ↔
      ∀ U V : Set (Vec d), MeasurableSet U → MeasurableSet V →
        (∀ x ∈ U, ∀ y ∈ V, Real.sqrt d ≤ vecNorm (x - y)) →
        Indep (ShellField.lihLocalSigma U) (ShellField.lihLocalSigma V)
          (ShellField.zeroShellLaw M.P).toMeasure := by
  have hmap (U V : Set (Vec d)) :=
    Algsuperdiff.Probability.indep_comap_iff_indep_map
      (ShellField.measurable_zeroShellMap (d := d)).aemeasurable
      (pointSigma_le U) (pointSigma_le V) (μ := M.P.toMeasure)
  constructor
  · intro h U V hU hV hsep
    have hz : Indep ((pointSigma U).comap fun ω : ℤ → ShellField d ↦ ω 0)
        ((pointSigma V).comap fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
      simpa only [pointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
        Function.comp_def] using h U V hU hV hsep
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left ((hmap U V).mp hz) (lihLocalSigma_le_pointSigma hU))
      (lihLocalSigma_le_pointSigma hV)
  · intro h U V _ _ hsep
    have : IndepFun (fun a : ShellField d ↦ fun x : U ↦ a x)
        (fun a : ShellField d ↦ fun y : V ↦ a y) (ShellField.zeroShellLaw M.P).toMeasure := by
      refine IndepFun.process_indepFun_process₀
        (fun x ↦ (ShellField.measurable_eval x.val).aemeasurable)
        (fun y ↦ (ShellField.measurable_eval y.val).aemeasurable) fun I J ↦ ?_
      let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
      have hε (n : ℕ) : 0 < ε n := by positivity
      have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      let X (n : ℕ) (a : ShellField d) (x : I) := a ((1 + ε n) • x.val.val)
      let Y (n : ℕ) (a : ShellField d) (y : J) := a ((1 + ε n) • y.val.val)
      have hX n : Measurable (X n) := Measurable.of_eval fun x ↦ ShellField.measurable_eval _
      have hY n : Measurable (Y n) := Measurable.of_eval fun y ↦ ShellField.measurable_eval _
      have hcoord (a : ShellField d) (x : Vec d) :
          Tendsto (fun n ↦ a ((1 + ε n) • x)) atTop (𝓝 (a x)) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ)).add hεt).smul
          (tendsto_const_nhds (x := x))
        simpa only [add_zero, one_smul, Function.comp_def] using (a.1.1.continuous.tendsto _).comp ht
      have : MetrizableSpace (Mat d) :=
        inferInstanceAs (MetrizableSpace (Fin d → Fin d → ℝ))
      have : SecondCountableTopology (Mat d) :=
        inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
      refine indepFun_of_pointwise_tendsto hX hY
        (Measurable.of_eval fun x ↦ ShellField.measurable_eval _)
        (Measurable.of_eval fun y ↦ ShellField.measurable_eval _)
        (fun a ↦ tendsto_pi_nhds.2 fun x ↦ hcoord a x.val.val)
        (fun a ↦ tendsto_pi_nhds.2 fun y ↦ hcoord a y.val.val) fun n ↦ ?_
      let W := Metric.thickening (ε n / 3) ((1 + ε n) • U)
      let Z := Metric.thickening (ε n / 3) ((1 + ε n) • V)
      have hXm : Measurable[ShellField.lihLocalSigma W] (X n) :=
        @Measurable.of_eval _ _ _ (ShellField.lihLocalSigma W) _ _ fun x ↦
          measurable_dilated_eval (hε n) x.val.property
      have hYm : Measurable[ShellField.lihLocalSigma Z] (Y n) :=
        @Measurable.of_eval _ _ _ (ShellField.lihLocalSigma Z) _ _ fun y ↦
          measurable_dilated_eval (hε n) y.val.property
      exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left
          (h W Z Metric.isOpen_thickening.measurableSet Metric.isOpen_thickening.measurableSet
            (separated_thickening (hε n) hsep)) hXm.comap_le) hYm.comap_le)
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi,
      iSup_subtype, iSup_subtype] at this
    have hz := (hmap U V).mpr this
    simpa only [pointSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def] using hz

end AZCondensed.Model
