module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Process.Negate.Sample
import SpontaneousStochasticity.Invariance.CubeDuality
import SpontaneousStochasticity.Tight.DiscountedExit
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Duality of the killed cutoff diffusions of `±ω` on an axis-parallel cube

`sections/07-diffusion.tex:28–30` (Proposition 4.4(c), `e.process.duality`). SS's duality of the
killed transitions holds for data in `C_c(U)`. Both sides are integrals of `ψ ⊗ φ` against a finite
measure on pairs of points (the starting point and the position at time `t` of a path which has not
left `U`), so the two pair measures agree, which gives the identity for all nonnegative Borel data. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The law of (starting point, position at time `t`) of the paths in `A`, the starting point
having the law `μ`. -/
private noncomputable def ljdual_pairs (κ : Kernel (Vec d) (ContinuousPath (Vec d)))
    (μ : Measure (Vec d)) (A : Set (ContinuousPath (Vec d))) (t : ℝ≥0) :
    Measure (Vec d × Vec d) :=
  ((μ ⊗ₘ κ).restrict (Set.univ ×ˢ A)).map fun z ↦ (z.1, z.2 t)

private theorem ljdual_measurable_eval (t : ℝ≥0) :
    Measurable fun z : Vec d × ContinuousPath (Vec d) ↦ (z.1, z.2 t) :=
  measurable_fst.prodMk
    ((ContinuousPath.continuous_eval (alpha := Vec d) t).measurable.comp measurable_snd)

private instance (κ : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel κ]
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (A : Set (ContinuousPath (Vec d))) (t : ℝ≥0) :
    IsFiniteMeasure (ljdual_pairs κ μ A t) := by
  unfold ljdual_pairs
  infer_instance

private theorem ljdual_lintegral_pairs (κ : Kernel (Vec d) (ContinuousPath (Vec d)))
    [IsMarkovKernel κ] (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    {A : Set (ContinuousPath (Vec d))} (hA : MeasurableSet A) (t : ℝ≥0)
    {F : Vec d × Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂ljdual_pairs κ μ A t =
      ∫⁻ x, ∫⁻ p, A.indicator (fun p ↦ F (x, p t)) p ∂κ x ∂μ := by
  have hS : MeasurableSet (Set.univ ×ˢ A : Set (Vec d × ContinuousPath (Vec d))) :=
    MeasurableSet.univ.prod hA
  rw [ljdual_pairs, lintegral_map hF (ljdual_measurable_eval t), ← lintegral_indicator hS,
    Measure.lintegral_compProd (Measurable.indicator (f := fun z ↦ F (z.1, z.2 t))
      (hF.comp (ljdual_measurable_eval t)) hS)]
  refine lintegral_congr fun x ↦ lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ A <;> simp [hp, Set.indicator]

private theorem ljdual_integral_pairs (κ : Kernel (Vec d) (ContinuousPath (Vec d)))
    [IsMarkovKernel κ] (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    {A : Set (ContinuousPath (Vec d))} (hA : MeasurableSet A) (t : ℝ≥0) (g f : Vec d →ᵇ ℝ) :
    ∫ z, g z.1 * f z.2 ∂ljdual_pairs κ μ A t = ∫ x, g x * ∫ p in A, f (p t) ∂κ x ∂μ := by
  have hS : MeasurableSet (Set.univ ×ˢ A : Set (Vec d × ContinuousPath (Vec d))) :=
    MeasurableSet.univ.prod hA
  have hF : Measurable fun z : Vec d × Vec d ↦ g z.1 * f z.2 :=
    (g.continuous.measurable.comp measurable_fst).mul
      (f.continuous.measurable.comp measurable_snd)
  have hi : Integrable (fun z : Vec d × ContinuousPath (Vec d) ↦ g z.1 * f (z.2 t))
      (μ ⊗ₘ κ) :=
    .of_bound (hF.comp (ljdual_measurable_eval t)).aestronglyMeasurable (‖g‖ * ‖f‖)
      (ae_of_all _ fun z ↦ (norm_mul_le _ _).trans <|
        mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rw [ljdual_pairs, integral_map (ljdual_measurable_eval t).aemeasurable
    hF.aestronglyMeasurable, ← integral_indicator hS, Measure.integral_compProd (hi.indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change _ = g x * ∫ p in A, f (p t) ∂κ x
  rw [← integral_indicator hA, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ A <;> simp [hp, Set.indicator]

/-- Continuous cutoffs `0 ≤ χ_n ≤ 1`, supported inside the open set `U` and equal to `1` at each
point of `U` for large `n`. -/
private theorem ljdual_exists_cutoffs {U : Set (Vec d)} (hU : IsOpen U) (hne : Uᶜ.Nonempty) :
    ∃ χ : ℕ → (Vec d →ᵇ ℝ), (∀ n, tsupport (χ n) ⊆ U) ∧ (∀ n x, ‖χ n x‖ ≤ 1) ∧
      ∀ x ∈ U, ∀ᶠ n in atTop, χ n x = 1 := by
  let c (n : ℕ) (x : Vec d) : ℝ := min 1 (max 0 ((n + 1) * Metric.infDist x Uᶜ - 1))
  have hc (n : ℕ) : Continuous (c n) :=
    continuous_const.min (continuous_const.max
      ((continuous_const.mul (Metric.continuous_infDist_pt _)).sub continuous_const))
  have hb (n : ℕ) (x : Vec d) : ‖c n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  refine ⟨fun n ↦ .ofNormedAddCommGroup (c n) (hc n) 1 (hb n), fun n ↦ ?_, hb,
    fun x hx ↦ ?_⟩
  · have hsub : Function.support (c n) ⊆ {x | 1 ≤ (n + 1) * Metric.infDist x Uᶜ} := by
      intro x hx
      by_contra h
      have h' : (n + 1) * Metric.infDist x Uᶜ - 1 ≤ 0 := by
        have := not_le.1 (show ¬ 1 ≤ (n + 1) * Metric.infDist x Uᶜ from h)
        linarith
      exact hx (by simp [c, max_eq_left h'])
    refine (closure_minimal hsub (isClosed_le continuous_const
      (continuous_const.mul (Metric.continuous_infDist_pt _)))).trans fun x hx ↦ ?_
    by_contra h
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)
    have h1 : (1 : ℝ) ≤ (n + 1) * Metric.infDist x Uᶜ := hx
    rw [h0, mul_zero] at h1
    exact not_lt.2 h1 one_pos
  · have hpos : 0 < Metric.infDist x Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 hx)
    have ht : Tendsto (fun n : ℕ ↦ (n + 1) * Metric.infDist x Uᶜ) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hpos
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    have : (1 : ℝ) ≤ (n + 1) * Metric.infDist x Uᶜ - 1 := by linarith
    exact min_eq_left (this.trans (le_max_right _ _))

/-- Two finite measures on pairs of points of the open set `U` agree if they give the same
integrals to the products of continuous functions supported in `U`. -/
private theorem ljdual_measure_ext {U : Set (Vec d)} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (P Q : Measure (Vec d × Vec d)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ z ∂P, z.1 ∈ U ∧ z.2 ∈ U) (hQ : ∀ᵐ z ∂Q, z.1 ∈ U ∧ z.2 ∈ U)
    (h : ∀ g f : Vec d →ᵇ ℝ, tsupport g ⊆ U → tsupport f ⊆ U →
      ∫ z, g z.1 * f z.2 ∂P = ∫ z, g z.1 * f z.2 ∂Q) :
    P = Q := by
  obtain ⟨χ, hsupp, hbound, hone⟩ := ljdual_exists_cutoffs hU hne
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun a b ↦ ?_
  have hlim : ∀ R : Measure (Vec d × Vec d), IsFiniteMeasure R →
      (∀ᵐ z ∂R, z.1 ∈ U ∧ z.2 ∈ U) →
      Tendsto (fun n ↦ ∫ z, (a * χ n) z.1 * (b * χ n) z.2 ∂R) atTop
        (𝓝 (∫ z, a z.1 * b z.2 ∂R)) := by
    intro R _ hR
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖a‖ * ‖b‖) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ ?_) ?_
    · exact (((a * χ n).continuous.comp continuous_fst).mul
        ((b * χ n).continuous.comp continuous_snd)).aestronglyMeasurable
    · have hm (c : Vec d →ᵇ ℝ) (x : Vec d) : ‖(c * χ n) x‖ ≤ ‖c‖ := by
        rw [BoundedContinuousFunction.mul_apply, norm_mul]
        exact (mul_le_mul (c.norm_coe_le_norm x) (hbound n x) (norm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_one _)
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hm a _) (hm b _) (norm_nonneg _) (norm_nonneg _))
    · filter_upwards [hR] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone _ hz.1, hone _ hz.2] with n h1 h2
      simp [h1, h2]
  have hs (c : Vec d →ᵇ ℝ) (n : ℕ) : tsupport (c * χ n) ⊆ U :=
    (tsupport_mul_subset_right (f := c) (g := χ n)).trans (hsupp n)
  exact tendsto_nhds_unique (hlim P ‹_› hP)
    ((hlim Q ‹_› hQ).congr fun n ↦ (h _ _ (hs a n) (hs b n)).symm)

/-- **Proposition 4.4(c) on an axis-parallel cube** (`e.process.duality`): for `ω ∈ Ω_♮`,
nonnegative Borel `φ, ψ` and `t ≥ 0`,
`∫_U ψ(x) 𝔼^x_ω[φ(X_t) 1_{t<T(U)}] dx = ∫_U φ(x) 𝔼^x_{−ω}[ψ(X_t) 1_{t<T(U)}] dx`. -/
theorem ljdual_axis (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m : ℤ)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ ψ : Vec d → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ) (t : ℝ≥0) :
    let U : Set (Vec d) := openCube z r
    let alive : Set (ContinuousPath (Vec d)) := {p | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}
    ∫⁻ x in U, ψ x * ∫⁻ p, alive.indicator (fun p ↦ φ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure =
      ∫⁻ x in U, φ x * ∫⁻ p, alive.indicator (fun p ↦ ψ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
  intro U alive
  have : NeZero d := ⟨by omega⟩
  set j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ with hj
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  rw [ljnegs_cutoffDiffusion_eq_livePathLawFor hd hγ ν m hω,
    ljnegs_cutoffDiffusion hd hγ ν m hω, ← hj]
  set L := Viscous.livePathLawFor hd hγ j ν with hLdef
  set L' := Viscous.livePathLawFor hd hγ (Resolvent.killedNegateSample j) ν with hL'def
  have hU : IsOpen U := (Resolvent.killed_openCube_domain z r).isOpen
  have : IsFiniteMeasure (volume.restrict U) :=
    (Resolvent.killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  have hne : Uᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    have : volume U < ⊤ := by
      rw [← Measure.restrict_apply_self]
      exact measure_lt_top _ _
    rw [h, measure_univ_of_isAddLeftInvariant] at this
    exact lt_irrefl _ this
  have halive : MeasurableSet alive :=
    measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU)
  have hmeas : ∀ i : OmegaReg d γ,
      Measurable fun x ↦ (Viscous.livePathLawFor hd hγ i ν x).toMeasure := fun i ↦ by
    obtain ⟨K, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hγ i ν).1
    exact measurable_subtype_coe.comp hK.1
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) := ⟨fun x ↦ (L x).toMeasure, hmeas _⟩
  let κ' : Kernel (Vec d) (ContinuousPath (Vec d)) := ⟨fun x ↦ (L' x).toMeasure, hmeas _⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ (L x).2⟩
  have : IsMarkovKernel κ' := ⟨fun x ↦ (L' x).2⟩
  set P := ljdual_pairs κ (volume.restrict U) alive t with hP
  set Q := ljdual_pairs κ' (volume.restrict U) alive t with hQ
  have hsupp : ∀ (ρ : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel ρ],
      ∀ᵐ y ∂ljdual_pairs ρ (volume.restrict U) alive t, y.1 ∈ U ∧ y.2 ∈ U := by
    intro ρ _
    have hs : MeasurableSet {y : Vec d × Vec d | y.1 ∈ U ∧ y.2 ∈ U} :=
      (hU.measurableSet.preimage measurable_fst).inter
        (hU.measurableSet.preimage measurable_snd)
    rw [ljdual_pairs, ae_map_iff (ljdual_measurable_eval t).aemeasurable hs,
      ae_restrict_iff' (MeasurableSet.univ.prod halive),
      Measure.ae_compProd_iff
        (p := fun y : Vec d × ContinuousPath (Vec d) ↦
          y ∈ Set.univ ×ˢ alive → y.1 ∈ U ∧ y.2 t ∈ U)
        ((MeasurableSet.univ.prod halive).imp (hs.preimage (ljdual_measurable_eval t)))]
    filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with x hx
    exact ae_of_all _ fun p hp ↦ ⟨hx, ContinuousPath.mem_of_lt_exitTime U p t hp.2⟩
  have hswap : P = Q.map Prod.swap := by
    refine ljdual_measure_ext hU hne _ _ (hsupp κ) ?_ fun g f hg hf ↦ ?_
    · refine (ae_map_iff measurable_swap.aemeasurable
        ((hU.measurableSet.preimage measurable_fst).inter
          (hU.measurableSet.preimage measurable_snd))).2 ?_
      exact (hsupp κ').mono fun y hy ↦ And.symm hy
    · rw [integral_map measurable_swap.aemeasurable (f := fun y : Vec d × Vec d ↦ g y.1 * f y.2)
        ((g.continuous.comp continuous_fst).mul
          (f.continuous.comp continuous_snd)).aestronglyMeasurable]
      have h1 : ∫ y, g (Prod.swap y).1 * f (Prod.swap y).2 ∂Q = ∫ y, f y.1 * g y.2 ∂Q :=
        integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
      rw [h1, hP, hQ, ljdual_integral_pairs κ _ halive t g f,
        ljdual_integral_pairs κ' _ halive t f g]
      exact Invariance.diss_killed_cube_duality hd hγ j ν z hr t f g hf hg
  have hF : Measurable fun y : Vec d × Vec d ↦ ψ y.1 * φ y.2 :=
    (hψ.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hmul : ∀ (a b : Vec d → ℝ≥0∞), Measurable b → ∀ (x : Vec d)
      (ρ : Measure (ContinuousPath (Vec d))),
      ∫⁻ p, alive.indicator (fun p ↦ a x * b (p t)) p ∂ρ =
        a x * ∫⁻ p, alive.indicator (fun p ↦ b (p t)) p ∂ρ := by
    intro a b hb x ρ
    rw [← lintegral_const_mul (a x) (f := alive.indicator fun p ↦ b (p t))
      ((hb.comp (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable).indicator halive)]
    exact lintegral_congr fun p ↦ Set.indicator_const_mul alive (fun p ↦ b (p t)) (a x) p
  calc ∫⁻ x in U, ψ x * ∫⁻ p, alive.indicator (fun p ↦ φ (p t)) p ∂(L x).toMeasure
      = ∫⁻ y, ψ y.1 * φ y.2 ∂P := by
        rw [hP, ljdual_lintegral_pairs κ _ halive t hF]
        exact lintegral_congr fun x ↦ (hmul ψ φ hφ x _).symm
    _ = ∫⁻ y, ψ y.2 * φ y.1 ∂Q := by
        rw [hswap, lintegral_map hF measurable_swap]
        rfl
    _ = ∫⁻ x in U, φ x * ∫⁻ p, alive.indicator (fun p ↦ ψ (p t)) p ∂(L' x).toMeasure := by
        rw [hQ, ljdual_lintegral_pairs κ' _ halive t
          (F := fun y ↦ ψ y.2 * φ y.1) ((hψ.comp measurable_snd).mul (hφ.comp measurable_fst))]
        refine lintegral_congr fun x ↦ ?_
        simp only [mul_comm (ψ _) (φ x)]
        exact hmul φ ψ hψ x _

end LagrangianIntermittency.Process
