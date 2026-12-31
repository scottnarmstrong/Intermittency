module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-!
# The Markov property of the cutoff diffusion at a deterministic time

`sections/10-invariance.tex:25, :81`, `11:51`, `12:12`, `13:55` ("Markov property (Proposition
4.4(a))"): restarting `𝖯^x_ω` at a deterministic time `t`, on the event `{t < T(U)}`, with an
`ℱ_t`-measurable multiplier. On `Ω_♮` the family is SS's strong Markov viscous family; off `Ω_♮` it
consists of constant paths, for which the restart identity is trivial.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The laws `x ↦ 𝖯^x_ω` form a measurable family for every sample `ω`. -/
theorem llmarkov_measurable_kernel (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) :
    Measurable (fun x : Vec d ↦ (cutoffDiffusion hd hγ ν m ω x).toMeasure) := by
  by_cases hω : ω ∈ OmegaReg d γ
  · obtain ⟨K, hK⟩ := (((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1).1
    exact measurable_subtype_coe.comp hK.1
  · simp only [(cutoffDiffusion_spec hd hγ ν m ω).2 hω]
    exact Measure.measurable_dirac.comp
      (ContinuousMap.continuous_const' (X := NNReal)).measurable

/-- The restart identity of the cutoff diffusion at a deterministic time `t`, as an identity of
measures: on `A ∩ {t < T(U)}` (`A ∈ ℱ_t`), the law of the shifted path is the mixture of the laws
started at `X_t`. -/
theorem llmarkov_restart_measure (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    (t : ℝ≥0) {A : Set (ContinuousPath (Vec d))}
    (hA : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] A) :
    ((cutoffDiffusion hd hγ ν m ω x).toMeasure.restrict A).map (ContinuousPath.shift t) =
      ((cutoffDiffusion hd hγ ν m ω x).toMeasure.restrict A).bind
        (fun w ↦ (cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) := by
  have hm := ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t
  by_cases hω : ω ∈ OmegaReg d γ
  · obtain ⟨K, hK⟩ := (((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1).1
    have e := hK.2.2.2.2 x (fun _ ↦ (t : WithTop NNReal)) (isStoppingTime_const _ _) A (by
      rw [IsStoppingTime.measurableSpace_const]; exact hA)
    simpa only [WithTop.coe_lt_top, Set.ofPred_true, Set.inter_univ, WithTop.untopD_coe] using e
  · have hL (y : Vec d) : (cutoffDiffusion hd hγ ν m ω y).toMeasure =
        Measure.dirac (ContinuousMap.const NNReal y) := by
      rw [(cutoffDiffusion_spec hd hγ ν m ω).2 hω y]; rfl
    have hsh : ContinuousPath.shift t (ContinuousMap.const NNReal x : ContinuousPath (Vec d)) =
        ContinuousMap.const NNReal x := by ext; rfl
    have hk : Measurable (fun w : ContinuousPath (Vec d) ↦
        (cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) :=
      (llmarkov_measurable_kernel hd hγ ν m ω).comp (ContinuousPath.measurable_coordinateProcess t)
    simp only [hL] at hk ⊢
    classical
    rw [restrict_dirac' (hm A hA)]
    by_cases h : (ContinuousMap.const NNReal x : ContinuousPath (Vec d)) ∈ A
    · simp only [h, ite_true]
      rw [Measure.map_dirac' (ContinuousPath.measurable_shift_fixed t), hsh,
        Measure.dirac_bind hk]
      rfl
    · simp [h]

/-- **Markov property at a deterministic time** (Proposition 4.4(a), `10:25`, `10:81`, `11:51`,
`12:12`, `13:55`): on `{t < T(U)}`, with an `ℱ_t`-measurable multiplier `G`, the shifted path
`F(X_{t+·})` may be replaced by its restart expectation `𝔼^{X_t}_ω F`. -/
theorem llmarkov_restart (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (t : ℝ≥0) {G : ContinuousPath (Vec d) → ℝ≥0∞}
    (hG : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] G)
    {F : ContinuousPath (Vec d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * F (ContinuousPath.shift t w)) w ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure =
      ∫⁻ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  set S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  have hm := ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU t
  have hk := llmarkov_measurable_kernel hd hγ ν m ω
  have hsh := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  have hH : Measurable fun w : ContinuousPath (Vec d) ↦
      ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure :=
    (Measurable.lintegral_kernel (κ := (⟨_, hk⟩ : Kernel (Vec d) (ContinuousPath (Vec d)))) hF).comp
      (ContinuousPath.measurable_coordinateProcess t)
  have hkt : Measurable fun w : ContinuousPath (Vec d) ↦
      (cutoffDiffusion hd hγ ν m ω (w t)).toMeasure :=
    hk.comp (ContinuousPath.measurable_coordinateProcess t)
  have hFs : Measurable fun w ↦ F (ContinuousPath.shift t w) := hF.comp hsh
  have hmeas (A : Set (ContinuousPath (Vec d)))
      (hA : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] A) :
      MeasurableSet A := hm A hA
  have hbase (A : Set (ContinuousPath (Vec d)))
      (hA : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] A) (c : ℝ≥0∞)
      {X : ContinuousPath (Vec d) → ℝ≥0∞} (hX : Measurable X) :
      ∫⁻ w, S.indicator (fun w ↦ A.indicator (fun _ ↦ c) w * X w) w ∂μ =
        c * ∫⁻ w, X w ∂μ.restrict (A ∩ S) := by
    rw [← lintegral_const_mul c hX, ← lintegral_indicator (hmeas _ (hA.inter hS))]
    refine lintegral_congr fun w ↦ ?_
    by_cases h1 : w ∈ A <;> by_cases h2 : w ∈ S <;> simp [h1, h2, Set.indicator]
  have hrestart (A : Set (ContinuousPath (Vec d)))
      (hA : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] A) :
      ∫⁻ w, F (ContinuousPath.shift t w) ∂μ.restrict (A ∩ S) =
        ∫⁻ w, ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure ∂μ.restrict (A ∩ S) := by
    rw [← lintegral_map hF hsh,
      llmarkov_restart_measure hd hγ ν m ω x t (hA.inter hS),
      Measure.lintegral_bind hkt.aemeasurable hF.aemeasurable]
  refine @Measurable.ennreal_induction _ (ContinuousPath.canonicalFiltration (alpha := Vec d) t)
    (fun G ↦ ∫⁻ w, S.indicator (fun w ↦ G w * F (ContinuousPath.shift t w)) w ∂μ =
      ∫⁻ w, S.indicator (fun w ↦ G w * ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w
        ∂μ) ?_ ?_ ?_ G hG
  · intro c A hA
    rw [hbase A hA c hFs, hbase A hA c hH, hrestart A hA]
  · intro f g _ hf hg ihf ihg
    have hf' := hf.mono hm le_rfl
    have hg' := hg.mono hm le_rfl
    have e (X : ContinuousPath (Vec d) → ℝ≥0∞) (w : ContinuousPath (Vec d)) :
        S.indicator (fun w ↦ (f + g) w * X w) w =
          S.indicator (fun w ↦ f w * X w) w + S.indicator (fun w ↦ g w * X w) w := by
      by_cases h : w ∈ S <;> simp [h, add_mul]
    simp only [e]
    have m1 : Measurable fun w ↦ S.indicator (fun w ↦ f w * F (ContinuousPath.shift t w)) w :=
      (hf'.mul hFs).indicator (hmeas S hS)
    have m2 : Measurable fun w ↦ S.indicator (fun w ↦ f w *
        ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w :=
      (hf'.mul hH).indicator (hmeas S hS)
    rw [lintegral_add_left m1, ihf, ihg, lintegral_add_left m2]
  · intro f hfm hmono ih
    have hfm' (n : ℕ) := (hfm n).mono hm le_rfl
    have e (X : ContinuousPath (Vec d) → ℝ≥0∞) (w : ContinuousPath (Vec d)) :
        S.indicator (fun w ↦ (⨆ n, f n w) * X w) w = ⨆ n, S.indicator (fun w ↦ f n w * X w) w := by
      by_cases h : w ∈ S <;> simp [h, ENNReal.iSup_mul]
    have hmo (X : ContinuousPath (Vec d) → ℝ≥0∞) :
        Monotone fun n w ↦ S.indicator (fun w ↦ f n w * X w) w := fun a b hab w ↦ by
      by_cases h : w ∈ S <;> simp [h, mul_le_mul_left (hmono hab w)]
    simp only [e]
    have m1 (n : ℕ) : Measurable fun w ↦
        S.indicator (fun w ↦ f n w * F (ContinuousPath.shift t w)) w :=
      ((hfm' n).mul hFs).indicator (hmeas S hS)
    have m2 (n : ℕ) : Measurable fun w ↦ S.indicator (fun w ↦ f n w *
        ∫⁻ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w :=
      ((hfm' n).mul hH).indicator (hmeas S hS)
    rw [lintegral_iSup m1 (hmo _), lintegral_iSup m2 (hmo _)]
    exact iSup_congr ih


/-- Pathwise form of the semigroup identity: `1_{t+s<T(U)} φ(X_{t+s}) = 1_{t<T(U)} ·
(1_{s<T(U)} φ(X_s)) ∘ θ_t` (`exitTime_shift_add`). -/
theorem llmarkov_indicator_add {β : Type*} [Zero β] (U : Set (Vec d)) (t s : ℝ≥0) (φ : Vec d → β)
    (w : ContinuousPath (Vec d)) :
    {w | ((t + s : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ φ (w (t + s))) w =
      {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ φ (w s))
          (ContinuousPath.shift t w)) w := by
  by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime U w
  · have e := ContinuousPath.coe_add_lt_exitTime_iff U w t s
    simp only [hw, true_and] at e
    by_cases hs : (s : ℝ≥0∞) < ContinuousPath.exitTime U (ContinuousPath.shift t w)
    · simp only [Set.indicator, Set.mem_ofPred_eq, e.2 hs, hs, hw, ite_true]
      rfl
    · simp only [Set.indicator, Set.mem_ofPred_eq, hs, hw, ite_true, ite_false, e]
  · have : ¬ ((t + s : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w := fun h ↦
      hw (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr le_self_add) h)
    simp only [Set.indicator, Set.mem_ofPred_eq, hw, this, ite_false]

end LagrangianIntermittency.Process
