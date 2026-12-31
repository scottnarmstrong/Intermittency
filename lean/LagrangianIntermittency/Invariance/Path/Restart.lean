module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Process.Markov.Restart
import SpontaneousStochasticity.Tight.DiscountedExit

/-! # The Markov restart for a functional of the past and of the shifted path

`sections/10-clt.tex:108-110` ("by the Markov property at the time `t_{i−1}τ_n`"): an
`ℱ_t`-measurable quantity `V` of the past may be frozen while the shifted path is replaced by a path
restarted at `X_t`. `llmarkov_restart` is the case of a product `G(past) F(shifted path)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- If `∫ H(V(w), u) dP^{X_t(w)}(u)` is bounded by `B` on `{t < T(U)}`, then so is the integral of
`H(V, θ_t)` over that event, `V` being `ℱ_t`-measurable. -/
theorem llclt3_restart_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (t : ℝ≥0) {β : Type*} [MeasurableSpace β] {V : ContinuousPath (Vec d) → β}
    (hV : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] V)
    {H : β × ContinuousPath (Vec d) → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ p, |H p| ≤ C)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w : ContinuousPath (Vec d), (t : ℝ≥0∞) < ContinuousPath.exitTime U w →
      |∫ u, H (V w, u) ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure| ≤ B) :
    |∫ w in {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}, H (V w, ContinuousPath.shift t w)
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure| ≤ B := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  set S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  have hm := ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU t
  have hk := Process.llmarkov_measurable_kernel hd hγ ν m ω
  let κ : Kernel (Vec d × β) (ContinuousPath (Vec d)) :=
    ⟨fun p ↦ (cutoffDiffusion hd hγ ν m ω p.1).toMeasure, hk.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ (cutoffDiffusion hd hγ ν m ω p.1).2⟩
  set W : ContinuousPath (Vec d) → Vec d × β := fun w ↦ (w t, V w) with hW
  have hWt : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] W :=
    (ContinuousPath.measurable_coordinateProcess_canonicalFiltration t).prodMk hV
  have hWm : Measurable W := hWt.mono hm le_rfl
  have hsh := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  have hWs : Measurable fun w ↦ (W w, ContinuousPath.shift t w) := hWm.prodMk hsh
  have hjoint : (μ.restrict S).map (fun w ↦ (W w, ContinuousPath.shift t w)) =
      ((μ.restrict S).map W) ⊗ₘ κ := by
    refine Measure.ext_prod fun {A E} hA hE ↦ ?_
    have hA' : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] (W ⁻¹' A) :=
      hWt hA
    have hAS := hA'.inter hS
    have hkt : Measurable fun w : ContinuousPath (Vec d) ↦
        (cutoffDiffusion hd hγ ν m ω (w t)).toMeasure :=
      hk.comp (ContinuousPath.measurable_coordinateProcess t)
    have e : (fun w ↦ (W w, ContinuousPath.shift t w)) ⁻¹' (A ×ˢ E) =
        ContinuousPath.shift t ⁻¹' E ∩ (W ⁻¹' A) := by
      ext w
      simp [and_comm]
    rw [Measure.map_apply hWs (hA.prod hE), e, Measure.compProd_apply_prod hA hE,
      setLIntegral_map hA (κ.measurable_coe hE) hWm,
      Measure.restrict_apply ((hsh hE).inter (hWm hA)), Set.inter_assoc,
      ← Measure.restrict_apply (hsh hE), ← Measure.map_apply hsh hE,
      Process.llmarkov_restart_measure hd hγ ν m ω x t hAS,
      Measure.bind_apply hE hkt.aemeasurable, Measure.restrict_restrict (hWm hA)]
    rfl
  have hint : Integrable (fun p : (Vec d × β) × ContinuousPath (Vec d) ↦ H (p.1.2, p.2))
      (((μ.restrict S).map W) ⊗ₘ κ) :=
    .of_bound (hH.comp (measurable_fst.snd.prodMk measurable_snd)).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC _)
  have hid : ∫ w in S, H (V w, ContinuousPath.shift t w) ∂μ =
      ∫ w in S, ∫ u, H (V w, u) ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure ∂μ := by
    have h1 : ∫ p, H (p.1.2, p.2) ∂(((μ.restrict S).map W) ⊗ₘ κ) =
        ∫ w in S, H (V w, ContinuousPath.shift t w) ∂μ := by
      rw [← hjoint, integral_map hWs.aemeasurable]
      exact (hH.comp (measurable_fst.snd.prodMk measurable_snd)).aestronglyMeasurable
    rw [← h1, Measure.integral_compProd hint, integral_map hWm.aemeasurable]
    · rfl
    · exact (hH.comp (measurable_fst.snd.prodMk
        measurable_snd)).stronglyMeasurable.integral_kernel_prod_right'
          (κ := κ).aestronglyMeasurable
  rw [hid, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (hm S hS)] with w hw
    exact hB w hw
  · rw [measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_right hB0 measureReal_le_one

end LagrangianIntermittency.Invariance
