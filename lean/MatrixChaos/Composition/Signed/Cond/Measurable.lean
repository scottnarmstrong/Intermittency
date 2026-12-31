module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.compE
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Frozen.measurable_compSigma_compE
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Measurability and independence for the conditioning on `𝓕_s`

`sections/07-pf-composition.tex:28`: `φ_{s,t}(y)` is `𝓕_{s,t}`-measurable, hence independent of `𝓕_s`;
`Y_s(y)` is `𝓕_s`-measurable and jointly measurable in `(ω, y)` because it is continuous in `y`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Carathéodory: continuous in the point and measurable in `ω` for a σ-algebra `m` gives joint
measurability for `m ⊗ Borel`. -/
theorem measurable_prod_of_continuous {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]
    {u : Ω → EuclideanSpace ℝ (Fin d) → β} (hc : ∀ ω, Continuous (u ω))
    (hm : ∀ y, Measurable[m] fun ω => u ω y) :
    Measurable[m.prod inferInstance] (Function.uncurry u) :=
  (measurable_uncurry_of_continuous_of_measurable (m := m) (u := fun y ω => u ω y) hc hm).comp
    (@measurable_swap Ω _ m _)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- At a fixed point, `φ_{s,t}(x)` is measurable for the band `𝓕_{s,t}`. -/
theorem measurable_compSigma_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable[compSigma P W s t] (fun ω => φ s t ω x) := by
  refine measurable_compSigma_of_tendstoInMeasure hW (fun n => ?_) (hφ.measurable s t x)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hφ.tendsto_euler s t hst x).2)
  rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
  exact ((hW.isFlowDriver_forward hd hQ s t).measurable_flowEuler_band le_rfl
    (fun _ => mem_Icc_of_mem_gridOn hst)).comp (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure P] in
/-- `Y_s` is `C¹` for every `ω`, as a map into `Fin d → ℝ`. -/
theorem contDiff_compInvFlow (hφ : IsCompFlow P W g φ) (s : ℝ≥0) (ω : Ω) :
    ContDiff ℝ 1 fun y => (compInvFlow φ 0 s ω y : Fin d → ℝ) :=
  (PiLp.contDiff_ofLp (𝕜 := ℝ) ..).comp (hφ.diffeo 0 s zero_le ω).2.2

/-- `Y_s(y)` is jointly measurable for `𝓕_s ⊗ Borel`. -/
theorem measurable_prod_compInvFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W g φ) (hg : Continuous g) (s : ℝ≥0) :
    Measurable[(compSigma P W 0 s).prod inferInstance]
      (fun p : Ω × EuclideanSpace ℝ (Fin d) => compInvFlow φ 0 s p.1 p.2) :=
  measurable_prod_of_continuous (u := fun ω y => compInvFlow φ 0 s ω y) _
    (fun ω => (hφ.diffeo 0 s zero_le ω).2.2.continuous)
    (fun y => (measurable_compSigma_compE hd hQ hW hg hφ (s := 0) (t := s) zero_le y).1)

omit [IsProbabilityMeasure P] in
/-- `φ_{s,t}(y)` is jointly measurable. -/
theorem measurable_prod_compFlow (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => φ s t p.1 p.2) :=
  measurable_prod_of_continuous (u := fun ω y => φ s t ω y) mΩ
    (fun ω => (hφ.diffeo s t hst ω).1.continuous) (fun y => hφ.measurable s t y)

/-- Each entry of `E_s(y)` is jointly measurable. -/
theorem measurable_prod_compE (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W g φ) (hg : Continuous g) (s : ℝ≥0)
    (i j : Fin d) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => compE φ 0 s p.1 p.2 i j) := by
  refine measurable_prod_of_continuous (u := fun ω y => compE φ 0 s ω y i j) mΩ
    (fun ω => ?_) (fun y => ?_)
  · have h := ((contDiff_compInvFlow hφ s ω).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))))
    exact (continuous_apply j).comp h
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_compSigma_compE hd hQ hW hg hφ (s := 0) (t := s) zero_le y).2)
      |>.mono (backFlow_compSigma_le hW 0 s) le_rfl

omit [IsProbabilityMeasure P] in
/-- `φ_{s,t}(y)` is independent of `𝓕_s`, for each `y` and measurable test `h`. -/
theorem indep_comp_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t) (y : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) :
    Indep (MeasurableSpace.comap (fun ω => h (φ s t ω y)) inferInstance)
      (compSigma P W 0 s) P :=
  indep_of_indep_of_le_left (hW.indep_compSigma_bands 0 s t)
    ((hh.comp (measurable_compSigma_compFlow hd hQ hW hφ hst y)).comap_le)

end MatrixChaos
