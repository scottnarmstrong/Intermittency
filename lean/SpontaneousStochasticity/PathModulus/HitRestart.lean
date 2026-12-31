module

public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.PathModulus.Hitting
import Mathlib.MeasureTheory.Measure.Prod

/-! # The law of the future at the first hit of a point -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- On hitting the target by the horizon, restart at the target. -/
theorem pointHit_measure_restart {d : ℕ} {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x y : Vec d) (T : ℝ≥0) (E : Set (ContinuousPath (Vec d))) (hE : MeasurableSet E) :
    let τ := ContinuousPath.exitTimeTop ({y}ᶜ : Set (Vec d))
    let S (w : ContinuousPath (Vec d)) := ContinuousPath.shift ((τ w).untopD 0) w
    (L x).toMeasure (ContinuousPath.hitsSetBy T {y} ∩ S ⁻¹' E) =
      (L x).toMeasure (ContinuousPath.hitsSetBy T {y}) * (L y).toMeasure E := by
  intro τ S
  let U := ({y}ᶜ : Set (Vec d))
  let μ := (L x).toMeasure
  let A := ContinuousPath.hitsSetBy T {y}
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ := pointHit_isStoppingTime y
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hA : A = {w | τ w ≤ (T : WithTop ℝ≥0)} := by
    ext w
    change w ∈ ContinuousPath.hitsSetBy T {y} ↔ ContinuousPath.exitTime U w ≤ (T : ℝ≥0∞)
    simpa only [U, compl_compl] using (ContinuousPath.exitTime_le_iff_mem_hitsSetBy U hU T w).symm
  have hAτ : MeasurableSet[hτ.measurableSpace] A := by
    rw [hA]
    exact hτ.measurableSet_le' T
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hAτ
  have hfin {w : ContinuousPath (Vec d)} (hw : w ∈ A) : τ w < ⊤ := by
    rw [hA] at hw
    exact (show τ w ≤ (T : WithTop ℝ≥0) from hw).trans_lt (WithTop.coe_lt_top T)
  have htime {w : ContinuousPath (Vec d)} (hw : w ∈ A) :
      (↑((τ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0) = τ w := by
    cases hwτ : τ w with
    | top => exact ((lt_irrefl _) (hwτ ▸ hfin hw)).elim
    | coe u => rw [WithTop.untopD_coe]
  have hhit {w : ContinuousPath (Vec d)} (hw : w ∈ A) : w ((τ w).untopD 0) = y := by
    let a := (τ w).untopD 0
    have hτ' : (a : ℝ≥0∞) = ContinuousPath.exitTime U w := by
      change ((a : ℝ≥0) : WithTop ℝ≥0) = τ w
      exact htime hw
    obtain ⟨u, hu⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy U hU a w).mp hτ'.ge
    have huout : w u.1 ∉ U := by simpa only [Set.mem_compl_iff, U, not_not] using hu
    have hle := ContinuousPath.exitTime_le_of_notMem U w u.1 huout
    rw [← hτ', ENNReal.coe_le_coe] at hle
    have hEq : u.1 = a := le_antisymm u.2 hle
    have huy : w u.1 = y := by simpa only [U, compl_compl, mem_singleton_iff] using hu
    exact (congrArg (fun t : ℝ≥0 => w t) hEq).symm.trans huy
  have hevents : A ∩ {w | τ w < ⊤} = A := inter_eq_left.mpr fun _ hw => hfin hw
  have hRestart := hM.2.2.2.2 x τ hτ A hAτ
  change (μ.restrict (A ∩ {w | τ w < ⊤})).map S =
    (μ.restrict (A ∩ {w | τ w < ⊤})).bind (fun w => (L (w ((τ w).untopD 0))).toMeasure) at hRestart
  rw [hevents] at hRestart
  have hmap := congrArg (fun μ' : Measure (ContinuousPath (Vec d)) => μ' E) hRestart
  change ((μ.restrict A).map S) E =
    ((μ.restrict A).bind (fun w => (L (w ((τ w).untopD 0))).toMeasure)) E at hmap
  have hS : Measurable S := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have hKernel : Measurable (fun w : ContinuousPath (Vec d) => (L (w ((τ w).untopD 0))).toMeasure) :=
    measurable_subtype_coe.comp (hM.1.comp (ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ))
  rw [Measure.map_apply hS hE, Measure.restrict_apply (hS hE), inter_comm,
    Measure.bind_apply hE hKernel.aemeasurable] at hmap
  change μ (A ∩ S ⁻¹' E) = μ A * (L y).toMeasure E
  rw [hmap, lintegral_congr_ae ((ae_restrict_mem hAm).mono (fun w hw => by rw [hhit hw])),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]

end SpontaneousStochasticity.PathModulus
