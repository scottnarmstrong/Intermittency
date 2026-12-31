module

public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
import SpontaneousStochasticity.Tight.DiscountedExit
import AnomalousScaling.TwoLevel.ChainB.Gagliardo

/-!
# Measurability of the path observables (*Lagrangian intermittency*, Lemma 7.3, 07:76–78)

`𝖬_t`, `𝖬*_t` and `A_t` are jointly measurable functions of a measurable parameter and the path:
`T` is a measurable function of the path, `(s, X) ↦ X_s` is continuous, `A_t` is a Tonelli integral,
and `𝖬*_t` is the supremum of `|𝖬_s|` over countably many `s` since `s ↦ 𝖬_s` is continuous.
-/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling Homogenization
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- `X ↦ t∧T` is measurable. -/
theorem measurable_stoppedTime {U : Set (Vec d)} (hU : IsOpen U) (t : ℝ≥0) :
    Measurable (stoppedTime U t) :=
  (measurable_const.min (ContinuousPath.measurable_exitTime U hU)).ennreal_toNNReal

/-- `X ↦ X_{t∧T}` is measurable. -/
theorem measurable_eval_stoppedTime {U : Set (Vec d)} (hU : IsOpen U) (t : ℝ≥0) :
    Measurable fun w : ContinuousPath (Vec d) ↦ w (stoppedTime U t w) :=
  continuous_eval.measurable.comp (measurable_id.prodMk (measurable_stoppedTime hU t))

/-- `𝖬_t` is jointly measurable in a measurable parameter and the path. -/
theorem measurable_pathIncrement {S : Type*} [MeasurableSpace S] {U : Set (Vec d)} (hU : IsOpen U)
    {u : S → Vec d → ℝ} (hu : Measurable fun q : S × Vec d ↦ u q.1 q.2) (t : ℝ≥0) :
    Measurable fun q : S × ContinuousPath (Vec d) ↦ pathIncrement U (u q.1) t q.2 :=
  (hu.comp (measurable_fst.prodMk ((measurable_eval_stoppedTime hU t).comp measurable_snd))).sub
    (hu.comp (measurable_fst.prodMk ((ContinuousPath.measurable_coordinateProcess 0).comp
      measurable_snd)))

/-- `A_t` is jointly measurable in a measurable parameter and the path (Tonelli). -/
theorem measurable_pathDissipation {S : Type*} [MeasurableSpace S] {U : Set (Vec d)} (hU : IsOpen U)
    (ν : ℝ) {g : S → Vec d → Vec d} (hg : Measurable fun q : S × Vec d ↦ g q.1 q.2) (t : ℝ≥0) :
    Measurable fun q : S × ContinuousPath (Vec d) ↦ pathDissipation U ν (g q.1) t q.2 := by
  classical
  let φ : (S × ContinuousPath (Vec d)) × ℝ → ℝ≥0∞ := fun z ↦
    if 0 ≤ z.2 ∧ z.2 < (stoppedTime U t z.1.2 : ℝ) then
      ENNReal.ofReal (2 * ν * vecNormSq (g z.1.1 (z.1.2 z.2.toNNReal))) else 0
  have hev : Measurable fun z : (S × ContinuousPath (Vec d)) × ℝ ↦ z.1.2 z.2.toNNReal :=
    continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  have hφ : Measurable φ := by
    refine Measurable.ite ?_ ?_ measurable_const
    · refine (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ?_)
      exact measurable_coe_nnreal_real.comp ((measurable_stoppedTime hU t).comp
        (measurable_snd.comp measurable_fst))
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (TwoLevel.chain_continuous_vecNormSq.measurable.comp
          (hg.comp ((measurable_fst.comp measurable_fst).prodMk hev))))
  have h := hφ.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have e : (fun q : S × ContinuousPath (Vec d) ↦ pathDissipation U ν (g q.1) t q.2) =
      fun z ↦ ∫⁻ y, φ (z, y) := by
    funext z
    simp only [pathDissipation, φ]
    rw [← lintegral_indicator measurableSet_Ico]
    simp only [Set.indicator, Set.mem_Ico]
  rw [e]
  exact h

/-- The supremum defining `𝖬*_t` is a countable supremum, since `s ↦ 𝖬_s` is continuous. -/
theorem pathMaxIncrement_eq_iSup_rat {U : Set (Vec d)} {u : Vec d → ℝ} (hu : Continuous u) (t : ℝ≥0)
    (w : ContinuousPath (Vec d)) :
    pathMaxIncrement U u t w =
      ⨆ q : ℚ, ENNReal.ofReal |pathIncrement U u (min (q : ℝ).toNNReal t) w| := by
  have hT : Continuous fun s : ℝ≥0 ↦ stoppedTime U s w :=
    ENNReal.continuousOn_toNNReal.comp_continuous
      (ENNReal.continuous_coe.min continuous_const)
      fun s ↦ ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
  have hF : Continuous fun r : ℝ ↦ ENNReal.ofReal |pathIncrement U u (min r.toNNReal t) w| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (((hu.comp (w.continuous.comp hT)).sub continuous_const).comp
        (continuous_real_toNNReal.min continuous_const)))
  have hd' : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hsup := hd'.ciSup' hF
  rw [iSup_range' (fun r : ℝ ↦ ENNReal.ofReal |pathIncrement U u (min r.toNNReal t) w|)] at hsup
  rw [hsup, pathMaxIncrement]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun r ↦ ?_)
  · refine le_iSup_of_le (s : ℝ) ?_
    rw [Real.toNNReal_coe, min_eq_left hs.2]
  · exact le_iSup₂_of_le (min r.toNNReal t) ⟨zero_le, min_le_right _ _⟩ le_rfl

/-- `𝖬*_t` is jointly measurable in a measurable parameter and the path. -/
theorem measurable_pathMaxIncrement {S : Type*} [MeasurableSpace S] {U : Set (Vec d)}
    (hU : IsOpen U) {u : S → Vec d → ℝ} (hu : Measurable fun q : S × Vec d ↦ u q.1 q.2)
    (hc : ∀ s, Continuous (u s)) (t : ℝ≥0) :
    Measurable fun q : S × ContinuousPath (Vec d) ↦ pathMaxIncrement U (u q.1) t q.2 := by
  simp_rw [pathMaxIncrement_eq_iSup_rat (hc _)]
  exact Measurable.iSup fun r ↦ ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_pathIncrement hU hu _))

end LagrangianIntermittency.Paths
