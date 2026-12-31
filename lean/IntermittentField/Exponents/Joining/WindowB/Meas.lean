module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Exponents.Oscillation.Limit.Meas
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Weighted.Defs.Maximal

import AnomalousScaling.Model.Core.Facts

/-!
# Joining, Step 1: measurability of the two random variables of (e.ex.window)

`ω ↦ S^♭_w(ω)` (`exjwin_measurable_flat`) and `ω ↦ M(U; u^ν_0[ξ](ω))^p` (`exjwin_measurable_osc`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

theorem exjwin_measurable_flat {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ}
    (w : Window d) (hn : n + 2 ≤ w.scale) (hp : 0 ≤ p) :
    Measurable (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) :=
  measurable_flatObservable (mΩ := MeasurableSpace.pi) M.nu_pos (sigmaBar M) Cδ e' hn hp
    fun l _ x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)

theorem exjwin_measurable_osc {d : ℕ} [NeZero d] (M : ABKModel d) (x : Vec d) (l : ℤ) (ξ : Vec d) (p : ℝ)
    (hU : cube x l ⊆ cube 0 0) :
    Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (cubeOscillation (cube x l) l
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p := by
  have hdom := cube_isDomain x l
  have hpos : 0 < (volume (cube x l)).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  exact (ENNReal.measurable_ofReal.comp (exosc_measurable_oscillation (measurableSet_cube _ _) hdom.2.1 hpos
    hU ξ l ⟨M.nu, M.nu_pos⟩)).pow_const p

theorem exjwin_union_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure (α × β))
    (P : Measure α) (hmap : μ.map Prod.fst = P) (G : Set α) (E : Set (α × β)) {a b : ℝ≥0∞}
    (hG : P Gᶜ ≤ a) (hE : μ E ≤ b) : μ ({q | q.1 ∈ Gᶜ} ∪ E) ≤ a + b :=
  (measure_union_le _ _).trans (add_le_add (((Measure.le_map_apply measurable_fst.aemeasurable Gᶜ).trans_eq
    (by rw [hmap])).trans hG) hE)

end IntermittentField
