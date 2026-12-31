module

public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
import IntermittentField.Frozen.designAverage_eq_integral_designLaw
import IntermittentField.Frozen.isProbabilityMeasure_designPairLaw
import IntermittentField.Propagation.Law.Time

/-! # The laws of one and two copies on `Fin N → Fin r → Mat d`

`pglawOne M D s` is `designLaw M D s` and `pglawTwo M D s` is `designPairLaw M D s`, as measures on the
tuples `Fin 1 → Fin r → Mat d`, `Fin 2 → Fin r → Mat d` on which the semigroup `𝒫` acts (the Dirac mass
at `0` for `s < n_* + 2`, so that they are probability measures for every `s`). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

/-- `designLaw` as a law on the tuples with `N = 1` copy. -/
@[expose] noncomputable def pglawOne (M : ABKModel d) (D : Design d r) (s : ℤ) :
    Measure (Fin 1 → Fin r → Mat d) :=
  if hs : D.ambient + 2 ≤ s then (designLaw M D s hs).map (fun U _ ↦ U) else Measure.dirac 0

/-- `designPairLaw` as a law on the tuples with `N = 2` copies. -/
@[expose] noncomputable def pglawTwo (M : ABKModel d) (D : Design d r) (s : ℤ) :
    Measure (Fin 2 → Fin r → Mat d) :=
  if hs : D.ambient + 2 ≤ s then (designPairLaw M D s hs).map (fun U ↦ ![U.1, U.2]) else Measure.dirac 0

theorem pglawOne_measurable : Measurable (fun (U : Fin r → Mat d) (_ : Fin 1) ↦ U) :=
  Measurable.of_eval fun _ ↦ measurable_id

theorem pglawTwo_measurable :
    Measurable (fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦ (![U.1, U.2] : Fin 2 → Fin r → Mat d)) :=
  measurable_pi_iff.2 fun i ↦ by fin_cases i <;> simp [measurable_fst, measurable_snd]

instance pglawOne_prob (M : ABKModel d) (D : Design d r) (s : ℤ) : IsProbabilityMeasure (pglawOne M D s) := by
  unfold pglawOne
  split_ifs with hs
  · have := (designAverage_eq_integral_designLaw M D s hs 0).1
    exact (Measure.isProbabilityMeasure_map_iff pglawOne_measurable.aemeasurable).2 this
  · infer_instance

instance pglawTwo_prob (M : ABKModel d) (D : Design d r) (s : ℤ) : IsProbabilityMeasure (pglawTwo M D s) := by
  unfold pglawTwo
  split_ifs with hs
  · have := isProbabilityMeasure_designPairLaw M D s hs
    exact (Measure.isProbabilityMeasure_map_iff pglawTwo_measurable.aemeasurable).2 this
  · infer_instance

theorem pglawOne_integral (M : ABKModel d) (D : Design d r) {s : ℤ} (hs : D.ambient + 2 ≤ s)
    {g : (Fin 1 → Fin r → Mat d) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂pglawOne M D s = ∫ U, g (fun _ ↦ U) ∂designLaw M D s hs := by
  simp only [pglawOne, hs, ↓reduceDIte]
  exact integral_map pglawOne_measurable.aemeasurable (pglaw_measurable hg).aestronglyMeasurable

theorem pglawTwo_integral (M : ABKModel d) (D : Design d r) {s : ℤ} (hs : D.ambient + 2 ≤ s)
    {g : (Fin 2 → Fin r → Mat d) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂pglawTwo M D s = ∫ U, g ![U.1, U.2] ∂designPairLaw M D s hs := by
  simp only [pglawTwo, hs, ↓reduceDIte]
  exact integral_map pglawTwo_measurable.aemeasurable (pglaw_measurable hg).aestronglyMeasurable

end IntermittentField
