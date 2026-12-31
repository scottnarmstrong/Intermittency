module

public import IntermittentField.Frozen.Defs.designPairLaw
import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Common.DesignTuple

/-! Proof of the theorem `IntermittentField.isProbabilityMeasure_designPairLaw` (`sections/01-statements.tex:503`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem isProbabilityMeasure_designPairLaw {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (hs : D.ambient + 2 ≤ s) : IsProbabilityMeasure (designPairLaw M D s hs) := by
  classical
  have := neZero_of_model M
  have : Fintype (cellIndex d D.ambient (s - 2)) := (finite_cellIndex d _ _).fintype
  have : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) :=
    fun j ↦ (finite_cellIndex d _ _).fintype
  have h0 : (0 : Fin d → ℤ) ∈ cellIndex d D.ambient (s - 2) :=
    mem_openCubeSet_originCube_iff.2 fun i ↦ by
      have := zpow_pos (by norm_num : (0 : ℝ) < 3) (s - 2)
      simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
      constructor <;> linarith
  have hcard : (Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (cellIndex d D.ambient (s - 2)) := ⟨⟨0, h0⟩⟩
    exact_mod_cast Nat.card_pos.ne'
  constructor
  simp only [designPairLaw, Measure.sum_fintype, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul]
  have hmap : ∀ (x : cellIndex d D.ambient (s - 2))
      (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient),
      ((M.P.toMeasure.prod M.P.toMeasure).map fun ω ↦
      ((fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω.1),
       (fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω.2))) Set.univ = 1 := fun x T ↦ by
    rw [Measure.map_apply ?_ MeasurableSet.univ]
    · simp
    · exact ((measurable_designTuple M D s hs x T).comp measurable_fst).prodMk
        ((measurable_designTuple M D s hs x T).comp measurable_snd)
  have hsum : ∑ T, D.law T = 1 := by rw [← D.law.tsum_coe, tsum_fintype]
  simp only [hmap, mul_one, hsum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card] at hcard ⊢
  exact ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)

end IntermittentField.Provider
