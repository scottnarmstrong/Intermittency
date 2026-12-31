module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import ScalarMultifractal.One.Pair.Coding
import ScalarMultifractal.One.Pair.Balls
import ScalarMultifractal.One.Pair.CellDim
import ScalarMultifractal.Stationary.State.Address

/-! # The dimension of the law of the point of an address (Section 10b.1, Step 5)

Source: `sections/10b-heights.tex:40`. Let `q` be a law on the triadic addresses. If
`-n⁻¹ log₃ q([α|n]) → s` for `q`-almost every `α`, then the law of the point `∑ 3^{-i} α_i` is exact
dimensional of dimension `s`. The comparison of the cells with the balls is that of Section 14.1. -/

public section

open MeasureTheory hiding cylinder
open Filter Topology Set Homogenization MatrixChaos
open PiNat (cylinder mem_cylinder_iff mem_cylinder_iff_eq)
open ScalarMultifractal.One.Pair
open scoped ENNReal

namespace ScalarMultifractal.Stationary

variable {d : ℕ}

variable (q : Measure (ℕ → Digit d)) [IsProbabilityMeasure q]

/-- **The dimension of the law of the point.** -/
theorem isExactDimensional_map_point {s : ℝ} (h : ∀ᵐ α ∂q, Tendsto (fun n : ℕ ↦
    (n : ℝ)⁻¹ * -Real.logb 3 (q.real (cylinder α n))) atTop (𝓝 s)) :
    IsExactDimensional (q.map point) s := by
  have hm : Measurable (point (d := d)) := continuous_point.measurable
  have hset : MeasurableSet {x | lowerLocalDim (q.map point) x = s ∧ upperLocalDim (q.map point) x = s} := by
    have h1 := measurable_localDims (q.map (point (d := d)))
    exact (h1.fst (measurableSet_singleton _)).inter (h1.snd (measurableSet_singleton _))
  refine (ae_map_iff hm.aemeasurable hset).2 ?_
  have h0 := ae_cylinder_ne_zero (⟨q, inferInstance⟩ : ProbabilityMeasure (ℕ → Digit d))
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  filter_upwards [h, ae_localDim_bounds_of_cylinder q h0] with α hα hb
  obtain ⟨h1, h2⟩ := hb (s * Real.log 3 : ℝ) (EReal.tendsto_coe.2 ((hα.mul_const (Real.log 3)).congr fun n ↦ by
    rw [mul_assoc, neg_mul, Real.logb, div_mul_cancel₀ _ hl3.ne']))
  have h3 : (s : EReal) ≤ lowerLocalDim (q.map point) (point α) := EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦
    h1 t (EReal.coe_lt_coe_iff.2 (mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.1 ht) hl3))
  have h4 : upperLocalDim (q.map point) (point α) ≤ (s : EReal) := EReal.le_of_forall_lt_iff_le.1 fun t ht ↦
    h2 t (EReal.coe_lt_coe_iff.2 (mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.1 ht) hl3))
  have h5 : lowerLocalDim (q.map point) (point α) ≤ upperLocalDim (q.map point) (point α) := liminf_le_limsup
  exact ⟨le_antisymm (h5.trans h4) h3, le_antisymm h4 (h3.trans h5)⟩

end ScalarMultifractal.Stationary
