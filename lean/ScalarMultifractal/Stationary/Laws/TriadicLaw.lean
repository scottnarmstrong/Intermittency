module

public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.Coding
public import ScalarMultifractal.Stationary.Laws.Tilt
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cellOf_eq_of_mem
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import ScalarMultifractal.Cells.Family

/-! # The law of the triadic address (Section 10b.1)

Source: `sections/10b-heights.tex:12, 18` and `36`. Let `τ` be a finite measure for which the faces of the
cells are null sets, with `τ(A_*) > 0`. The law `P` of the triadic address of a point with the law
`τ|_{A_*} / τ(A_*)` gives the cylinder of a word the normalized mass of its cell. So the pressure of the words
is the pressure of `τ` on `A_*`, and the normalized measure of a state is the normalized measure `p_Q` of the
visited cell. -/

public section

open MeasureTheory Filter Topology Set PiNat
open Homogenization AnomalousScaling IntermittentField MatrixChaos
open ScalarMultifractal.One.Pair (Digit centre point address cellLaw centre_eq_iff centre_address cellOf_eq_zero
  cube_centre_subset triadicLaw triadicLaw_cylinder map_point_tail_triadicLaw)
open scoped ENNReal

namespace ScalarMultifractal.Stationary

variable {d : ℕ}

variable {τ : Measure (Vec d)} [IsFiniteMeasure τ]
  (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0)

include hτ in
/-- **The normalized measure of a state** is the normalized measure of the visited cell. -/
theorem map_point_condLaw_triadicLaw (h0 : τ (cube 0 (-2)) ≠ 0) {α : ℕ → Digit d} {n : ℕ}
    (hα : (triadicLaw τ h0 : Measure (ℕ → Digit d)) (cylinder α n) ≠ 0) :
    (condLaw (triadicLaw τ h0) α n : Measure (ℕ → Digit d)).map point =
      cellLaw τ (-2 - (n : ℤ)) (centre α n) := by
  rw [condLaw_eq_tail _ hα, map_point_tail_triadicLaw hτ h0 hα]

/-- The cells of `A_*` of the scale `-k - 2` are the cells of the words of length `k`. -/
private theorem sum_cubeCells_eq (k : ℕ) (f : Set (Vec d) → ℝ≥0∞) :
    ∑ Q ∈ cubeCells (0 : Fin d → ℤ) (-2) (-((k : ℤ) + 2)) (by lia), f Q = ∑ v : Fin k → Digit d,
      f (cube (latticePt (-2 - (k : ℤ)) (centre (extendWord v) k)) (-2 - (k : ℤ))) := by
  have hk : -((k : ℤ) + 2) = -2 - (k : ℤ) := by ring
  refine (Finset.sum_nbij (fun v : Fin k → Digit d ↦
    cube (latticePt (-2 - (k : ℤ)) (centre (extendWord v) k)) (-2 - (k : ℤ))) (fun v _ ↦ ?_) ?_ ?_
    fun _ _ ↦ rfl).symm
  · refine Cells.mem_cubeCells_iff_subset.2 ⟨centre (extendWord v) k, by rw [hk], ?_⟩
    rw [TwoLevel.latticePt_zero]
    exact cube_centre_subset _ _
  · intro v _ w _ h
    have h1 := centre_eq_iff.1 (Cells.cube_latticePt_injective _ h)
    rw [← extendWord_restrict v, ← extendWord_restrict w]
    exact funext fun i ↦ h1 i i.2
  · intro Q hQ
    obtain ⟨w, rfl, hw⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
    rw [TwoLevel.latticePt_zero] at hw
    set c := latticePt (-((k : ℤ) + 2)) w
    have hc : c ∈ cube c (-((k : ℤ) + 2)) := Cells.latticePt_mem_cube _ _
    have h1 := centre_address (cellOf_eq_zero (hw hc)) k
    rw [← hk, cellOf_eq_of_mem hc] at h1
    refine ⟨fun i : Fin k ↦ address c i, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    have h2 : centre (extendWord fun i : Fin k ↦ address c i) k = w := by
      rw [← h1, centre_eq_iff]
      intro i hi
      simp [extendWord, hi]
    simp only [h2, ← hk, c]

include hτ in
/-- **The pressure of the words is the pressure of the measure.** -/
theorem tendsto_wordPressure_triadicLaw (h0 : τ (cube 0 (-2)) ≠ 0) {q T : ℝ} (hq : 0 < q)
    (h : Tendsto (fun k : ℕ ↦ partitionExponent τ q (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by lia)) (k + 2)
      (by lia) hq.ne' (cubeCells_nonempty 0 (-2) _ (by lia)) (cubeCells_measurableSet 0 (-2) _ (by lia)))
      atTop (𝓝 (T : EReal))) :
    Tendsto (fun k ↦ wordPressure (triadicLaw τ h0) k q) atTop (𝓝 T) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hat := measure_ne_top τ (cube 0 (-2))
  set a := (τ (cube 0 (-2))).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos h0 hat
  let W (k : ℕ) : ℝ := ∑ v, wordMass (triadicLaw τ h0) k v ^ q
  have hW (k : ℕ) : 0 < W k := sum_wordMass_rpow_pos _ _ _
  have hsum (k : ℕ) : ∑ Q ∈ cubeCells (0 : Fin d → ℤ) (-2) (-((k : ℤ) + 2)) (by lia), τ Q ^ q =
      ENNReal.ofReal (a ^ q * W k) := by
    rw [sum_cubeCells_eq k fun Q ↦ τ Q ^ q, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ ↦
      mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg (wordMass_nonneg _ _ _) _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h4 := triadicLaw_cylinder hτ h0 (extendWord v) k
    rw [← Real.mul_rpow ha0.le (wordMass_nonneg _ _ _), ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg ha0.le (wordMass_nonneg _ _ _)) hq.le, ENNReal.ofReal_mul ha0.le, wordMass, ofReal_measureReal, h4,
      ha, ENNReal.ofReal_toReal hat, ← mul_assoc, ENNReal.mul_inv_cancel h0 hat, one_mul]
  have h5 : Tendsto (fun k : ℕ ↦ -(q * Real.log a + Real.log (W k)) / (((k : ℝ) + 2) * Real.log 3)) atTop (𝓝 T) := by
    refine EReal.tendsto_coe.1 (h.congr fun k ↦ ?_)
    rw [partitionExponent, hsum, ENNReal.log_ofReal_of_pos (mul_pos (Real.rpow_pos_of_pos ha0 q) (hW k)),
      Real.log_mul (Real.rpow_pos_of_pos ha0 q).ne' (hW k).ne', Real.log_rpow ha0, ← EReal.coe_neg, ← EReal.coe_div]
    push_cast
    rfl
  have h6 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h7 := (h5.mul ((h6.const_mul 2).const_add 1)).add (h6.const_mul (q * Real.log a / Real.log 3))
  rw [mul_zero, mul_zero, add_zero, add_zero, mul_one] at h7
  refine h7.congr' ((eventually_ne_atTop 0).mono fun k hk ↦ ?_)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  change _ = -(k : ℝ)⁻¹ * (Real.log (W k) / Real.log 3)
  field_simp
  ring

end ScalarMultifractal.Stationary
