module

public import AnomalousScaling.Proof.Recurrence.Vector

/-! # The pointwise expansion at a block observation -/

public section

open scoped RealInnerProductSpace

namespace AnomalousScaling.Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Steps 1 and 4, before averaging. Here (a) is the lagged observation,
(a+v) the freshly updated observation, and (u,w) the slope and final remainder. -/
theorem recurrence_pointwise_error {p : ℝ} (hp : 2 ≤ p) (a v u w : E) {s t : ℝ}
    (ha : ‖a‖ ≤ s) (hv : ‖v‖ ≤ t) (hu : ‖u‖ ≤ t) :
    |‖a + v + u + w‖ ^ p - ‖a + v‖ ^ p - p * inner ℝ (recurrenceVectorPower p a) u| ≤
      2 * p ^ 2 * (s + 2 * t) ^ (p - 2) * t ^ 2 +
        p * ‖w‖ * (s + 2 * t + ‖w‖) ^ (p - 1) := by
  let R := s + 2 * t
  let z := a + v
  let x := z + u
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 := sub_nonneg.mpr hp
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have ht : 0 ≤ t := (norm_nonneg _).trans hv
  have hz : ‖z‖ ≤ s + t := (norm_add_le a v).trans (add_le_add ha hv)
  have hzu : ‖z‖ + ‖u‖ ≤ R := by dsimp [R]; linarith only [hz, hu]
  have hx : ‖x‖ ≤ R := (norm_add_le z u).trans hzu
  have hW : |‖x + w‖ ^ p - ‖x‖ ^ p| ≤ p * ‖w‖ * (R + ‖w‖) ^ (p - 1) := by
    refine (abs_recurrence_rpow_sub_le hp x w).trans ?_
    rw [mul_right_comm p]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (add_le_add hx le_rfl) hp1)
      (by positivity)
  have hT : |‖x‖ ^ p - ‖z‖ ^ p - p * inner ℝ (recurrenceVectorPower p z) u| ≤
      p * (p - 1) * R ^ (p - 2) * t ^ 2 := by
    refine (abs_recurrence_rpow_taylor_le hp z u).trans ?_
    gcongr
  have hG : |p * inner ℝ (recurrenceVectorPower p z - recurrenceVectorPower p a) u| ≤
      p * (p - 1) * R ^ (p - 2) * t ^ 2 := by
    have hmax : max ‖z‖ ‖a‖ ≤ R := max_le (by dsimp [R]; linarith only [hz, ht])
      (by dsimp [R]; linarith only [ha, ht])
    have hn : ‖recurrenceVectorPower p z - recurrenceVectorPower p a‖ ≤
        (p - 1) * R ^ (p - 2) * t := by
      refine (norm_recurrenceVectorPower_sub_le hp z a).trans ?_
      rw [show z - a = v by dsimp [z]; abel]
      gcongr
    rw [abs_mul, abs_of_nonneg hp0, pow_two]
    calc
      _ ≤ p * (‖recurrenceVectorPower p z - recurrenceVectorPower p a‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp0
      _ ≤ p * ((p - 1) * R ^ (p - 2) * t * t) := by gcongr
      _ = _ := by ring
  let werr := ‖x + w‖ ^ p - ‖x‖ ^ p
  let terr := ‖x‖ ^ p - ‖z‖ ^ p - p * inner ℝ (recurrenceVectorPower p z) u
  let gerr := p * inner ℝ (recurrenceVectorPower p z - recurrenceVectorPower p a) u
  have he : ‖x + w‖ ^ p - ‖z‖ ^ p - p * inner ℝ (recurrenceVectorPower p a) u =
      werr + terr + gerr := by
    simp only [werr, terr, gerr, inner_sub_left]
    ring
  change |‖x + w‖ ^ p - ‖z‖ ^ p - p * inner ℝ (recurrenceVectorPower p a) u| ≤ _
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add hW hT) hG).trans ?_
  calc
    _ = 2 * (p * (p - 1)) * R ^ (p - 2) * t ^ 2 + p * ‖w‖ * (R + ‖w‖) ^ (p - 1) := by ring
    _ ≤ _ := by
      change _ ≤ 2 * p ^ 2 * R ^ (p - 2) * t ^ 2 + p * ‖w‖ * (R + ‖w‖) ^ (p - 1)
      gcongr
      nlinarith only [hp0]

end AnomalousScaling.Proof
