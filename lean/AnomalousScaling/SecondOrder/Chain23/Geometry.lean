module

public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import Mathlib.Analysis.SpecialFunctions.Exp
import AnomalousScaling.Common.Range.Arithmetic

/-! The first gap and the gaps preceding a chain induction step, the scales of the chain at a step
of a residue, and the smallness of the order, AZ `sections/11-second-order.tex:118,198`. -/

public section

namespace AnomalousScaling.SecondOrder

/-- The gap to the middle window is at least one chain stride. -/
theorem so_chain_previous_gap {n L' L w : ℤ} (hw : 0 < w) (hwL : w ≤ L' - (n + 2))
    {s : ℕ} (hs : 2 ≤ s) (hst : s ≤ soTop n L' w) :
    soScale n L' L w (s - 2) + w ≤ soScale n L' L w (s - 1) := by
  by_cases h : s = 2
  · subst s
    simpa only [Nat.reduceSub, soScale_zero] using (soScale_one (L := L) hw hwL).1
  · have H := soScale_sub (n := n) (L := L) (s := s - 1) (by omega) (by omega : s - 1 < soTop n L' w)
    rw [show s - 1 - 1 = s - 2 by omega] at H
    exact H.ge

/-- Apart from the top window, every chain scale is at most `L'`. -/
theorem so_chain_scale_le_last {n L' L w : ℤ} (hw : 0 ≤ w) {s : ℕ}
    (hs : 1 ≤ s) (hst : s < soTop n L' w) :
    soScale n L' L w s ≤ L' := by
  rw [soScale_of_lt hs hst]
  exact sub_le_self _ (mul_nonneg (by omega) hw)

/-- The scales of the chain increase. -/
theorem so_scale_mono {n L' L w : ℤ} (hw : 0 < w) (hwL : w ≤ L' - (n + 2)) (hL : L' ≤ L) (s : ℕ) :
    soScale n L' L w s ≤ soScale n L' L w (s + 1) := by
  have h2 := two_le_soTop hw hwL
  rcases lt_trichotomy (s + 1) (soTop n L' w) with h | h | h
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · have := so_chain_previous_gap (L := L) hw hwL le_rfl h2
      simp only [Nat.sub_self, Nat.reduceSub] at this
      exact (le_add_of_nonneg_right hw.le).trans this
    · have := so_chain_previous_gap (L := L) hw hwL (s := s + 2) (by omega) (by omega)
      exact (le_add_of_nonneg_right hw.le).trans this
  · rw [h, soScale_top]
    exact (so_chain_scale_le_last hw.le (by omega) (by omega)).trans hL
  · have h₁ : ∀ t, soTop n L' w ≤ t → soScale n L' L w t = L := fun t ht ↦ by
      rw [soScale, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h₁ s (by omega), h₁ (s + 1) (by omega)]

/-- The scales of the chain at a step `b ≥ J₀` of a residue: the stride `J h` is positive and fits
below `L'`, there are at least two steps, and the scales increase from `L₀` to at most `L'` before
the top. -/
theorem so_chain_scale_data {n B L' L : ℤ} {r b J j : ℕ} (hB : 0 < B) (hJ : 1 ≤ J)
    (hb : J + j + 1 ≤ b) (hL' : L' = residueScale n B r ((b : ℤ) - 1 - j)) (hT : n + 2 ≤ L')
    (hL : L' ≤ L) :
    let w := (J : ℤ) * B
    0 < w ∧ w ≤ L' - (n + 2) ∧ 2 ≤ soTop n L' w ∧
      (∀ s, soScale n L' L w s ≤ soScale n L' L w (s + 1)) ∧
      (∀ s, n + 2 ≤ soScale n L' L w s) ∧ ∀ s < soTop n L' w, soScale n L' L w s ≤ L' := by
  intro w
  have hw : 0 < w := mul_pos (by omega) hB
  have hwL : w ≤ L' - (n + 2) := by
    have H := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hB.le
    rw [hL', residueScale]
    dsimp only [w]
    omega
  have hl := so_scale_mono hw hwL hL
  refine ⟨hw, hwL, two_le_soTop hw hwL, hl, fun s ↦ monotone_nat_of_le_succ hl (Nat.zero_le s),
    fun s hs ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs₀
  · exact hT
  · exact so_chain_scale_le_last hw.le hs₀ hs

/-- The smallness of the order which the summation of the chain needs, from the range. -/
theorem so_chain_order_small {γ p c C : ℝ} {h : ℕ} (hγ : 0 ≤ γ) (hh : 0 < h) (hc : 0 ≤ c)
    (hC : 1 ≤ C) (hsq : p ^ 2 * γ * h ≤ c ^ 2) (hce : c ≤ (4 * Real.exp 1 * C)⁻¹) :
    4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1 := by
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ h by exact_mod_cast hh)
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  rw [Real.rpow_zero] at hpow
  have hpc := (Range.mul_sqrt_le_range hγ hh hc hsq).trans
    ((mul_le_mul_of_nonneg_left hpow hc).trans_eq (mul_one c))
  rw [mul_assoc (4 * Real.exp 1 * C)]
  exact (mul_le_mul_of_nonneg_left (hpc.trans hce) (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

end AnomalousScaling.SecondOrder
