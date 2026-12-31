module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountBC.Range

/-!
# Moment room at the top Hölder order

A fixed multiple of the largest order in part (b) satisfies the
smallness condition for the upper-band gradient and fresh-matrix
bounds after shrinking the disorder threshold.
-/

public section

namespace AnomalousScaling.TwoLevel

/-- Uniform smallness through a fixed multiple of the moment parameter.
The range constant is left fixed. -/
theorem exists_twoRem_order_room {κ Q η : ℝ} (hκ : 2 / 3 < κ) (hQ : 0 < Q) (hη : 0 < η) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, c ∈ Set.Ioc 0 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
        6 ≤ h ∧ Q * p * γ * (h : ℝ) ^ 4 ≤ η := by
  obtain ⟨γ₀, hγ₀, hγmax, H⟩ :=
    Range.exists_block_length_threshold hκ 6 (a := 1 / 2) (by norm_num) 4 (div_pos hη hQ)
  refine ⟨γ₀, ⟨hγ₀, hγmax⟩, ?_⟩
  intro γ p c hc hr h hh
  obtain ⟨hh₆, hsmall⟩ := H γ hr.1 hr.2.1 h hh
  have hh₆' : 6 ≤ h := by exact_mod_cast hh₆
  have hp := Root.count_gamma_mul_p_le hr hc.1.le hc.2 hh (by omega)
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  refine ⟨hh₆', ?_⟩
  calc
    Q * p * γ * (h : ℝ) ^ 4 = Q * (p * γ * (h : ℝ) ^ 4) := by ring
    _ ≤ Q * (Real.sqrt γ * (h : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) hQ.le
    _ ≤ Q * (η / Q) := mul_le_mul_of_nonneg_left hsmall hQ.le
    _ = η := by field_simp

end AnomalousScaling.TwoLevel
