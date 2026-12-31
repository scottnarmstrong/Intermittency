module

public import AnomalousScaling.Frozen.Defs.residueScale
import Mathlib.Tactic.Positivity

/-! Proof of the theorem `residueScale_ge_base`. -/

public section

namespace AnomalousScaling.Provider

/-- The scales `m_a = L₀ + r + ah`, `a ≥ 0`, of a residue lie in `[L₀, ∞)`. -/
theorem residueScale_ge_base (n h : ℤ) (res : Fin h.toNat) (a : ℕ) :
    n + 2 ≤ residueScale n h res a := by
  have hpos : 0 < h.toNat := Nat.zero_lt_of_lt res.isLt
  have hh : 0 ≤ h := by omega
  have ha : 0 ≤ (a : ℤ) * h := mul_nonneg (by positivity) hh
  unfold residueScale
  omega

end AnomalousScaling.Provider
