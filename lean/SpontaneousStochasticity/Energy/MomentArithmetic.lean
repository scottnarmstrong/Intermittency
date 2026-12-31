module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Converting the two moment inequalities to finite real norms -/

public section

namespace SpontaneousStochasticity.Energy

open scoped ENNReal

/-- The order-64 inverse bound and the two residual bounds give the
upper inequality after conversion from finite extended norms. -/
theorem block_upper_moment_arithmetic {D G R S : ℝ≥0∞}
    (hD : D ≠ ⊤) (hR : R ≠ ⊤) (hS : S ≠ ⊤)
    {A B C η E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hInv : G ≤ ENNReal.ofReal A * (1 + R + S))
    (hRn : R ≤ ENNReal.ofReal (B * η) * D + ENNReal.ofReal (C * E))
    (hSn : S ≤ ENNReal.ofReal (C * E)) :
    G.toReal ≤ A * (1 + B) * (1 + η * D.toReal) + 2 * A * C * E := by
  have he : 0 ≤ C * E := mul_nonneg hC hE
  have hRD : ENNReal.ofReal (B * η) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hR⟩, hS⟩)) hInv
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRD, ENNReal.ofReal_ne_top⟩) hRn
  have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hR⟩) hS,
    ENNReal.toReal_add ENNReal.one_ne_top hR, ENNReal.toReal_one] at h₁
  rw [ENNReal.toReal_add hRD ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hB hη), ENNReal.toReal_ofReal he] at h₂
  rw [ENNReal.toReal_ofReal he] at h₃
  have hsum : 1 + R.toReal + S.toReal ≤ 1 + (B * η) * D.toReal + 2 * (C * E) := by
    linarith only [h₂, h₃]
  refine (h₁.trans (mul_le_mul_of_nonneg_left hsum hA)).trans ?_
  nlinarith only [mul_nonneg hA hB, mul_nonneg hA (mul_nonneg hη (ENNReal.toReal_nonneg (a := D)))]

/-- A finite good-event comparison and the common bad-event cost give the
lower inequality for the real moments. -/
theorem block_lower_moment_arithmetic {D G U V : ℝ≥0∞}
    (hD : D ≠ ⊤) (hG : G ≠ ⊤) (hU : U ≤ D) (hV : V ≤ G)
    {C η K E : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : D ≤ ENNReal.ofReal C * (V + ENNReal.ofReal η * U) + ENNReal.ofReal (K * E)) :
    D.toReal ≤ C * (G.toReal + η * D.toReal) + K * E := by
  have hp : ENNReal.ofReal η * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hs := ENNReal.add_ne_top.mpr ⟨hG, hp⟩
  have hb : D ≤ ENNReal.ofReal C * (G + ENNReal.ofReal η * D) + ENNReal.ofReal (K * E) :=
    h.trans (by gcongr)
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs, ENNReal.ofReal_ne_top⟩) hb
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_add hG hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hη, ENNReal.toReal_ofReal (mul_nonneg hK hE)] at he

end SpontaneousStochasticity.Energy
