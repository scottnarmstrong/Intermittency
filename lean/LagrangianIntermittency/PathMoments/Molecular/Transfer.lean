module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-! # From `ℝ≥0∞` bounds to real bounds (`sections/09-path.tex:160`)

`ofReal lo ≤ ofReal r · S`, `S ≤ Mx` and `ofReal r · Mx ≤ ofReal hi` give `lo ≤ r · S.toReal ≤ hi`. -/

public section

open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

theorem ljmol_toReal_bounds {S Mx : ℝ≥0∞} {r lo hi : ℝ} (hr : 0 ≤ r) (hhi0 : 0 ≤ hi) (hSM : S ≤ Mx)
    (hlo : ENNReal.ofReal lo ≤ ENNReal.ofReal r * S)
    (hhi : ENNReal.ofReal r * Mx ≤ ENNReal.ofReal hi) : lo ≤ r * S.toReal ∧ r * S.toReal ≤ hi := by
  have hfin : ENNReal.ofReal r * S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mul_le_mul_right hSM _).trans hhi)
  have e : (ENNReal.ofReal r * S).toReal = r * S.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  rw [← e]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).1 hlo,
    ENNReal.toReal_le_of_le_ofReal hhi0 ((mul_le_mul_right hSM _).trans hhi)⟩

end LagrangianIntermittency.PathMoments
