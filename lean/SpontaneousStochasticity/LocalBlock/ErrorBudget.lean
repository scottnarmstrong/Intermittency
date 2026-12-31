module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Combining the five coefficients of the bottom fourth moment -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- The selected matrix errors and good-cell errors use one sixteenth
each. The exceptional tails and geometric errors use one eighth. -/
theorem localBlock_combineErrors
    (upper exterior geometry remainder matrixMean variance good : ℝ)
    (cb cm parentPref matrixPref parentExp matrixExp commonExp : ℝ)
    (hcb : 0 ≤ cb) (hcm : 0 ≤ cm) (hp : 0 ≤ parentPref) (hm : 0 ≤ matrixPref)
    (he : 0 ≤ exterior) (hgeo : remainder ≤ geometry)
    (htp : parentExp ≤ commonExp) (htm : matrixExp ≤ commonExp)
    (hmat : cm * matrixMean + cm * variance ≤ 1 / 16)
    (hgood : good ≤ 1 / 16)
    (htail : upper + (cm * matrixPref + cb * parentPref) * commonExp +
      cb * (exterior + 4) * geometry ≤ 1 / 8) :
    upper + cb * exterior * remainder +
      cb * (parentPref * parentExp + 3 * geometry) +
      cm * (matrixMean + variance + matrixPref * matrixExp) +
      (cb * remainder + good) ≤ 1 / 4 := by
  have hp' := mul_le_mul_of_nonneg_left htp (mul_nonneg hcb hp)
  have hm' := mul_le_mul_of_nonneg_left htm (mul_nonneg hcm hm)
  have hg := mul_le_mul_of_nonneg_left hgeo (mul_nonneg hcb (add_nonneg he zero_le_one))
  nlinarith only [hp', hm', hg, hmat, hgood, htail]

end SpontaneousStochasticity.LocalBlock
