module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import IntermittentField.Exponents.Conventions.Step.Short

/-!
# Elementary inequalities for the exponents of Lemma 10.1 (`08-separation.tex:18-20`)
-/

public section

namespace QuenchedIntermittency.Separation

/-- A linear function of `g` is dominated by a multiple of `3^{3g/2048}`. -/
theorem qibackA_poly_le {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) :
    g + c ≤ (700 + c) * (3 : ℝ) ^ (3 * g / 2048) := by
  have h1 := IntermittentField.exconv_one_add_le_rpow (x := 3 * g / 2048) (by positivity)
  have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (3 * g / 2048) := Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith only [h1, h2, hc, hg]

end QuenchedIntermittency.Separation
