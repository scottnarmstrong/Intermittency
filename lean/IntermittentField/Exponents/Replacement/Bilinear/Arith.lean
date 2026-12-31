module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arithmetic of the per-cube bound of Lemma 8.3

The powers of `3` cancel (`3^{-i} 3^{i-2} = 1/9`) and the factors `σ^{±1/2}` and `|T|^{±1/2}` cancel.
-/

public section

namespace IntermittentField

/-- `|T| |⨍_T b·F (g - c)| ≤ C Z² ‖√ν∇f‖_{L²(T)} (‖√ν∇g‖_{L²(T)} + ∑_{T'} ‖√ν∇g‖_{L²(T')})`. -/
theorem exrepl_bil_arith {Cc Cs Co Z s t X Y ef eg Sg Df Dg n avg : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hXY : X * Y = 1 / 9) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hCc : 0 ≤ Cc) (hCs : 0 ≤ Cs) (hCo : 0 ≤ Co)
    (hZ : 0 ≤ Z) (hef : 0 ≤ ef) (heg : 0 ≤ eg) (hSg : 0 ≤ Sg) (hDf : √Df = ef / s) (hDg : √Dg = eg / s)
    (hn : n ≤ Co * Y * Z * t⁻¹ * (eg + 3 * Sg) / s)
    (hA : |avg| ≤ Cc * Z * t * √Df * (Cs * X * Y * Z * t⁻¹ * √Dg + (Cs * X + Cs * X ^ 2 * Y) * n)) :
    s ^ 2 * |avg| ≤ Cc * Cs * (1 / 9 + Co) * Z ^ 2 * ef * (eg + Sg) := by
  rw [hDf, hDg] at hA
  have h1 : 0 ≤ Cc * Z * t * (ef / s) := by positivity
  have h2 : 0 ≤ Cs * X + Cs * X ^ 2 * Y := by positivity
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn h2) h1
  have h4 : 0 ≤ s ^ 2 := by positivity
  calc s ^ 2 * |avg| ≤ s ^ 2 * (Cc * Z * t * (ef / s) * (Cs * X * Y * Z * t⁻¹ * (eg / s) +
        (Cs * X + Cs * X ^ 2 * Y) * (Co * Y * Z * t⁻¹ * (eg + 3 * Sg) / s))) := by
        refine mul_le_mul_of_nonneg_left (hA.trans ?_) h4
        rw [mul_add, mul_add]
        exact add_le_add le_rfl h3
    _ = Cc * Cs * Z ^ 2 * ef * ((X * Y) * eg + ((X * Y) + (X * Y) ^ 2) * Co * (eg + 3 * Sg)) := by
        field_simp
    _ ≤ _ := by
        rw [hXY]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCc hCs) (sq_nonneg Z)) hef,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc hCs) (sq_nonneg Z)) hef) heg,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc hCs) (sq_nonneg Z)) hef) hSg,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc hCs) (sq_nonneg Z)) hef) heg) hCo,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc hCs) (sq_nonneg Z)) hef) hSg) hCo]

end IntermittentField
