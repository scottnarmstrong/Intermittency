module

public import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Cells.Struct

/-!
# Affine changes of variables for increments and face gradients

A shift and triadic dilation preserve the normalized increment average. The face gradient of
the pulled-back function acquires the dilation factor.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The face gradient of the pullback by (x mapsto a+3^k x). -/
theorem incUpper_faceGrad_affine (a c : Vec d) (n k : ℤ) (u : Vec d → ℝ) :
    cubeFaceGrad c n (fun x ↦ u (a + (3 : ℝ) ^ k • x)) =
      (3 : ℝ) ^ k • cubeFaceGrad (a + (3 : ℝ) ^ k • c) (n + k) u := by
  let t : ℝ := (3 : ℝ) ^ k
  have ht : 0 < t := zpow_pos (by norm_num) _
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hface (i : Fin d) (s : ℝ) :
      cubeFaceAvg (t • c) (n + k) i (t * s) (fun x ↦ u (a + x)) =
        cubeFaceAvg c n i s (fun x ↦ u (a + t • x)) := by
    unfold cubeFaceAvg
    rw [← ivcells_smul_cube, ivscale_volumeAverage ht]
    congr 1
    funext x
    rw [ivcells_update_smul]
  have hplus (i : Fin d) : t * c i + (3 : ℝ) ^ (n + k) / 2 =
      t * (c i + (3 : ℝ) ^ n / 2) := by
    simp only [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), t]
    ring
  have hminus (i : Fin d) : t * c i - (3 : ℝ) ^ (n + k) / 2 =
      t * (c i - (3 : ℝ) ^ n / 2) := by
    simp only [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), t]
    ring
  rw [← cubeFaceGrad_translate]
  funext i
  simp only [cubeFaceGrad, Pi.smul_apply, smul_eq_mul]
  rw [hplus i, hminus i, hface i, hface i, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  change _ = t * (((3 : ℝ) ^ n * t)⁻¹ * _)
  dsimp only [t]
  field_simp

/-- Under the same affine change of variables, an increment with displacement `w`
becomes an increment with displacement `3 ^ k • w`. The real function `F` may be a
moment integrand such as `fun z ↦ |z| ^ p`. -/
theorem incUpper_volumeAverage_increment_affine (a c w : Vec d) (n k : ℤ)
    (u : Vec d → ℝ) (F : ℝ → ℝ) :
    volumeAverage (cube c n) (fun x ↦ F (u (a + (3 : ℝ) ^ k • (x + w)) -
      u (a + (3 : ℝ) ^ k • x))) =
      volumeAverage (cube (a + (3 : ℝ) ^ k • c) (n + k))
        (fun x ↦ F (u (x + (3 : ℝ) ^ k • w) - u x)) := by
  rw [show cube (a + (3 : ℝ) ^ k • c) (n + k) =
        a +ᵥ cube ((3 : ℝ) ^ k • c) (n + k) from (vadd_vadd a _ _).symm,
    volumeAverage_vadd, ← ivcells_smul_cube, ivscale_volumeAverage (zpow_pos (by norm_num) k)]
  congr 1
  funext x
  rw [smul_add, add_assoc]

end IntermittentField
