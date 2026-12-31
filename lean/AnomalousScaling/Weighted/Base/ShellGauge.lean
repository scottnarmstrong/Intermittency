module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Prelim.Pullback.Environment
public import Algsuperdiff.Section4.Support.ShellNorms
import AnomalousScaling.TwoLevel.Window.Linear
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Upper-shell contribution to the local good event

The derivative-gauge comparison of AZ 08:348 in the coordinates of a
rotated window. The matrix and spatial directions use Euclidean norms.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem base_matrixDerivativeNorm_rotate_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (D : MatrixDerivative d) :
    matrixDerivativeNorm (rotateDerivativeMap R D) ≤ matrixDerivativeNorm D := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨v, rfl⟩
  cases v with
  | none => exact matrixDerivativeNorm_nonneg D
  | some v =>
    change matrixOperatorNorm (matTranspose R * D (matVecMul R v.1) * R) ≤ matrixDerivativeNorm D
    have hc := TwoLevel.matrixOperatorNorm_conj_orthogonal (orthogonal_transpose_mem hR)
      (D (matVecMul R v.1))
    rw [show matTranspose (matTranspose R) = R from Matrix.transpose_transpose _] at hc
    rw [hc]
    apply matrixOperatorNorm_apply_le_matrixDerivativeNorm
    rw [vecNorm_matVecMul_orthogonal hR]
    exact v.2

private theorem base_matrixSecondDerivativeNorm_rotate_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (D : MatrixSecondDerivative d) :
    matrixSecondDerivativeNorm (rotateSecondDerivativeMap R D) ≤ matrixSecondDerivativeNorm D := by
  refine (matrixSecondDerivativeNorm_le_iff (rotateSecondDerivativeMap R D) _).2
    ⟨matrixSecondDerivativeNorm_nonneg D, fun v hv ↦ ?_⟩
  change matrixDerivativeNorm (rotateDerivativeMap R (D (matVecMul R v))) ≤ matrixSecondDerivativeNorm D
  refine (base_matrixDerivativeNorm_rotate_le hR _).trans
    (matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm D _ ?_)
  rwa [vecNorm_matVecMul_orthogonal hR]

private theorem base_mem_nbhd_of_mem_openCube [NeZero d] (w : Window d) {i : ℤ}
    (hi : i ≤ w.scale) {x z : Vec d} (hz : z ∈ openCubeSet (originCube d w.scale))
    (hx : x ∈ openCubeSet (originCube d i)) :
    matVecMul (w.rot : Mat d) (x + (w.centre + z)) ∈ w.nbhd (rhoC d + 3) := by
  let R : Mat d := w.rot
  refine ⟨matVecMul R (w.centre + z), ⟨w.centre + z, Set.vadd_mem_vadd_set hz, rfl⟩, ?_⟩
  have he : matVecMul R (x + (w.centre + z)) - matVecMul R (w.centre + z) = matVecMul R x := by
    rw [show matVecMul R (x + (w.centre + z)) =
      matVecMul R x + matVecMul R (w.centre + z) from Matrix.mulVec_add .., add_sub_cancel_right]
  rw [he, vecNorm_matVecMul_orthogonal w.rot.2]
  have hx' : ‖x‖ < (3 : ℝ) ^ i / 2 := by
    have hx'' : x ∈ cube (0 : Vec d) i := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
      exact hx
    simpa only [sub_zero] using mem_cube_iff_norm_sub_lt.1 hx''
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)
  have hpow : (3 : ℝ) ^ i ≤ 3 ^ w.scale := zpow_le_zpow_right₀ (by norm_num) hi
  have hrho : 0 ≤ rhoC d := by unfold rhoC rho2; positivity
  have hbase : 0 < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
  refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm x).trans_lt ?_
  change Real.sqrt d * ‖x‖ < (rhoC d + 3) * Real.sqrt d * (3 : ℝ) ^ w.scale
  rw [mul_comm (rhoC d + 3), mul_assoc]
  apply mul_lt_mul_of_pos_left _ hsqrt
  nlinarith only [hx', hpow, mul_nonneg hrho hbase.le, hbase]

private theorem base_scaled_max_le {γ a b : ℝ} {i k : ℤ} (hik : i ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (3 : ℝ) ^ ((2 - γ) * (i : ℝ)) * max b ((3 : ℝ) ^ (-i) * a) ≤
      (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) *
        ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ k * a + (3 : ℝ) ^ (2 * k) * b)) := by
  rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg three_pos.le _), mul_add, mul_add]
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_intCast]
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  let q := -((1 - γ) * ((k : ℝ) - i))
  have hfactor (t x : ℝ) :
      (3 : ℝ) ^ q * ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ t * x)) =
        (3 : ℝ) ^ (q - γ * k + t) * x := by
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 2
  have h1 :
      (3 : ℝ) ^ ((2 - γ) * (i : ℝ)) * ((3 : ℝ) ^ (-(i : ℝ)) * a) =
        (3 : ℝ) ^ q * ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ (k : ℝ) * a)) := by
    rw [hfactor, ← mul_assoc, ← Real.rpow_add three_pos]
    congr 2
    dsimp only [q]
    ring
  have h2 :
      (3 : ℝ) ^ ((2 - γ) * (i : ℝ)) * b ≤
        (3 : ℝ) ^ q * ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ (2 * (k : ℝ)) * b)) := by
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hb
    dsimp only [q]
    linarith only [show (i : ℝ) ≤ k by exact_mod_cast hik]
  have hn₁ : 0 ≤ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) *
      ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ (k : ℝ) * a)) := by positivity
  have hn₂ : 0 ≤ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) *
      ((3 : ℝ) ^ (-(γ * (k : ℝ))) * ((3 : ℝ) ^ (2 * (k : ℝ)) * b)) := by positivity
  exact max_le (h2.trans (le_add_of_nonneg_left hn₁)) (h1.trans_le (le_add_of_nonneg_right hn₂))

/-- The upper-shell term of `𝒢₁(i,z)` is bounded by the rescaled window
shell size, including after rotating to the window coordinates. -/
theorem base_shellW1InfGradNorm_le [NeZero d] (γ : ℝ) (w : Window d) {i k : ℤ}
    (hi : i ≤ w.scale) (hk : w.scale < k) {z : Vec d}
    (hz : z ∈ openCubeSet (originCube d w.scale)) (j : ShellField d) :
    (3 : ℝ) ^ ((2 - γ) * (i : ℝ)) *
      shellW1InfGradNorm i (shellPull (w.rot : Mat d) (w.centre + z) j) ≤
      (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) * windowShellSize γ k w j := by
  let a := sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv j x)) '' w.nbhd (rhoC d + 3))
  let b := sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv j x)) '' w.nbhd (rhoC d + 3))
  have ha : 0 ≤ a := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ matrixDerivativeNorm_nonneg _
  have hb : 0 ≤ b := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ matrixSecondDerivativeNorm_nonneg _
  let j' := shellPull (w.rot : Mat d) (w.centre + z) j
  have ha' : localCubeDerivNorm i j' ≤ a := by
    refine localCubeDerivNorm_le_of_forall i j' ha fun x hx ↦ ?_
    have hnb := base_mem_nbhd_of_mem_openCube w hi hz hx
    change matrixDerivativeNorm (rotateDerivativeMap (w.rot : Mat d)
      (ShellField.deriv j (matVecMul (w.rot : Mat d) (x + (w.centre + z))))) ≤ a
    refine (base_matrixDerivativeNorm_rotate_le w.rot.2 _).trans (le_csSup
      (bddAbove_image_nbhd (matrixDerivativeNorm_continuous.comp (ShellField.deriv j).continuous) w _)
      (Set.mem_image_of_mem _ hnb))
  have hb' : localCubeSecondDerivNorm i j' ≤ b := by
    refine localCubeSecondDerivNorm_le_of_forall i j' hb fun x hx ↦ ?_
    have hnb := base_mem_nbhd_of_mem_openCube w hi hz hx
    change matrixSecondDerivativeNorm (rotateSecondDerivativeMap (w.rot : Mat d)
      (ShellField.secondDeriv j (matVecMul (w.rot : Mat d) (x + (w.centre + z))))) ≤ b
    refine (base_matrixSecondDerivativeNorm_rotate_le w.rot.2 _).trans (le_csSup
      (bddAbove_image_nbhd (matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv j).continuous) w _)
      (Set.mem_image_of_mem _ hnb))
  rw [shellW1InfGradNorm_def]
  exact (mul_le_mul_of_nonneg_left
    (max_le_max hb' (mul_le_mul_of_nonneg_left ha' (zpow_nonneg three_pos.le _)))
    (Real.rpow_nonneg three_pos.le _)).trans (base_scaled_max_le (hi.trans hk.le) ha hb)

end AnomalousScaling.Weighted
