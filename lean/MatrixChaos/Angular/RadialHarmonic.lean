module

public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.radialHarmonic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import MatrixChaos.Angular.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The trace and radial contraction of the Hessian of a radial spherical harmonic. -/

public section

open MvPolynomial Filter Matrix
open scoped BigOperators Topology

namespace MatrixChaos.Angular

variable {d : ℕ}

private theorem radiusSq_pos {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hy))

theorem radialHarmonic_eq_radiusPow_mul_eval (p : ℝ) {j : ℕ}
    {h : (Fin d → ℝ) → ℝ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous j)
    (hh : ∀ z, z ⬝ᵥ z = 1 → h z = eval z Q) {y : Fin d → ℝ} (hy : y ≠ 0) :
    radialHarmonic p h y = (y ⬝ᵥ y) ^ ((p - j) / 2) * eval y Q := by
  let r := euclidNorm y
  have hr : 0 < r := Real.sqrt_pos.2 (radiusSq_pos hy)
  have hrsq : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt (radiusSq_pos hy).le
  have hu : (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrsq]
    field_simp [hr.ne']
  change r ^ p * h (r⁻¹ • y) = _
  rw [hh _ hu, eval_smul_homogeneous hQ, ← mul_assoc,
    ← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hr, ← hrsq]
  rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
  congr 2
  ring

private theorem eval_euler {Q : MvPolynomial (Fin d) ℝ} {j : ℕ}
    (hQ : Q.IsHomogeneous j) (y : Fin d → ℝ) :
    ∑ i, eval y (pderiv i Q) * y i = (j : ℝ) * eval y Q := by
  simpa only [map_sum, map_mul, eval_X, map_nsmul, nsmul_eq_mul, map_natCast,
    mul_comm (y _)] using congrArg (eval y) hQ.sum_X_mul_pderiv

private theorem eval_euler_twice {Q : MvPolynomial (Fin d) ℝ} {j : ℕ}
    (hQ : Q.IsHomogeneous j) (y : Fin d → ℝ) :
    ∑ i, ∑ k, eval y (pderiv k (pderiv i Q)) * y k * y i =
      (j : ℝ) * ((j : ℝ) - 1) * eval y Q := by
  simp_rw [← Finset.sum_mul, eval_euler hQ.pderiv y, mul_assoc, ← Finset.mul_sum, eval_euler hQ y]
  cases j with
  | zero => simp
  | succ j => simp only [Nat.succ_sub_one, Nat.cast_succ]; ring

private theorem sum_mul_single (c : Fin d → ℝ) (i : Fin d) :
    ∑ k, c k * (Pi.single (M := fun _ : Fin d => ℝ) i 1) k = c i :=
  dotProduct_single_one c i

/-- The two Hessian contractions entering the column generator of Proposition 2.10. -/
theorem radialHarmonic_secondDerivatives (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsSphericalHarmonic j h) {y : Fin d → ℝ} (hy : y ≠ 0) :
    (y ⬝ᵥ y) * (∑ i, fderiv ℝ (fderiv ℝ (radialHarmonic p h)) y (Pi.single i 1) (Pi.single i 1)) =
      (p * (p + d - 2) - (j : ℝ) * (j + d - 2)) * radialHarmonic p h y ∧
    fderiv ℝ (fderiv ℝ (radialHarmonic p h)) y y y =
      p * (p - 1) * radialHarmonic p h y := by
  obtain ⟨Q, hQ, hLap, hh⟩ := hh
  let a : ℝ := (p - j) / 2
  let s := y ⬝ᵥ y
  have hs : 0 < s := radiusSq_pos hy
  let g : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ z) ^ a * eval z Q
  have hnear : radialHarmonic p h =ᶠ[𝓝 y] g :=
    (eventually_ne_nhds hy).mono fun _ hz => radialHarmonic_eq_radiusPow_mul_eval p hQ hh hz
  have hvalue : radialHarmonic p h y = s ^ a * eval y Q := hnear.eq_of_nhds
  have hderiv := (hnear.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  rw [hderiv, hvalue]
  have hpow1 : s ^ (a - 1) = s ^ a / s := by rw [Real.rpow_sub hs, Real.rpow_one]
  have hpow2 : s ^ (a - 2) = s ^ a / s ^ 2 := by rw [Real.rpow_sub hs, Real.rpow_two]
  constructor
  · have hcoord (i : Fin d) :
        fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single i 1) =
          s ^ a * eval y (pderiv i (pderiv i Q)) +
          4 * a * s ^ (a - 1) * (y i * eval y (pderiv i Q)) +
          (4 * a * (a - 1) * s ^ (a - 2) * y i ^ 2 + 2 * a * s ^ (a - 1)) * eval y Q := by
      change fderiv ℝ (fderiv ℝ (fun z : Fin d → ℝ => (z ⬝ᵥ z) ^ a * eval z Q)) y
        (Pi.single i 1) (Pi.single i 1) = _
      rw [hessian_radiusPow_mul_eval a Q hy]
      simp_rw [← Finset.sum_mul, sum_mul_single, dotProduct_single_one, Pi.single_eq_same]
      ring
    have htrace : ∑ i, fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single i 1) =
        s ^ a * (∑ i, eval y (pderiv i (pderiv i Q))) +
        4 * a * s ^ (a - 1) * (∑ i, eval y (pderiv i Q) * y i) +
        (4 * a * (a - 1) * s ^ (a - 2) * s + 2 * a * s ^ (a - 1) * d) * eval y Q := by
      simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [mul_comm (y _) (eval y _)]
      have hsq : ∑ i, y i ^ 2 = s := by simp only [s, dotProduct, pow_two]
      rw [hsq]
      ring
    have hzero : (∑ i, eval y (pderiv i (pderiv i Q))) = 0 := by
      rw [← map_sum, hLap, map_zero]
    change s * _ = _
    rw [htrace, hzero, eval_euler hQ y, hpow1, hpow2]
    field_simp [hs.ne']
    dsimp only [a]
    ring
  · change fderiv ℝ (fderiv ℝ (fun z : Fin d → ℝ => (z ⬝ᵥ z) ^ a * eval z Q)) y y y = _
    rw [hessian_radiusPow_mul_eval a Q hy, eval_euler hQ y, eval_euler_twice hQ y]
    change s ^ a * _ + 4 * a * s ^ (a - 1) * s * _ +
      (4 * a * (a - 1) * s ^ (a - 2) * s ^ 2 + 2 * a * s ^ (a - 1) * s) * eval y Q = _
    rw [hpow1, hpow2]
    field_simp [hs.ne']
    dsimp only [a]
    ring

end MatrixChaos.Angular
