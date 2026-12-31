module

public import AnomalousScaling.Exports.LagrangianP2Rot
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-!
# Geometry of the rotated cubes (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

Preimages of bounded open convex domains under an orthogonal matrix are again such domains, and
`Q_m = openCube 0 (2·3^m)` lies in `R⁻¹ Q_{m+d}` since `‖Rx‖_∞ ≤ ‖Rx‖₂ = ‖x‖₂ ≤ √d ‖x‖_∞` and
`√d ≤ 3^d`.
-/

public section

open Homogenization AnomalousScaling SpontaneousStochasticity

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- B1.2: `R⁻¹U` is a bounded open convex domain for `R ∈ O(d)`. -/
theorem lirotB1_isOpenBoundedConvexDomain_preimage {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) : IsOpenBoundedConvexDomain (matVecMul R ⁻¹' U) := by
  have hc (A : Mat d) : Continuous (matVecMul A) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  refine ⟨hU.isOpen.preimage (hc R), ?_, hU.convex.linear_preimage (Matrix.mulVecLin R)⟩
  have himg : matVecMul R ⁻¹' U = matVecMul (matTranspose R) '' U := by
    rw [Set.image_eq_preimage_of_inverse (matVecMul_matVecMul_transpose hR)
      (matVecMul_transpose_matVecMul hR)]
  rw [himg]
  exact (((Matrix.mulVecLin (matTranspose R)).toContinuousLinearMap).lipschitzWith.isBounded_image
    hU.isBoundedDomain.isBounded).isBoundedDomain

/-- B1.2: `Q_m ⊆ R⁻¹ Q_{m+d}` for `R ∈ O(d)`. -/
theorem lirotB1_openCube_subset_preimage {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (m : ℕ) : openCube (0 : Vec d) (2 * 3 ^ m) ⊆ matVecMul R ⁻¹' openCube 0 (2 * 3 ^ (m + d)) := by
  intro x hx i _
  have hx' (k : Fin d) : x k ^ 2 < ((3 : ℝ) ^ m) ^ 2 := by
    have h := hx k trivial
    simp only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add] at h
    rw [← sq_abs]
    exact pow_lt_pow_left₀ (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (abs_nonneg _) two_ne_zero
  have hsum : vecDot x x < d * ((3 : ℝ) ^ m) ^ 2 := by
    have : vecDot x x = ∑ k, x k ^ 2 := by simp [vecDot, sq]
    rw [this]
    calc ∑ k, x k ^ 2 < ∑ _k : Fin d, ((3 : ℝ) ^ m) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ _⟩ fun k _ => hx' k
      _ = _ := by simp
  have hRx : (matVecMul R x i) ^ 2 ≤ vecDot (matVecMul R x) (matVecMul R x) := by
    have : vecDot (matVecMul R x) (matVecMul R x) = ∑ k, (matVecMul R x k) ^ 2 := by
      simp [vecDot, sq]
    rw [this]
    exact Finset.single_le_sum (f := fun k => (matVecMul R x k) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [vecDot_matVecMul_orthogonal hR] at hRx
  have hd : (d : ℝ) ≤ ((3 : ℝ) ^ d) ^ 2 := by
    have := Nat.lt_pow_self (show 1 < 9 by norm_num) (n := d)
    rw [← pow_mul, mul_comm, pow_mul]
    exact_mod_cast this.le.trans (by norm_num)
  have h3 : (matVecMul R x i) ^ 2 < ((3 : ℝ) ^ (m + d)) ^ 2 := by
    calc _ < d * ((3 : ℝ) ^ m) ^ 2 := hRx.trans_lt hsum
      _ ≤ ((3 : ℝ) ^ d) ^ 2 * ((3 : ℝ) ^ m) ^ 2 := by gcongr
      _ = _ := by rw [pow_add]; ring
  have := abs_lt_of_sq_lt_sq h3 (by positivity)
  simp only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add]
  constructor <;> linarith [abs_lt.1 this]

end LagrangianIntermittency.Paths
