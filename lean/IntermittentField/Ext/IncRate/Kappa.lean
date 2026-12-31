module

public import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Exponents.Second.Pass2.Sphere
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# `κ_{d,p} ≥ d^{-p/2}` (08:329)

`κ_{d,p} = ∫ |ξ · e_1|^p dσ(ξ)` (08:264). By Jensen's inequality (`extwo_frob_le_sphere`, applied to the
coordinate projection, whose Frobenius norm is `1`), `κ_{d,p} ≥ d^{-p/2}`; the coordinate is arbitrary.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 IntermittentField.Dimension

namespace IntermittentField

/-- `κ_{d,p} = ∫ |ξ · e_i|^p dσ(ξ) ≥ d^{-p/2}` for `p ≥ 2`. -/
theorem incrate_kappa_ge {d : ℕ} (hd : 0 < d) (i : Fin d) {p : ℝ} (hp : 2 ≤ p) :
    (d : ℝ) ^ (-(p / 2)) ≤ ∫ ξ : USphere d, |ξ.1 i| ^ p ∂sphereProb d := by
  set B : Mat d := Matrix.of fun a b ↦ if a = i ∧ b = i then 1 else 0 with hB
  have h1 : ∀ x : Vec d, vecNorm (matVecMul B x) = |x i| := fun x ↦ by
    have : matVecMul B x = Pi.single i (x i) := by
      ext a
      simp [matVecMul, B, Pi.single_apply, ite_and]
    rw [this]
    simp [vecNorm]
  have h2 : MatrixChaos.frobNorm B = 1 := by
    have h := MatrixChaos.frobNorm_sq_eq_sum_entries B
    have : ∑ a, ∑ b, B a b ^ 2 = 1 := by simp [B, ite_and]
    rw [this] at h
    exact (pow_eq_one_iff_of_nonneg (MatrixChaos.frobNorm_nonneg B) two_ne_zero).1 h
  have := extwo_frob_le_sphere hd B hp
  simpa [h1, h2] using this

end IntermittentField
