module

public import SpontaneousStochasticity.Cellpair.LocalGradient
public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.ProjectedTest

/-! # From the local cell estimate to tests at all scales -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace

/-- The Hölder and fractional tests follow from the same summation estimate.
The constant is fixed before the coefficient, the cost bound and the data. -/
theorem exists_abs_integral_cellpair_gradient_test_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hβ : a / 2 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {gamma : ℝ}
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
      (ν : {v : ℝ // 0 < v}) (reverse : Bool) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
          K * cubeScaleFactor R ^ (-a))
      (v : H1Function (openCubeSet Q))
      (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
      (G : Vec d → Vec d) (hG : MemVectorL2 (openCubeSet Q) G) (T : ℝ), 0 ≤ T →
      ‖toHilbertVectorL2OfVecField hG‖ ≤ T →
      (∀ n : ℕ, ‖toHilbertVectorL2OfVecField
        (hG.sub (memVectorL2_cellpair_projection Q n G))‖ ≤
          T * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ β) →
      let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
      |∫ x in openCubeSet Q, vecDot (v.grad x) (G x)| ≤ B *
        (Real.sqrt K * Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
          K * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)) * T := by
  let r := cubeScaleFactor Q
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  let c := (3 : ℝ) ^ (a / 2)
  let b₁ := β - a / 2
  let b₂ := β + 1 - a
  let R (b : ℝ) := r ^ b / (1 - ((3 : ℝ) ^ b)⁻¹)
  have hn (b : ℝ) (hb : 0 < b) : 0 ≤ R b := by
    have h := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hb)
    exact div_nonneg (Real.rpow_nonneg hr.le _) (sub_nonneg.mpr h.le)
  let U := r ^ (-a / 2) + R b₁ * c
  let V := Real.sqrt (d : ℝ) * (r ^ (1 - a) + R b₂ * c)
  have hU : 0 ≤ U := by dsimp only [U]; positivity [hn b₁ (sub_pos.mpr hβ)]
  have hV : 0 ≤ V := by dsimp only [V]; positivity [hn b₂ (by dsimp [b₂]; linarith)]
  refine ⟨max U V, hU.trans (le_max_left ..), ?_⟩
  intro gamma hgamma k ν reverse K hK hcost v j G hG T hT hGnorm hres
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let A := anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse
  let E := Real.sqrt K * Real.sqrt (∫ x in openCubeSet Q,
    doubledBlockPairingIntegrand (cubeDomain Q) A Z Z x)
  let D := K * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)
  have hE : 0 ≤ E := by positivity
  have hD : 0 ≤ D := by positivity [zero_le_one.trans hK]
  have hp (n : ℕ) :
      ‖toHilbertVectorL2OfVecField (memVectorL2_cellpair_projection Q n v.grad)‖ ≤
      E * (r / (3 : ℝ) ^ n) ^ (-a / 2) +
        (Real.sqrt (d : ℝ) * D) * (r / (3 : ℝ) ^ n) ^ (1 - a) := by
    have h := sqrt_integral_cellpair_local_gradient_le hgamma k Q ν reverse hK ha ha' hcost
      v j n (descendantsAtDepth Q n) (fun _ hx => hx)
    have hQ := ae_eq_openCubeSet_iUnion_cellpair_descendants Q n
    simp only [Finset.mem_coe] at hQ
    dsimp only at h
    simp_rw [← setIntegral_congr_set hQ] at h
    rw [← cellpair_vector_L2_sq_eq (memVectorL2_cellpair_projection Q n v.grad),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h.trans_eq (by dsimp only [E, D, A, Z, r]; ring)
  have h := abs_integral_cellpair_projected_test_le Q ha ha' hβ v.grad_memVectorL2 hG hE
    (mul_nonneg (Real.sqrt_nonneg _) hD) hT hp hres hGnorm
  refine h.trans ?_
  change _ ≤ max U V * (E + D) * T
  have heq : (E * r ^ (-a / 2) + (Real.sqrt (d : ℝ) * D) * r ^ (1 - a)) * T +
      (E * r ^ b₁ / (1 - ((3 : ℝ) ^ b₁)⁻¹) +
        (Real.sqrt (d : ℝ) * D) * r ^ b₂ / (1 - ((3 : ℝ) ^ b₂)⁻¹)) * (c * T) =
      (U * E + V * D) * T := by dsimp only [U, V, R]; ring
  rw [heq, mul_add]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hE)
      (mul_le_mul_of_nonneg_right (le_max_right ..) hD)) hT

end SpontaneousStochasticity.Cellpair
