module

public import SpontaneousStochasticity.Twoform.FormGraph

/-! # Positivity and the discount bound for the represented operator -/

public section

namespace SpontaneousStochasticity.Twoform

open Homogenization TopologicalSpace Interfaces.Twoform

variable {d : ℕ} [NeZero d] {Q : Opens (Vec d)}

local notation "G" => HilbertVectorL2 (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))

private theorem twoform_energyOperator_pairing
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (F Z : P) :
    inner ℝ (twoform_energyOperator hQ K nu lam hlam F) Z =
      inner ℝ (twoform_energyAdjoint hQ K nu lam hlam Z)
        (twoform_energyAdjoint hQ K nu lam hlam F) := by
  rw [twoform_energyAdjoint_inner, twoform_energyOperator, ContinuousLinearMap.comp_apply, real_inner_comm]

/-- The energy norm dominates the discounted norm on the two scalar loads. -/
theorem twoform_energyInclusion_lower (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam)
    (Y : twoform_energySpace hQ K nu lam) :
    lam * ‖twoform_energyInclusion hQ K nu lam Y‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  obtain ⟨p, rfl⟩ := twoform_energyLift_surjective hQ K nu lam Y
  rw [twoform_energyInclusion_lift hQ K nu lam hlam, twoform_energyLift_norm_sq hQ K nu lam hlam]
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg nu.property.le (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr nu.property.le) (sq_nonneg _)))

/-- (JJ^*) is positive. -/
theorem twoform_energyOperator_positive (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    (twoform_energyOperator hQ K nu lam hlam).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).2
  constructor
  · intro x y
    let B := twoform_energyOperator hQ K nu lam hlam
    change inner ℝ (B x) y = inner ℝ x (B y)
    rw [← real_inner_comm x (B y), twoform_energyOperator_pairing, twoform_energyOperator_pairing,
      real_inner_comm]
  · intro x
    rw [twoform_energyOperator_pairing]
    exact real_inner_self_nonneg

private theorem twoform_energyOperator_apply_norm_le (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (F : P) :
    ‖twoform_energyOperator hQ K nu lam hlam F‖ ≤ lam⁻¹ * ‖F‖ := by
  let B := twoform_energyOperator hQ K nu lam hlam
  let A := twoform_energyAdjoint hQ K nu lam hlam
  change ‖B F‖ ≤ _
  by_cases hn : ‖B F‖ = 0
  · rw [hn]
    exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg _)
  have he : inner ℝ (B F) F = ‖A F‖ ^ 2 := by
    rw [twoform_energyOperator_pairing, real_inner_self_eq_norm_sq]
  have hl : lam * ‖B F‖ ^ 2 ≤ ‖A F‖ ^ 2 :=
    twoform_energyInclusion_lower hQ K nu lam hlam (A F)
  have hC := real_inner_le_norm (B F) F
  rw [he] at hC
  have hc : ‖B F‖ * (lam * ‖B F‖) ≤ ‖B F‖ * ‖F‖ := by
    rw [show ‖B F‖ * (lam * ‖B F‖) = lam * ‖B F‖ ^ 2 by ring]
    exact hl.trans hC
  rw [← div_eq_inv_mul, le_div_iff₀ hlam, mul_comm ‖B F‖ lam]
  have hh : lam * ‖B F‖ ≤ ‖F‖ :=
    (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).mp hc
  exact hh

/-- The operator upper bound by the inverse discount, in quadratic order. -/
theorem twoform_energyOperator_le_discount (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    (lam⁻¹ • (1 : P →L[ℝ] P) - twoform_energyOperator hQ K nu lam hlam).IsPositive := by
  let B := twoform_energyOperator hQ K nu lam hlam
  apply (ContinuousLinearMap.isPositive_iff _).2
  refine ⟨?_, fun F => ?_⟩
  · intro x y
    have he : inner ℝ (B x) y = inner ℝ x (B y) :=
      (twoform_energyOperator_positive hQ K nu lam hlam).inner_left_eq_inner_right x y
    change inner ℝ (lam⁻¹ • x - B x) y = inner ℝ x (lam⁻¹ • y - B y)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he]
  · change 0 ≤ inner ℝ (lam⁻¹ • F - B F) F
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    apply sub_nonneg.mpr
    change inner ℝ (B F) F ≤ _
    exact (real_inner_le_norm (B F) F).trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (twoform_energyOperator_apply_norm_le hQ K nu lam hlam F)
        (norm_nonneg _))

end SpontaneousStochasticity.Twoform
