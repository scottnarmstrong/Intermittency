module

public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.PositiveResolvent
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Minimal lifts and approximation by the range of the two-load operator -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Filter Interfaces.Twoform
open scoped Ring Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A positive square root has the same kernel as its square. -/
theorem current_squareRoot_ker {B S : H →L[ℝ] H} (hS : isPositiveSquareRoot B S) :
    S.ker = B.ker := by
  ext x
  rw [← hS.2]
  change S x = 0 ↔ S (S x) = 0
  constructor
  · intro hx
    rw [hx, map_zero]
  · intro hx
    have h := hS.1.isSymmetric x (S x)
    change inner ℝ (S x) (S x) = inner ℝ x (S (S x)) at h
    rw [hx, inner_zero_right, inner_self_eq_zero] at h
    exact h

variable [CompleteSpace H]

/-- An orthogonal lift realizes the least squared norm in the Legendre formula.
Conditional on `e.legendre`. -/
theorem current_conjugate_eq_norm_sq_cond (h_legendre : legendreStmt.{u})
    {B S : H →L[ℝ] H} (hB : B.IsPositive) (hS : isPositiveSquareRoot B S)
    {Y : H} (hY : Y ∈ B.kerᗮ) :
    twoLoadConjugate B (S Y) = ((‖Y‖ ^ 2 : ℝ) : EReal) := by
  rw [h_legendre H B hB S hS]
  apply le_antisymm
  · apply sInf_le
    exact ⟨Y, rfl, rfl⟩
  · apply le_sInf
    rintro _ ⟨Z, hZ, rfl⟩
    have hdiff : Z - Y ∈ S.ker := by
      change S (Z - Y) = 0
      rw [map_sub, hZ, sub_self]
    rw [← current_squareRoot_ker hS] at hY
    have hp : inner ℝ (Z - Y) Y = 0 := hY _ hdiff
    have hp' : inner ℝ Y (Z - Y) = 0 := (real_inner_comm _ _).trans hp
    have hnorm := norm_add_sq_real Y (Z - Y)
    have hsum : Y + (Z - Y) = Z := by
      rw [add_comm, sub_add_cancel]
    rw [hp', mul_zero, add_zero, hsum] at hnorm
    exact EReal.coe_le_coe (by linarith only [hnorm, sq_nonneg ‖Z - Y‖])

/-- Every finite-form point has a lift orthogonal to the operator kernel.
Conditional on `e.legendre`. -/
theorem current_exists_minimal_lift_cond (h_legendre : legendreStmt.{u})
    {B S : H →L[ℝ] H} (hB : B.IsPositive) (hS : isPositiveSquareRoot B S)
    {X : H} (hX : twoLoadConjugate B X < ⊤) :
    ∃ Y, S Y = X ∧ Y ∈ B.kerᗮ ∧ twoLoadConjugate B X = ((‖Y‖ ^ 2 : ℝ) : EReal) := by
  have hpre : ∃ Z, S Z = X := by
    by_contra! h
    rw [h_legendre H B hB S hS] at hX
    have hempty : {a : EReal | ∃ Y : H, S Y = X ∧ a = ((‖Y‖ ^ 2 : ℝ) : EReal)} =
        ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨Y, hY, _⟩ => h Y hY
    rw [hempty, sInf_empty] at hX
    exact (lt_irrefl _) hX
  obtain ⟨Z, hZ⟩ := hpre
  let : CompleteSpace S.ker := S.isClosed_ker.completeSpace_coe
  obtain ⟨K, hK, Y, hY, hsum⟩ := S.ker.exists_add_mem_mem_orthogonal Z
  have hSY : S Y = X := by
    rw [hsum, map_add, show S K = 0 from hK, zero_add] at hZ
    exact hZ
  rw [current_squareRoot_ker hS] at hY
  exact ⟨Y, hSY, hY, hSY ▸ current_conjugate_eq_norm_sq_cond h_legendre hB hS hY⟩

private theorem current_resolventProduct_commute {B S : H →L[ℝ] H}
    (hB : B.IsPositive) (h : Commute S B) {delta : ℝ} (hd : 0 < delta) :
    Commute S (B * (B + delta • 1)⁻¹ʳ) := by
  have hshift : Commute S (B + delta • 1) := h.add_right ((Commute.one_right S).smul_right delta)
  have hu := current_positive_add_smul_one_isUnit hB hd
  refine h.mul_right ?_
  rw [← hu.unit_spec, Ring.inverse_unit]
  exact Commute.units_inv_right (hu.unit_spec.symm ▸ hshift)

omit [CompleteSpace H] in
private theorem current_resolventProduct_mem_orthogonal {B : H →L[ℝ] H}
    (hB : B.IsPositive) {delta : ℝ} (Y : H) :
    (B * (B + delta • 1)⁻¹ʳ) Y ∈ B.kerᗮ := by
  intro k hk
  change inner ℝ k (B ((B + delta • 1)⁻¹ʳ Y)) = 0
  rw [← hB.isSymmetric.apply_clm, show B k = 0 from hk, inner_zero_left]

/-- The regularized range points converge in norm and in form value.
Conditional on `e.legendre`. -/
theorem currents_range_density_cond (h_legendre : legendreStmt.{u})
    {B S : H →L[ℝ] H} (hB : B.IsPositive) (hS : isPositiveSquareRoot B S)
    {X : H} (hX : twoLoadConjugate B X < ⊤) :
    let T := fun delta : ℝ => B * (B + delta • 1)⁻¹ʳ
    (∀ delta > 0, T delta X ∈ B.range) ∧
    Tendsto (fun delta => T delta X) (𝓝[>] 0) (𝓝 X) ∧
    Tendsto (fun delta => twoLoadConjugate B (T delta X)) (𝓝[>] 0)
      (𝓝 (twoLoadConjugate B X)) := by
  obtain ⟨Y, rfl, hY, hq⟩ := current_exists_minimal_lift_cond h_legendre hB hS hX
  intro T
  have hcomm : Commute S B := by
    have hsq : S * S = B := hS.2
    rw [← hsq]
    exact (Commute.refl S).mul_right (Commute.refl S)
  have hpoint {delta : ℝ} (hd : 0 < delta) : T delta (S Y) = S (T delta Y) := by
    exact congrArg (fun A : H →L[ℝ] H => A Y)
      (current_resolventProduct_commute hB hcomm hd).eq.symm
  have hYlim := current_positive_resolventProduct_tendsto hB hY
  refine ⟨fun delta _ => ⟨(B + delta • 1)⁻¹ʳ (S Y), rfl⟩, ?_, ?_⟩
  · apply (S.continuous.continuousAt.tendsto.comp hYlim).congr'
    exact eventually_mem_nhdsWithin.mono fun delta hd => (hpoint hd).symm
  · rw [hq]
    apply (continuous_coe_real_ereal.continuousAt.tendsto.comp (hYlim.norm.pow 2)).congr'
    refine eventually_mem_nhdsWithin.mono fun delta hd => ?_
    change ((‖T delta Y‖ ^ 2 : ℝ) : EReal) = twoLoadConjugate B (T delta (S Y))
    rw [hpoint hd, current_conjugate_eq_norm_sq_cond h_legendre hB hS]
    exact current_resolventProduct_mem_orthogonal hB Y

end SpontaneousStochasticity.Current
