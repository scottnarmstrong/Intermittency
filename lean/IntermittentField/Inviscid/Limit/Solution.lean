module

public import IntermittentField.Inviscid.Limit.Exists
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Frozen.isInviscidLimit_unique
import IntermittentField.Frozen.inviscidSolution_eq

/-!
# `inviscidSolution` is the limit, Hölder and linear (07:111, Step 6)

From `ivlim_ae_exists` and the uniqueness `isInviscidLimit_unique` / `inviscidSolution_eq`: almost surely for all `m`
and `ξ` the limit exists and is unique, `inviscidSolution` is it, it is `C^α` for the sup norm of `Vec d`, and it is
linear in `ξ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ivlim_euclideanDist_le (x y : Vec d) : euclideanDist x y ≤ Real.sqrt d * ‖x - y‖ := by
  unfold euclideanDist euclideanNorm vecNormSq vecDot
  set z := x - y with hz
  calc √(∑ i, z i * z i) ≤ √(d * ‖z‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc ∑ i, z i * z i ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have := norm_le_pi_norm z i
              rw [Real.norm_eq_abs] at this
              nlinarith [abs_nonneg (z i), sq_abs (z i)]
          _ = d * ‖z‖ ^ 2 := by simp
    _ = Real.sqrt d * ‖z‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]

omit [NeZero d] in
/-- The sup-norm form of Hölder continuity. -/
private theorem ivlim_holder_sup {α : ℝ} (hα : 0 ≤ α) {U : Set (Vec d)} {u : Vec d → ℝ}
    (h : ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ K * euclideanDist x y ^ α) :
    ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ K * ‖x - y‖ ^ α := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 0 * Real.sqrt d ^ α, fun x hx y hy ↦ ?_⟩
  have hD : 0 ≤ euclideanDist x y := euclideanNorm_nonneg _
  calc |u x - u y| ≤ K * euclideanDist x y ^ α := hK x hx y hy
    _ ≤ max K 0 * euclideanDist x y ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD _)
    _ ≤ max K 0 * (Real.sqrt d * ‖x - y‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD (ivlim_euclideanDist_le x y) hα) (le_max_right _ _)
    _ = _ := by rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), mul_assoc]

/-- Almost surely, for all `m` and `ξ` the inviscid limit exists and is unique (the statement of
`existsUnique_isInviscidLimit`). -/
theorem ivlim_ae_existsUnique (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  obtain ⟨γA, hγA, h⟩ := ivlim_ae_exists d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, -, h⟩ := h γ hγ hle
  filter_upwards [h M hM hrot] with ω hω m ξ
  obtain ⟨u, hu, -⟩ := hω m ξ
  exact ⟨u, hu, fun v hv ↦ isInviscidLimit_unique hv hu⟩

/-- Almost surely, for all `m` and `ξ`: `inviscidSolution` is the limit and is `C^α` on `□̄_m` (sup norm). -/
theorem ivlim_ae_inviscidSolution (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ α : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
        IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) m), ∀ y ∈ closure (cube (0 : Vec d) m),
          |inviscidSolution m ξ ω x - inviscidSolution m ξ ω y| ≤ K * ‖x - y‖ ^ α) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (a b : ℝ) (ξ η : Vec d),
        inviscidSolution m (a • ξ + b • η) ω =
          a • inviscidSolution m ξ ω + b • inviscidSolution m η ω) := by
  obtain ⟨γA, hγA, h⟩ := ivlim_ae_exists d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := h γ hγ hle
  refine ⟨α, hα, fun M hM hrot ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [h M hM hrot] with ω hω m ξ
    obtain ⟨u, hu, hK⟩ := hω m ξ
    rw [inviscidSolution_eq hu]
    exact ⟨hu, ivlim_holder_sup (by linarith [hα.1]) hK⟩
  · filter_upwards [h M hM hrot] with ω hω m a b ξ η
    obtain ⟨u, hu, -⟩ := hω m ξ
    obtain ⟨v, hv, -⟩ := hω m η
    rw [inviscidSolution_eq (ivlim_isInviscidLimit_comb (c := a) (c' := b) hu hv), inviscidSolution_eq hu,
      inviscidSolution_eq hv]
    rfl

end IntermittentField
