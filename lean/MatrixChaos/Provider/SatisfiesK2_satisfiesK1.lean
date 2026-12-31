module

public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Kernel.K2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proof of `MatrixChaos.SatisfiesK2.satisfiesK1`: (K2) implies (K1)
(`01-statements.tex:327`, asserted there without proof). The Hölder exponent is `η = 1` (the kernel is Lipschitz) and
the decay exponent is `α = 1` (the kernel has compact support). -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem SatisfiesK2.satisfiesK1 (_hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesK2 k₀ κ₀ φ) : SatisfiesK1 k₀ := by
  obtain ⟨L, hL, hlip⟩ := Kernel.k2_exists_abs_sub_le h
  have hcont : Continuous k₀ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun z w => by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip z w).continuous
  have hsupp : HasCompactSupport k₀ :=
    .intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) fun z hz =>
      Kernel.k2_eq_zero h (le_of_lt (by simpa using hz))
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  simp only [Real.norm_eq_abs] at hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h0 : 0 < k₀ 0 := (Kernel.k2_apply_zero h).symm ▸ h.1
  refine ⟨hcont, ⟨C, hC⟩, Kernel.k2_isPosDefKernel h, h0, 1, 1, L + 1, 2 * C + 1, one_pos, one_pos,
    by linarith, by linarith, fun z _ => ?_, fun z => ?_⟩
  · rw [Real.rpow_one]
    have := hlip 0 z
    rw [zero_sub, norm_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · nlinarith [hC z, abs_nonneg (k₀ z), norm_nonneg z]
    · rw [Kernel.k2_eq_zero h hz, abs_zero, zero_mul]
      linarith

end MatrixChaos.Provider
