module

public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # Restricting the large centered load to the pairing patches -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Pairing
open scoped ENNReal

/-- The same large-cube-centered load can be used on each smaller
patch. Its local seminorm is finite on the closed patch and the
normalized local bound is at most the normalized large-box bound. -/
theorem omission_local_load_restriction {d : ℕ} {U Q : Set (Vec d)}
    (hUQ : closure U ⊆ Q) {β σ M : ℝ} (hβ : β ≤ 1) (hσ : 0 < σ)
    (m j : ℤ) (hm : m ≤ j) (F : Vec d → Vec d)
    (hF : ContinuousOn F (closure Q))
    (hN : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
      pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal M) :
    ContinuousOn F (closure U) ∧
      pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ ∧
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal M := by
  let L := pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F)
  have hL : L < ⊤ := by
    by_contra hn
    have he : L = ⊤ := top_unique (le_of_not_gt hn)
    change ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) * L ≤ _ at hN
    rw [he, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at hN
    exact ENNReal.ofReal_ne_top (top_unique hN)
  have hpower : (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤ (3 : ℝ) ^ ((1 - β) * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (sub_nonneg.mpr hβ))
  exact ⟨hF.mono (hUQ.trans subset_closure),
    (Perturb.perturb_holder_mono hUQ).trans_lt hL,
    (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpower (inv_nonneg.mpr hσ.le)))
      (Perturb.perturb_holder_mono (subset_closure.trans hUQ))).trans hN⟩

end SpontaneousStochasticity.Omit
