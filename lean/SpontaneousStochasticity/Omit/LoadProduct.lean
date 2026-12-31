module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ForcingHolder

/-! # The centered upper-shell load on the expansion box -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Pairing Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- Apply the centered forcing estimate at the large-box scale. The
normalized Hölder size of the true load is bounded by the product of the
normalized derivative gauge of the skew and the normalized size of the
stationary potential. -/
theorem exists_omission_large_load_product (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j : ℤ) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (H : Vec d → Mat d), ContDiffOn ℝ 2 H U → (∀ x ∈ U, (H x).transpose = -H x) →
      ∀ u : Vec d → ℝ,
      pairingHolderSeminormOn U (1 - β) u < ⊤ →
      let F := fun x => (u x - volumeAverage U u) • blockColumnDivergence H x
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
          pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤
        ENNReal.ofReal C * forcingHolderGauge j σ U H *
          (ENNReal.ofReal ((3 : ℝ) ^ (-β * (j : ℝ))) * pairingHolderSeminormOn U (1 - β) u) := by
  obtain ⟨C, hC, h⟩ := Blocksetup.forcingHolderStmt_cond d
  refine ⟨C, hC, ?_⟩
  intro z j σ β hσ hβ hβ₁ U H hH hskew u hu F
  have hbound := h j j le_rfl (by omega) z σ β hσ hβ hβ₁ H hH hskew u hu
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), mul_assoc]
  calc
    _ ≤ ENNReal.ofReal σ⁻¹ *
        (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) +
          ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j F) :=
      mul_le_mul_right (le_add_of_nonneg_right bot_le) _
    _ ≤ _ := by simpa only [mul_assoc] using hbound

end SpontaneousStochasticity.Omit
