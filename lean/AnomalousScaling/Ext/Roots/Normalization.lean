module

public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Weighted.Defs.Homogeneity

/-!
# Spatial normalization at a root

The spatial oscillation in the size of AZ Definition 5.5 is measured in
normalized L². The same normalization applies at every moment order in
*The multifractal structure*, Section 6.1.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling.Root

/-- Scaling a pair of positive finite size by the reciprocal of its size gives
unit size on the same window and with the same diffusivities. -/
theorem normalizedSize_inv_toReal_smul {d : ℕ} (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ)
    (W : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d)
    (hpos : normalizedSize σbar Cδ l W u g ≠ 0) (hfin : normalizedSize σbar Cδ l W u g ≠ ⊤) :
    let t := (normalizedSize σbar Cδ l W u g).toReal
    normalizedSize σbar Cδ l W (fun y ↦ t⁻¹ * u y) (fun y ↦ t⁻¹ • g y) = 1 := by
  intro t
  have ht : 0 < t := ENNReal.toReal_pos hpos hfin
  rw [Weighted.normalizedSize_smul σbar Cδ l W (inv_pos.mpr ht)]
  change ENNReal.ofReal t⁻¹ * normalizedSize σbar Cδ l W u g = 1
  have he : normalizedSize σbar Cδ l W u g = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal hfin).symm
  rw [he]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]

end AnomalousScaling.Root
