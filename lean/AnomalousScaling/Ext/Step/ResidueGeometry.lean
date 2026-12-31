module

public import AnomalousScaling.SecondOrder.Chain1.Geometry
import AnomalousScaling.SecondOrder.Slopes.Sigma

/-! # The two configurations at a residue step

The top of the chain gives the two-level configuration for the size
envelope. The full residue block gives the configuration for the slope.
-/

public section

namespace AnomalousScaling.Step

open AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel

/-- At the top of the chain the configurations for the size and slope
envelopes share the window of scale `L'`. -/
theorem step_residue_configurations {n L' L m : ℤ} {h r b J j J₀ : ℕ}
    (hh : 0 < h) (hr : r < h) (hJ : 1 ≤ J) (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1)
    (hb : J₀ ≤ b) (hL' : L' = residueScale n h r (b - 1 - j))
    (hL : L = residueScale n h r (b - 1)) (hm : m = residueScale n h r b) :
    IsTwoScales n h J₀ (j + 3 * J + 3) 0 L' L m ∧
      L' + J * (h : ℤ) ≤ L ∧ ∃ k, IsTwoScales n h J₀ (j + 3 * J + 3) 0 k L' L := by
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh
  have hJZ : (0 : ℤ) < J := by exact_mod_cast (zero_lt_one.trans_le hJ)
  let w := (J : ℤ) * h
  have hw : 0 < w := mul_pos hJZ hhZ
  have hL₁ : L' = residueScale n h r ((b : ℤ) - 1 - j) := by
    rw [hL']
  have hL₂ : L = residueScale n h r ((b : ℤ) - 1) := by
    rw [hL]
  have hwL : w ≤ L' - (n + 2) := by
    have H := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hhZ.le
    rw [hL₁, residueScale]
    dsimp only [w]
    omega
  have hLL' : L - L' = (j : ℤ) * h := by rw [hL₂, hL₁, residueScale, residueScale]; ring
  have hmL : m - L = h := by rw [hm, hL₂, residueScale, residueScale]; ring
  have hLag : L' + w ≤ L := by
    have H := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ j by omega) hhZ.le
    dsimp only [w]
    omega
  refine ⟨?_, hLag, ⟨soScale n L' L w (soTop n L' w - 2), ?_⟩⟩
  · rw [hJ₀]
    exact so_isTwoScales hh (by omega) hLL' hmL (by omega)
  · have H := (so_chain_scales hh hr hJ hj hJ₀ hb hL₁ hL₂
      (s := soTop n L' w) (two_le_soTop hw hwL) le_rfl).1
    rw [soScale_top, soScale_top_sub_one hw hwL] at H
    exact H

end AnomalousScaling.Step
