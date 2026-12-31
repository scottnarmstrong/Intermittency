module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.RegAB.Size
import Mathlib.Tactic.Ring

/-!
# Size on a child window

The volume scaling and normalization estimate in Step 1 of
AZ Lemma l.wt.recursion (08:313).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- Step 1 of Lemma l.wt.recursion. Restricting a normalized pair to a child
costs at most (C_h = 2\cdot3^{(1+d/2)h}). -/
theorem child_normalizedSize_le_badConstant {σbar : ℤ → ℝ} (hσ : ∀ i, 0 < σbar i)
    {Cδ γ : ℝ} (hγ : γ ≤ 1 / 4) {h : ℕ} {w : Window d} {j : Fin d → ℤ}
    (hj : j ∈ cellIndex d 0 h)
    (hratio : σbar w.scale ≤ 2 * (3 : ℝ) ^ (γ * (h : ℝ)) * σbar (w.scale - h))
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict w.carrier)) (g : Vec d → Vec d)
    (hN : normalizedSize σbar Cδ w.scale w.carrier u g ≤ 1) :
    normalizedSize σbar Cδ (childWindow h w j).scale (childWindow h w j).carrier u g ≤
      ENNReal.ofReal (badConstant d h) := by
  let v := childWindow h w j
  have hdif : (w.scale : ℝ) - (v.scale : ℝ) = h := by
    change (w.scale : ℝ) - ((w.scale - (h : ℤ) : ℤ) : ℝ) = h
    push_cast
    ring
  have hsub := carrier_childWindow_subset (w := w) hj
  have hosc := cubeOscillation_le_of_subset v.rot.2 w.rot.2 hsub hu
  rw [hdif, show (h : ℝ) * (d + 2) / 2 = (1 + (d : ℝ) / 2) * h by ring] at hosc
  have hforce := AnomalousScaling.Prelim.sizeDelta_le_of_diffusivityRatio (l := w.scale) (l' := v.scale) (γ := γ) hσ hsub
    (by rw [hdif]; exact hratio) g
  rw [hdif] at hforce
  have hP : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (h : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hc : 2 * (3 : ℝ) ^ (-((1 / 2 - γ) * (h : ℝ))) ≤ badConstant d h := by
    have H : (3 : ℝ) ^ (-((1 / 2 - γ) * (h : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (mul_nonneg (by linarith only [hγ]) (Nat.cast_nonneg _)))
    exact mul_le_mul_of_nonneg_left (H.trans hP) two_pos.le
  change normalizedSize σbar Cδ v.scale v.carrier u g ≤ _
  rw [normalizedSize]
  calc
    _ ≤ ENNReal.ofReal (badConstant d h) *
        normalizedSize σbar Cδ w.scale w.carrier u g := by
      rw [normalizedSize, mul_add, mul_left_comm (ENNReal.ofReal (badConstant d h))]
      refine add_le_add ?_ (mul_le_mul_right (hforce.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal hc) _)) _)
      refine (ENNReal.ofReal_le_ofReal hosc).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
        unfold badConstant
        linarith only [hP])) _
    _ ≤ ENNReal.ofReal (badConstant d h) := by
      simpa only [mul_one] using mul_le_mul_right hN (ENNReal.ofReal (badConstant d h))

end AnomalousScaling.Weighted
