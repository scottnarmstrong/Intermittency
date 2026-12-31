module

public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.L2Ambient
import AZCondensed.Local.ShellA.NormSplit
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation

/-! Subtraction and centering for the partition forcing norm. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch01 (meanSquareDeviationVecOn meanSquareDeviationVecOn_eq_volumeAverage_vecNormSq_sub_of_memVectorL2)
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_l2_congr {S : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict S] g) : normalizedL2On S f = normalizedL2On S g := by
  have he : (∫ x in S, f x ^ 2) = ∫ x in S, g x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  unfold normalizedL2On volumeAverage
  rw [he]

/-- The mixed norm sees only the almost-everywhere forcing class. -/
theorem fracFullNorm_congr_ae (L : ℤ) {S : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict S] g) :
    Prelim.fracFullNorm L S f = Prelim.fracFullNorm L S g := by
  unfold Prelim.fracFullNorm
  have hl : normalizedL2On S (fun x ↦ euclideanNorm (f x)) =
      normalizedL2On S (fun x ↦ euclideanNorm (g x)) := shellB_l2_congr (h.fun_comp euclideanNorm)
  rw [Prelim.fracSeminorm_congr_ae _ _ h, hl]

private theorem shellB_fracFullNorm_neg (L : ℤ) (S : Set (Vec d)) (f : Vec d → Vec d) :
    Prelim.fracFullNorm L S (-f) = Prelim.fracFullNorm L S f := by
  have he (x y : Vec d) : -f x - -f y = -(f x - f y) := by abel
  simp only [Prelim.fracFullNorm, Prelim.fracSeminorm, Pi.neg_apply, he,
    ← euclideanNorm_sq, euclideanNorm_neg]

/-- Subtracting two forcings costs at most the sum of their mixed norms. -/
theorem fracFullNorm_sub_le (L : ℤ) (S : Set (Vec d)) (hS : 0 < (volume S).toReal)
    {f g : Vec d → Vec d}
    (hf : MemVectorL2 S f) (hg : MemVectorL2 S g) :
    Prelim.fracFullNorm L S (f - g) ≤ Prelim.fracFullNorm L S f + Prelim.fracFullNorm L S g := by
  rw [sub_eq_add_neg, ← shellB_fracFullNorm_neg L S g]
  have h := fracFullNorm_add_restrict_le L (show S ⊆ S from le_rfl) hS hS f (-g) hf hg.neg
  rwa [div_self hS.ne', Real.sqrt_one, ENNReal.ofReal_one, one_mul] at h

/-- Subtracting the spatial mean does not increase the mixed norm. -/
theorem fracFullNorm_center_le (L : ℤ) (S : Set (Vec d))
    (hS : 0 < volume S) (hS' : volume S ≠ ⊤)
    {g : Vec d → Vec d} (hg : MemVectorL2 S g) :
    Prelim.fracFullNorm L S (fun y ↦ g y - volumeAverageVec S g) ≤ Prelim.fracFullNorm L S g := by
  let : IsFiniteMeasure (volumeMeasureOn S) := isFiniteMeasure_restrict.2 hS'
  unfold Prelim.fracFullNorm
  rw [Prelim.fracSeminorm_sub_const]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  unfold normalizedL2On
  simp_rw [euclideanNorm_sq]
  apply Real.sqrt_le_sqrt
  rw [← meanSquareDeviationVecOn_eq_volumeAverage_vecNormSq_sub_of_memVectorL2 hg]
  rw [show (fun y ↦ vecNormSq (g y)) = (fun y ↦ vecNormSq (g y - 0)) by simp,
    ← meanSquareDeviationVecOn_eq_volumeAverage_vecNormSq_sub_of_memVectorL2 hg]
  unfold meanSquareDeviationVecOn
  apply Finset.sum_le_sum
  intro j _
  have hj₂ := memScalarL2_coord_of_memVectorL2 hg j
  have hint := hj₂.integrable (by norm_num)
  have h := normalizedL2On_sub_average_le_sub_const hS hS' hint hj₂.integrable_sq (0 : ℝ)
  have hsq := pow_le_pow_left₀ (normalizedL2On_nonneg S _) h 2
  rw [normalizedL2On_sq, normalizedL2On_sq] at hsq
  exact hsq

end AZCondensed.Local
