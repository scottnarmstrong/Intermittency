module

public import AZCondensed.Frozen.Defs.homogenizationError
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-! The squared homogenization error as a sum over descendant depths. -/

public section

open Homogenization

namespace AZCondensed.Necas

variable {d : ℕ}

/-- Equation (3.4). The square of the homogenization error is the discounted sum of the largest atom
at each descendant scale. -/
theorem homogenizationError_sq_eq_tsum (z : Vec d) (m : ℤ)
    (a : CoeffField d) (σ s : ℝ) (hs : 0 < s) :
    homogenizationError z m s a σ ^ 2 =
      (1 - (3 : ℝ) ^ (-2 * s)) *
        ∑' n : ℕ, (3 : ℝ) ^ (-2 * s * (n : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
            homogenizationAtom
              (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ)) (m - (n : ℤ))) a σ := by
  unfold homogenizationError
  apply Real.sq_sqrt
  refine mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le))) (tsum_nonneg fun n ↦ ?_)
  refine mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.iSup_nonneg fun i ↦ Real.sSup_nonneg ?_)
  rintro r ⟨b, _, e, _, rfl⟩
  exact responseJ_nonneg _ _ _ b

end AZCondensed.Necas
