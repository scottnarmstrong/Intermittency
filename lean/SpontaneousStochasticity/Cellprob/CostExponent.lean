module

public import SpontaneousStochasticity.Cellprob.Factors
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.LiminfLimsup

/-! # Extending bounded liminf from rational cost exponents -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

/-- At a nonnegative top level the larger exponent costs at most the
corresponding power of the top side length. -/
theorem cellCostFactor_le_of_exponent_le {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (hQ : 0 ≤ Q.scale) (nu : {v : ℝ // 0 < v})
    {eta' eta : ℝ} (heta : eta' ≤ eta) :
    cellCostFactor hg j Q nu eta ≤
      ENNReal.ofReal (cubeScaleFactor Q ^ (eta - eta')) * cellCostFactor hg j Q nu eta' := by
  let c := ENNReal.ofReal (cubeScaleFactor Q ^ (eta - eta'))
  have hQ1 : 1 ≤ cubeScaleFactor Q := by
    unfold cubeScaleFactor
    exact one_le_zpow₀ (by norm_num) hQ
  have hc : 1 ≤ c := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hQ1 (sub_nonneg.mpr heta))
  rw [cellCostFactor]
  apply sup_le
  · have h1 : (1 : ℝ≥0∞) ≤ cellCostFactor hg j Q nu eta' := le_sup_left
    exact hc.trans (le_mul_of_one_le_right' h1)
  · refine iSup_le fun D => iSup_le fun reverse => ?_
    let r := cubeScaleFactor D.2.1
    let a := Cellpair.anchoredCellCoeff hg j (cubeDomain D.2.1) nu reverse
    let b := matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain D.2.1) a)
    have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
    have hrQ : r ≤ cubeScaleFactor Q := by
      change cubeScaleFactor D.2.1 ≤ cubeScaleFactor Q
      rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth D.2.2]
      exact div_le_self (by dsimp [cubeScaleFactor]; positivity) (one_le_pow₀ (by norm_num))
    have hb : 0 ≤ b := norm_nonneg _
    have hcoe : ∀ F : ℝ, 0 ≤ F → ENNReal.ofReal (cubeScaleFactor Q ^ (eta - eta') * F) =
        c * ENNReal.ofReal F := fun _ _ =>
      ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hQ1) _)
    change ENNReal.ofReal (r ^ (gamma + eta) * b) ≤ _
    calc
      _ = ENNReal.ofReal (r ^ (eta - eta') * (r ^ (gamma + eta') * b)) := by
        rw [← mul_assoc, ← Real.rpow_add hr, show eta - eta' + (gamma + eta') = gamma + eta by ring]
      _ ≤ ENNReal.ofReal (cubeScaleFactor Q ^ (eta - eta') * (r ^ (gamma + eta') * b)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hr.le hrQ (sub_nonneg.mpr heta))
          (mul_nonneg (Real.rpow_nonneg hr.le _) hb))
      _ = c * ENNReal.ofReal (r ^ (gamma + eta') * b) :=
        hcoe _ (mul_nonneg (Real.rpow_nonneg hr.le _) hb)
      _ ≤ c * cellCostFactor hg j Q nu eta' := by
        apply mul_le_mul_right
        apply le_sup_of_le_right
        let F (D : CellIndex Q) (sign : Bool) :=
          ENNReal.ofReal (cubeScaleFactor D.2.1 ^ (gamma + eta') *
            matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain D.2.1)
              (Cellpair.anchoredCellCoeff hg j (cubeDomain D.2.1) nu sign)))
        exact (le_iSup (F D) reverse).trans (le_iSup (fun X => ⨆ sign, F X sign) D)

/-- The countable rational family of liminf conditions implies all positive
real exponent increments on the same sample. -/
theorem cellCostFactor_liminf_lt_top_of_rat {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (hQ : 0 ≤ Q.scale)
    (h : ∀ q : ℚ, 0 < q →
      liminf (fun i => cellCostFactor hg j Q (cellDyadicViscosity i) q) atTop < ⊤)
    {eta : ℝ} (heta : 0 < eta) :
    liminf (fun i => cellCostFactor hg j Q (cellDyadicViscosity i) eta) atTop < ⊤ := by
  obtain ⟨q, hq0, hqη⟩ := exists_rat_btwn heta
  have hl := h q (by exact_mod_cast hq0)
  obtain ⟨B, hB, hBtop⟩ := exists_between hl
  have hf : ∃ᶠ i in atTop, cellCostFactor hg j Q (cellDyadicViscosity i) q < B :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le (x := ⊤) _ (fun _ => le_top)) hB
  let c := ENNReal.ofReal (cubeScaleFactor Q ^ (eta - (q : ℝ)))
  have hb : liminf (fun i => cellCostFactor hg j Q (cellDyadicViscosity i) eta) atTop ≤ c * B :=
    liminf_le_of_frequently_le' (hf.mono fun i hi =>
      (cellCostFactor_le_of_exponent_le hg j Q hQ _ hqη.le).trans (mul_le_mul_right hi.le c))
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop)

end SpontaneousStochasticity.Cellprob
