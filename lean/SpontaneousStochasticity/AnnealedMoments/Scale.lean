module

public import SpontaneousStochasticity.Frozen.Defs.InviscidSpreadingLength
public import Algsuperdiff.Section5.Support.IntrinsicScale
public import Algsuperdiff.Section5.Support.AuxiliaryScale
import Algsuperdiff.Section5.Provider.PthMomentProcessScale

/-! # The SS spreading length and the centered exit exponent -/

public section

namespace SpontaneousStochasticity.AnnealedMoments

open Algsuperdiff.Section5.Support

/-- The intrinsic ABK scale is exactly the positive-viscosity SS spreading
length in the introduction. -/
theorem intrinsicScale_eq_ss_formula (nu cstar gamma : ℝ) (t : NNReal) :
    intrinsicScale nu cstar gamma (t : ℝ) =
      ((nu * (t : ℝ)) ^ (2 - gamma) + (cstar / gamma) * (t : ℝ) ^ (2 : ℕ)) ^
        (1 / (2 * (2 - gamma))) := by
  rw [intrinsicScale, div_eq_mul_inv cstar gamma, one_div]

/-- The positive-viscosity length dominates its inviscid counterpart. -/
theorem inviscidSpreadingLength_le_intrinsicScale {nu cstar gamma : ℝ} {t : NNReal}
    (hnu : 0 < nu) (hcstar : 0 < cstar)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (ht : 0 < t) :
    inviscidSpreadingLength hg hcstar t ≤ intrinsicScale nu cstar gamma (t : ℝ) := by
  have htR : 0 < (t : ℝ) := ht
  have hcg : 0 < cstar / gamma := div_pos hcstar hg.1
  have hq : 0 < 2 - gamma := by linarith only [hg.2]
  have hpower : 0 ≤ 1 / (2 * (2 - gamma)) := by positivity
  have hinv : inviscidSpreadingLength hg hcstar t =
      ((cstar / gamma) * (t : ℝ) ^ (2 : ℕ)) ^ (1 / (2 * (2 - gamma))) := by
    have hs : (Real.sqrt (cstar / gamma) * (t : ℝ)) ^ (2 : ℕ) =
        (cstar / gamma) * (t : ℝ) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt hcg.le]
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inviscidSpreadingLength]
    congr 1
    push_cast
    field_simp
  rw [intrinsicScale_eq_ss_formula, hinv]
  exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) hpower

/-- Beyond the SS spreading length the triadic exit exponent dominates the
squared dimensionless distance. -/
theorem sq_ratio_le_displacementMinScale {nu cstar gamma : ℝ} {t : NNReal}
    (hnu : 0 < nu) (hcstar : 0 < cstar) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hgc : gamma ≤ cstar) (ht : 0 < t) (m : ℤ)
    (hm : intrinsicScale nu cstar gamma (t : ℝ) ≤ (3 : ℝ) ^ m) :
    ((3 : ℝ) ^ m / intrinsicScale nu cstar gamma (t : ℝ)) ^ (2 : ℕ) ≤
      displacementMinScale nu cstar gamma (t : ℝ) m := by
  unfold displacementMinScale
  rw [mul_comm (2 : ℤ) m, zpow_mul]
  exact Algsuperdiff.Section5.Provider.sq_div_intrinsicScale_le_displacementMinScale
    hnu hcstar hg.1 (by linarith only [hg.2]) hgc ht hm

end SpontaneousStochasticity.AnnealedMoments
