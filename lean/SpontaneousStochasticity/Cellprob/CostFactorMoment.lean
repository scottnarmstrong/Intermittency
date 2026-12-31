module

public import SpontaneousStochasticity.Cellprob.CostMoment
public import SpontaneousStochasticity.Cellprob.CostFactorSum
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Counting cells in the moments of the weighted cost factor -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

/-- Sum the cost moments over both signs and over the countable cell family.
The right side is the exact scale count in the source moment bound. -/
theorem cellCostFactor_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hsmall : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hg0 : gamma ≤ gamma0) (p : ℝ), 1 ≤ p →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P)
            (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v})
            (eta : ℝ), (d : ℝ) < eta * p →
            let hgamma := ⟨hg, hg0.trans hsmall⟩
            (∫⁻ j : OmegaReg d gamma, cellCostFactor hgamma j Q nu eta ^ p
              ∂Measure.comap Subtype.val P.toMeasure) ≤
                1 + C * ∑' n : ℕ, ENNReal.ofReal
                  ((3 : ℝ) ^ (d * n : ℕ) * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (eta * p)) := by
  obtain ⟨g₀, hg₀, hs, hmoment⟩ := cellCost_moments d hd cstar hcstar
  refine ⟨g₀, hg₀, hs, ?_⟩
  intro gamma hg hgamma p hp
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨C, hC, hcost⟩ := hmoment gamma hg hgamma p hp
  refine ⟨C, hC, ?_⟩
  intro P hP Q nu eta _ hγ
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  let : IsProbabilityMeasure mu := cellprob_isProbabilityMeasure_regular P hP
  let f (D : CellIndex Q) (sign : Bool) (j : OmegaReg d gamma) :=
    ENNReal.ofReal (cubeScaleFactor D.2.1 ^ (gamma + eta) *
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain D.2.1)
        (Cellpair.anchoredCellCoeff hγ j (cubeDomain D.2.1) nu sign)))
  let F (D : CellIndex Q) (j : OmegaReg d gamma) := f D false j ^ p + f D true j ^ p
  have hF (D : CellIndex Q) : Measurable (F D) := by
    have hm (sign : Bool) : Measurable (f D sign) :=
      ENNReal.measurable_ofReal.comp ((measurable_cellCost hγ D.2.1 nu sign).const_mul _)
    exact ((hm false).pow_const p).add ((hm true).pow_const p)
  have hpoint (j : OmegaReg d gamma) : cellCostFactor hγ j Q nu eta ^ p ≤ 1 + ∑' D, F D j := by
    let B : ℝ≥0∞ := 1 + ∑' D, F D j
    have h1 : 1 ≤ B := le_self_add
    have hle : cellCostFactor hγ j Q nu eta ≤ B ^ p⁻¹ := by
      unfold cellCostFactor
      refine sup_le ?_ (iSup_le (fun D => iSup_le (fun sign => ?_)))
      · simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hp0.le)
      · change f D sign j ≤ _
        have H : f D sign j ^ p ≤ B := by
          refine le_trans ?_ ((ENNReal.le_tsum D).trans le_add_self)
          cases sign
          · exact le_self_add
          · exact le_add_self
        simpa only [ENNReal.rpow_rpow_inv hp0.ne'] using
          ENNReal.rpow_le_rpow H (inv_nonneg.mpr hp0.le)
    simpa only [ENNReal.rpow_inv_rpow hp0.ne'] using ENNReal.rpow_le_rpow hle hp0.le
  let w (n : ℕ) := ENNReal.ofReal ((cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (eta * p))
  have hcell (D : CellIndex Q) : (∫⁻ j, F D j ∂mu) ≤ w D.1 * C := by
    let R := D.2.1
    let r := cubeScaleFactor R
    have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
    let g (sign : Bool) (j : OmegaReg d gamma) :=
      ENNReal.ofReal (r ^ gamma * matrixNorm
        (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (Cellpair.anchoredCellCoeff hγ j (cubeDomain R) nu sign))) ^ p
    have hfg (sign : Bool) (j : OmegaReg d gamma) : f D sign j ^ p =
        w D.1 * g sign j := by
      change ENNReal.ofReal (r ^ (gamma + eta) * _) ^ p = _
      rw [Real.rpow_add hr, mul_comm (r ^ gamma) (r ^ eta), mul_assoc (r ^ eta),
        ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le eta) hp0.le,
        ← Real.rpow_mul hr.le]
      change ENNReal.ofReal (r ^ (eta * p)) * g sign j = w D.1 * g sign j
      dsimp only [w, r, R]
      rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth D.2.2]
    have hg (sign : Bool) : Measurable (g sign) :=
      (ENNReal.measurable_ofReal.comp ((measurable_cellCost hγ R nu sign).const_mul _)).pow_const p
    have hc : (∫⁻ j, g false j + g true j ∂mu) ≤ C := by
      have hh := hcost P hP R.scale (cubeCenter R) nu
      dsimp only at hh
      have hf (j : OmegaReg d gamma) : cellCostAt hγ j R.scale (cubeCenter R) nu =
          matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
            (Cellpair.anchoredCellCoeff hγ j (cubeDomain R) nu false)) :=
        cellCostAt_eq_signed_cellCost hγ j R nu false
      have ht (j : OmegaReg d gamma) : cellCostAt hγ (Gauge.negateOmegaReg j) R.scale (cubeCenter R) nu =
          matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
            (Cellpair.anchoredCellCoeff hγ j (cubeDomain R) nu true)) :=
        cellCostAt_eq_signed_cellCost hγ j R nu true
      simp_rw [ht, hf] at hh
      have hrpow : r ^ gamma = (3 : ℝ) ^ (gamma * (R.scale : ℝ)) := by
        change ((3 : ℝ) ^ R.scale) ^ gamma = _
        rw [← Real.rpow_intCast_mul (by norm_num), mul_comm]
      dsimp only [g]
      simp_rw [hrpow]
      exact hh
    change (∫⁻ j, f D false j ^ p + f D true j ^ p ∂mu) ≤ _
    simp_rw [hfg, ← mul_add]
    have hpw : AEMeasurable (fun j => g false j + g true j) mu :=
      ((hg false).add (hg true)).aemeasurable
    rw [lintegral_const_mul'' _ hpw]
    exact mul_le_mul_right hc _
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun D => (hF D).aemeasurable)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑' D : CellIndex Q, w D.1 * C := ENNReal.tsum_le_tsum hcell
    _ = _ := by
      rw [ENNReal.tsum_mul_right, mul_comm (∑' D : CellIndex Q, w D.1) C, ENNReal.tsum_sigma']
      congr 1
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
        descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [w]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]

end SpontaneousStochasticity.Cellprob
