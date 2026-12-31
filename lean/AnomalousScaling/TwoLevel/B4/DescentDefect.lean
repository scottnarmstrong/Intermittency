module

public import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.A1.FractionalSum
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# Splitting the descending-chain defect

In Step 4 the descending energy, fractional drift and partition forcing
have different majorants. Split the defect into these contributions
before applying the window and descent estimates.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder AnomalousScaling.Block
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_descent_frac_add (s : ℝ) (Q : Set (Vec d))
    {F G : Vec d → Vec d} (hF : MemVectorL2 Q F) (hG : MemVectorL2 Q G) :
    fracSeminorm s Q (F + G) ≤ fracSeminorm s Q F + fracSeminorm s Q G := by
  let H : Fin 2 → Vec d → Vec d := ![F, G]
  have h := fresh_fracSeminorm_finsetSum_le s Q Finset.univ H
    (fun i _ ↦ by
      fin_cases i
      · exact hF.aemeasurable
      · exact hG.aemeasurable)
  simpa only [Fin.sum_univ_two, H, Matrix.cons_val_zero, Matrix.cons_val_one] using h

private theorem twoRem_descent_L2_add {Q : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemVectorL2 Q F) (hG : MemVectorL2 Q G) :
    normalizedL2On Q (fun x ↦ vecNorm (F x + G x)) ≤
      normalizedL2On Q (fun x ↦ vecNorm (F x)) + normalizedL2On Q (fun x ↦ vecNorm (G x)) := by
  have hn (z : Vec d) : vecNorm (-z) = vecNorm z := by
    unfold vecNorm
    rw [WithLp.toLp_neg, norm_neg]
  simpa only [Pi.neg_apply, sub_neg_eq_add, hn] using
    os3_normalizedL2On_vecNorm_sub_le hF hG.neg

/-- Split the two sums inside the defect using the fractional and ordinary
Minkowski inequalities. The fractional terms are kept in the extended
nonnegative reals. -/
theorem twoRem_descending_split [NeZero d] {s σ ν : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (y : Vec d) (j : ℤ) (a : CoeffField d) (Du : Vec d → Vec d)
    {P drift B F H : Vec d → Vec d} (r : ℝ)
    (hP : MemVectorL2 (cube y j) P) (hDrift : MemVectorL2 (cube y j) drift)
    (hB : MemVectorL2 (cube y j) B) (hF : MemVectorL2 (cube y j) F)
    (hH : MemVectorL2 (cube y j) H) :
    let Q := cube y j
    let E (t : ℝ) := ENNReal.ofReal (homogErrorS t 1 y j a σ)
    let L2 (G : Vec d → Vec d) := ENNReal.ofReal (normalizedL2On Q fun p ↦ vecNorm (G p))
    ENNReal.ofReal (blkDefectR s σ ν y j a Du (P + drift) (B + F + r • H)) ≤
      E (1 / 16) * ENNReal.ofReal (foEnergy σ ν Q Du) +
        E (s / 8) * (1 + E (s / 8)) *
          (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (s * (j : ℝ))) *
            (fracSeminorm s Q P + fracSeminorm s Q drift)) +
        ENNReal.ofReal σ⁻¹ * (L2 B + L2 F + ENNReal.ofReal |r| * L2 H) := by
  intro Q E L2
  have hE₁ := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) 1 y j a σ
  have hE₂ := homogErrorS_nonneg (d := d) (s := s / 8) (by positivity) 1 y j a σ
  have hInv := inv_nonneg.2 hσ.le
  have hfrac : ENNReal.ofReal (foForcing σ s y j (P + drift)) ≤
      ENNReal.ofReal σ⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (s * (j : ℝ))) *
        (fracSeminorm s Q P + fracSeminorm s Q drift) := by
    unfold foForcing
    rw [ENNReal.ofReal_mul hInv, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_toReal_le.trans (twoRem_descent_frac_add s Q hP hDrift))
  have hL2 : L2 (B + F + r • H) ≤ L2 B + L2 F + ENNReal.ofReal |r| * L2 H := by
    have hr : MemVectorL2 Q (r • H) := hH.const_smul r
    have h := (twoRem_descent_L2_add (hB.add hF) hr).trans
      (add_le_add (twoRem_descent_L2_add hB hF) le_rfl)
    simp only [Pi.add_apply, Pi.smul_apply, chain_vecNorm_smul, normalizedL2On_const_mul,
      abs_of_nonneg (abs_nonneg r)] at h
    unfold L2
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_add (add_nonneg (normalizedL2On_nonneg ..) (normalizedL2On_nonneg ..))
        (mul_nonneg (abs_nonneg r) (normalizedL2On_nonneg ..)),
      ENNReal.ofReal_add (normalizedL2On_nonneg ..) (normalizedL2On_nonneg ..),
      ENNReal.ofReal_mul (abs_nonneg r)]
  unfold blkDefectR
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hE₁ (foEnergy_nonneg ..))
        (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)))
      (mul_nonneg hInv (normalizedL2On_nonneg ..)),
    ENNReal.ofReal_add (mul_nonneg hE₁ (foEnergy_nonneg ..))
      (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)),
    ENNReal.ofReal_mul hE₁, ENNReal.ofReal_mul (mul_nonneg hE₂ (by positivity)),
    ENNReal.ofReal_mul hE₂, ENNReal.ofReal_add zero_le_one hE₂, ENNReal.ofReal_one,
    ENNReal.ofReal_mul hInv]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hfrac)) (mul_le_mul' le_rfl hL2)

end AnomalousScaling.TwoLevel
