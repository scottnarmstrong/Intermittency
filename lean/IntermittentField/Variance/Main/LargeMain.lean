module

public import IntermittentField.Variance.Main.Large
public import IntermittentField.Variance.Main.Moment
public import IntermittentField.Variance.Main.Approx
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Variance.Fresh.Variance
import IntermittentField.Variance.Main.Basic
import IntermittentField.Block.Factors.Scales
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The variance bound for `g ≥ j₁h` (`06-genealogy.tex:171`–`190`, Step 1 and Step 2)

`Var Z ≤ 4 Var Ξ + 4 E(Z₁ - Ξ)² + 2 E(Z - Z₁)²`: the third term is `crvar2_approx`, the second is the
conditional variance `crvar2_cond_large`, the first is the Efron–Stein bound for the fresh shells.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem crvar2_large (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n m : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    n + 2 + j₁ * blockLength κ γ ≤ m → height M.nu γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) → ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ),
    (∀ A, |ψ A| ≤ Sψ) → (∀ A B, |ψ A - ψ B| ≤ Lψ * matrixOperatorNorm (A - B)) →
      haveI := neZero_of_model M
      variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  have hdNZ : NeZero d := ⟨by omega⟩
  obtain ⟨Hb, hHb, J₁, Hbk⟩ := crvar2_approx d hd cstar hcstar κ hκ T
  obtain ⟨Hm, hHm, Cm, γm, hγm, Hmom⟩ := crvar2_child_moment d hd cstar hcstar κ hκ T
  obtain ⟨Cv, γv, hCv, hγv, Hv⟩ :=
    Variance.exists_variance_freshMatrix_cellAvg_le d (cstar := cstar) (B := 1) hcstar.1
  obtain ⟨γt, hγt, -, Ht⟩ := bkfac_threshold hκ.1 (c := 1) one_pos
  refine ⟨max Hb Hm, le_max_of_le_left hHb, J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Ca, γa, hγa, Hap⟩ := Hbk J j₀ j₁ hJ₁ hJ hj₀ hj₁
  let Dn : ℕ := ⌈1 + Real.sqrt d⌉₊
  let P₀ : ℝ := (2 * (Dn : ℝ) + 1) ^ d * 9 ^ d
  refine ⟨4 * Cv * (max Cm 0) ^ 2 + 4 * P₀ + 2 * max Ca 0,
    min (min (min γa γm) (min γv γt)) 1, lt_min (lt_min (lt_min hγa hγm) (lt_min hγv hγt)) one_pos,
    fun R hR γ hγ hγle hh M hM hRot n m hϱ hm hT w hw ψ Sψ Lψ hS hL ↦ ?_⟩
  have := neZero_of_model M
  have hγ1 : γ ≤ 1 := hγle.trans (min_le_right _ _)
  have hγa' : γ ≤ γa := hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγm' : γ ≤ γm := hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγv' : γ ≤ γv := hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγt' : γ ≤ γt := hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hhpos, hγh⟩ := Ht γ hγ hγt'
  have hhb : Hb * (1 + R) ≤ blockLength κ γ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hh
  have hhm : Hm * (1 + R) ≤ blockLength κ γ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hh
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = blockLength κ γ :=
    ⟨(blockLength κ γ).toNat, Int.toNat_of_nonneg hhpos.le⟩
  have hgR : (g : ℝ) = blockLength κ γ := by exact_mod_cast hg
  have hjh : blockLength κ γ ≤ j₁ * blockLength κ γ := by
    have : (1 : ℤ) ≤ j₁ := by subst hj₁; push_cast; omega
    nlinarith
  have hm' : n + 2 + blockLength κ γ ≤ m := by linarith only [hm, hjh]
  set k : ℤ := m - (g : ℤ) - 2 with hk
  have hnk : n ≤ k := by omega
  have hkm : k + 2 ≤ m := by omega
  have hgk : (g : ℤ) = m - (k + 2) := by omega
  set L : ℝ := |Lψ| with hLdef
  have hL0 : 0 ≤ L := abs_nonneg _
  have hLb : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B) := fun A B ↦
    (hL A B).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (matrixOperatorNorm_nonneg _))
  have hψm : Measurable ψ := crvar2_measurable_of_lipschitz hLb
  have hS0 : 0 ≤ Sψ := (abs_nonneg _).trans (hS 0)
  have hD (I : cellIndex d k (m - 2)) : MeasurableSet (cube (latticePt k (I : Fin d → ℤ)) k) ∧
      cube (latticePt k (I : Fin d → ℤ)) k ⊆ cube 0 m ∧
      0 < volume (cube (latticePt k (I : Fin d → ℤ)) k) :=
    ⟨measurableSet_cube _ _, Variance.freshCell_subset I, volume_cube_pos _ _⟩
  have hTk : height M.nu γ cstar (k + 2) n ≤ T :=
    (gndesc_height_mono hγ hcstar.1 (by omega) hkm).trans hT
  have hfinK := finite_cellIndex d k (m - 2)
  have hfinN := finite_cellIndex d n (m - 2)
  have hTm := crvar2_measurable_fresh M hnk hkm hgk hD
  -- Step 2: the Efron–Stein bound for `Ξ`
  have hmomI (I : Fin d → ℤ) := Hmom R hR γ hγ hγm' hhm M hM hRot n k hnk hϱ hTk I
  have hv := Hv γ hγ hγv' M hM m g (by rw [hgR]; exact hγh)
    (fun I a ↦ crvar2Theta M n k w ψ (I : Fin d → ℤ) a) Sψ (L * max Cm 0)
    (fun I ↦ crvar2Theta_measurable M hnk w hψm I)
    (fun I a ↦ crvar2Theta_abs_le M hw hS I a)
    (fun I a a' ↦ crvar2Theta_lipschitz M hnk hw hψm hS hL0 hLb I (hmomI I).1
      ((hmomI I).2.trans (le_max_left _ _)) a a')
  -- Step 1: the conditional variance
  have hD1 : 1 + Real.sqrt d ≤ Dn := Nat.le_ceil _
  have hcond := crvar2_cond_large M hM hnk hkm hgk hw hψm hS hD hD1
  have hp : (2 * (Dn : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d ≤ P₀ * γ := by
    have h3 : ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d ≤ 9 ^ d * γ := by
      rw [show k + 2 - (m - 2) = 2 + (-blockLength κ γ) by omega, zpow_add₀ (by norm_num), mul_pow]
      exact mul_le_mul (by norm_num) (crvar2_pow_blockLength_le hκ.1 hd hγ hγ1) (by positivity)
        (by positivity)
    calc _ ≤ (2 * (Dn : ℝ) + 1) ^ d * (9 ^ d * γ) := by gcongr
      _ = P₀ * γ := by simp only [P₀]; ring
  have he2 := hcond.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg Sψ))
  -- Step 1: the approximation `E (Z - Z₁)² ≤ L² C γ`
  have hap := Hap R hR γ hγ hγa' hhb M hM hRot n m hϱ hm hT
  rw [show m - blockLength κ γ = k + 2 by omega] at hap
  obtain ⟨hZL2, hZ₁L2, he1⟩ := crvar2_err_large M hnk hkm hgk hw hψm hS hLb
    (mul_nonneg (le_max_right Ca 0) hγ.le) hD
    (hap.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le)))
  have V1 := Variance.variance_le_two_variance_add_two_error hZL2 hZ₁L2
  have V2 := Variance.variance_le_two_variance_add_two_error hZ₁L2 hv.1
  have hLL : L ^ 2 = Lψ ^ 2 := sq_abs _
  have hv2 : variance _ M.P.toMeasure ≤ Cv * (max Cm 0) ^ 2 * Lψ ^ 2 * γ :=
    hv.2.trans_eq (by rw [mul_pow, hLL]; ring)
  rw [hLL] at he1
  have hA : 0 ≤ Cv * (max Cm 0) ^ 2 := by positivity
  have hP : 0 ≤ P₀ := by positivity
  have hQ : 0 ≤ max Ca 0 := le_max_right _ _
  have t1 := mul_nonneg hA (mul_nonneg (sq_nonneg Sψ) hγ.le)
  have t2 := mul_nonneg hP (mul_nonneg (sq_nonneg Lψ) hγ.le)
  have t3 := mul_nonneg hQ (mul_nonneg (sq_nonneg Sψ) hγ.le)
  nlinarith [he2, he1, hv2, V1, V2, t1, t2, t3]

end IntermittentField
