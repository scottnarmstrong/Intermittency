module

public import IntermittentField.Propagation.Law.Slot
public import IntermittentField.Frozen.Defs.height
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import AnomalousScaling.Frozen.Defs.matInner
import IntermittentField.Propagation.Step.Rows
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Propagation.Law.Scales
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Block.Remainders.Columns
import AnomalousScaling.Frozen.neZero_of_model
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Moments of the law of the tuples (`04:164`)

For `H_s(n_j) ≤ B` and `p ≥ 2`, `∫ ‖U‖^p d(designLaw) ≤ C`: the norm of a tuple is at most the sum of the
norms of its entries, which are controlled by `gndesc_moment` through the marginal bound `pglaw_lintegral_slot`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

/-- `‖U‖^p ≤ ∑_j ‖U_j‖^p`. -/
theorem pglaw_norm_pow_le (U : Fin r → Mat d) {p : ℝ} (hp : 0 < p) :
    ‖U‖ ^ p ≤ ∑ j, ‖U j‖ ^ p := by
  have hS : 0 ≤ ∑ j, ‖U j‖ ^ p := Finset.sum_nonneg fun j _ ↦ by positivity
  have hc : ‖U‖ ≤ (∑ j, ‖U j‖ ^ p) ^ (1 / p) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hp, ← Real.rpow_mul (by positivity),
      one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    exact Finset.single_le_sum (f := fun j ↦ ‖U j‖ ^ p) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  calc ‖U‖ ^ p ≤ ((∑ j, ‖U j‖ ^ p) ^ (1 / p)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hc hp.le
    _ = _ := by rw [← Real.rpow_mul hS, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- `‖B‖^p ≤ |B|_F^p`. -/
theorem pglaw_norm_rpow_le (B : Mat d) {p : ℝ} (hp : 0 ≤ p) : ‖B‖ ^ p ≤ matInner B B ^ (p / 2) := by
  have h : ‖B‖ ≤ MatrixChaos.frobNorm B :=
    (Matrix.norm_le_iff (MatrixChaos.frobNorm_nonneg B)).2 fun a b ↦ by
      rw [Real.norm_eq_abs]
      exact MatrixChaos.abs_apply_le_frobNorm _ _ _
  rw [pgstep_matInner_self, ← Real.rpow_natCast, ← Real.rpow_mul (MatrixChaos.frobNorm_nonneg B)]
  refine (Real.rpow_le_rpow (norm_nonneg _) h hp).trans_eq ?_
  rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]

/-- The `p`-th moment of the law of the tuples is bounded for `H_s(n_j) ≤ B`. -/
theorem pglaw_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (r : ℕ) (K R B p : ℝ) (hR : 0 ≤ R) (hp : 2 ≤ p) :
    ∃ C Hstar γ₀ : ℝ, 1 ≤ Hstar ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ D : Design d r, D.HasMarginalConstant K → (∀ j, nflat ≤ D.slot j) →
    ∀ s : ℤ, ∀ hs : D.ambient + 2 ≤ s, (∀ j, height M.nu γ cstar s (D.slot j) ≤ B) →
      ∫⁻ U, ENNReal.ofReal (‖U‖ ^ p) ∂designLaw M D s hs ≤ ENNReal.ofReal C := by
  obtain ⟨Hs, hHs, Cm, γm, hγm, Hm⟩ := gndesc_moment d hd cstar hcstar κ hκ B p hp
  obtain ⟨γr, hγr, hrows⟩ := pgstep_rows d hd cstar hcstar κ hκ
  refine ⟨r * (K * ((4 / 3) ^ p * Cm)), Hs, min γm γr, hHs, lt_min hγm hγr,
    fun γ hγ hγle hh M hM hRot nflat hrat D hK hn s hs hB ↦ ?_⟩
  have := neZero_of_model M
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have h43 : (0 : ℝ) ≤ (4 / 3) ^ p := by positivity
  have hj (j : Fin r) : ∫⁻ U, ENNReal.ofReal (‖U j‖ ^ p) ∂designLaw M D s hs ≤
      ENNReal.ofReal (K * ((4 / 3) ^ p * Cm)) := by
    have hnj : D.slot j + 2 ≤ s := by have := D.slot_le j; omega
    have hb : 3 / 4 ≤ meanFactor M s := (hrows γ hγ (hγle.trans (min_le_right _ _)) M hM hRot s
      (D.slot j) 0 hnj (Pi.single ⟨0, by omega⟩ 1) (bkrem_vecNorm_single _)).1
    have hb0 : 0 < meanFactor M s := by linarith
    refine (pglaw_lintegral_slot M D hK s hs j (W := fun B ↦ ‖B‖ ^ p)
      (by fun_prop) fun B ↦ by positivity).trans ?_
    have hrat : molecularRatio M.nu γ cstar (D.slot j + 2) ≤ R :=
      (pglaw_molecular_anti M.nu hγ hcstar.1 (by have := hn j; omega)).trans hrat
    have hpt (ω : ℤ → ShellField d) : cellAvg (cellIndex d (D.slot j) (s - 2)) (fun y ↦
        ‖(meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω‖ ^ p)
        ≤ (4 / 3) ^ p * cellAvg (cellIndex d (D.slot j) (s - 2)) fun y ↦
          matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω)
            (cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω) ^ (p / 2) := by
      rw [← gndesc_cellAvg_const_mul (finite_cellIndex d _ _)]
      refine gndesc_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ ?_
      rw [norm_smul, Real.mul_rpow (by positivity) (norm_nonneg _), norm_inv,
        Real.norm_of_nonneg hb0.le]
      refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) (pglaw_norm_rpow_le _
        (by linarith)) (by positivity) h43
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hb
      norm_num at this
      exact this
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul h43]
    gcongr
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((4 / 3) ^ p) * ENNReal.ofReal (cellAvg (cellIndex d (D.slot j) (s - 2))
          fun y ↦ matInner (cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω)
            (cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω) ^ (p / 2))
          ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul h43]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        gcongr
        exact Hm R hR γ hγ (hγle.trans (min_le_left _ _)) hh M hM hRot (D.slot j) s (by omega) hrat (hB j)
  calc ∫⁻ U, ENNReal.ofReal (‖U‖ ^ p) ∂designLaw M D s hs
      ≤ ∫⁻ U, ∑ j, ENNReal.ofReal (‖U j‖ ^ p) ∂designLaw M D s hs := by
        refine lintegral_mono fun U ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
        exact ENNReal.ofReal_le_ofReal (pglaw_norm_pow_le U (by linarith))
    _ = ∑ j, ∫⁻ U, ENNReal.ofReal (‖U j‖ ^ p) ∂designLaw M D s hs :=
        lintegral_finsetSum _ fun j _ ↦ ENNReal.measurable_ofReal.comp
          ((by fun_prop : Measurable fun B : Mat d ↦ ‖B‖ ^ p).comp (measurable_pi_apply j))
    _ ≤ ∑ j : Fin r, ENNReal.ofReal (K * ((4 / 3) ^ p * Cm)) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end IntermittentField
