module

public import QuenchedIntermittency.Separation.Growth.Errors.ShiftSize
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.ShellBounds
public import AnomalousScaling.Weighted.Base.ShellGauge

/-! # Pointwise derivative budgets for tails of the active shifts -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open AnomalousScaling AnomalousScaling.Root

namespace QuenchedIntermittency.Separation

/-- At scale `r`, both normalized derivative norms of a tail of active shifts
decay as `3^(-(k₀-r)/2)` when the first shell lies above the observation scale. -/
theorem qigrowA_tail_derivatives (d : ℕ) {cstar C_f : ℝ} (hcstar : 0 < cstar) (hCf : 0 < C_f) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (K : ℝ), 0 ≤ K →
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (I : Finset ℤ) (r k₀ : ℤ) (A : ℕ), r - k₀ ≤ A → (∀ k ∈ I, k₀ ≤ k) →
      let F := qigrowA_shiftSum γ f K I
      let B := C * (K * Real.sqrt γ) * (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2)
      ∀ y, (sigmaBar M r)⁻¹ * (3 : ℝ) ^ r * matrixDerivativeNorm (fderiv ℝ F y) ≤ B ∧
        (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (2 * r) *
          matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ F) y) ≤ B := by
  obtain ⟨γ₁, hγ₁, hSize⟩ := qigrowA_shift_size d hcstar
  let L := 2 * (Real.sqrt cstar)⁻¹ * C_f
  let ρ := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hL : 0 < L := by dsimp only [L]; positivity
  have hρ : 0 < ρ := Real.rpow_pos_of_pos three_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨L * (1 - ρ)⁻¹, min γ₁ (1 / 2), mul_pos hL (inv_pos.mpr (sub_pos.mpr hρ1)),
    lt_min hγ₁ (by norm_num), ?_⟩
  intro γ M hM hγ K hK f hf I r k₀ A hA hI F B y
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ2 := hγ.trans (min_le_right γ₁ (1 / 2))
  let X := K * Real.sqrt γ
  have hX : 0 ≤ X := mul_nonneg hK (Real.sqrt_nonneg _)
  have hsize k hk y := hSize γ M hM (hγ.trans (min_le_left γ₁ (1 / 2))) C_f K hK f hf I k r hk y
  let W := cube (0 : Vec d) r
  have hW := cube_isDomain (0 : Vec d) r
  let a := (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2)
  let w (k : ℤ) := a * ρ ^ (k - k₀).toNat
  have ha : 0 ≤ a := Real.rpow_nonneg three_pos.le _
  have hsum : ∑ k ∈ I, w k ≤ a * (1 - ρ)⁻¹ :=
    sum_le_of_geometric hI ha hρ.le hρ1 (fun _ _ ↦ le_rfl)
  have hpow (k : ℤ) (hk : k ∈ I) (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) :
      (3 : ℝ) ^ (γ * ((k : ℝ) - r) + p * ((r : ℝ) - k)) ≤ w k := by
    have hk₀ : (k₀ : ℝ) ≤ k := Int.cast_le.mpr (hI k hk)
    have hA' : (r : ℝ) - k₀ ≤ A := by exact_mod_cast hA
    have hnat : ((k - k₀).toNat : ℝ) = (k : ℝ) - k₀ := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hI k hk))
    dsimp only [w, a, ρ]
    rw [← Real.rpow_mul_natCast three_pos.le, hnat, ← Real.rpow_add three_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hdecay := mul_nonneg (show 0 ≤ p - γ - 1 / 2 by linarith only [hp, hγ2])
      (sub_nonneg.mpr hk₀)
    rcases le_total (k₀ : ℝ) r with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith only [hdecay, mul_nonneg (sub_nonneg.mpr h) hγ0.le,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp'), hA']
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith only [hdecay, mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ p - γ - 1 / 2 by linarith only [hp, hγ2]), Nat.cast_nonneg (α := ℝ) A]
  have hconv : Convex ℝ W := (compare_cube_domain 0 r).1.2.2
  have hder := (LocalStability.locEst_isSkewW2Infty_sum (qicm_shellShift γ f K I) I
    hconv hW.2.1).2
  have hσ := (Annealed.sigmaBar M r).2
  let τ (p : ℤ) := (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (p * r)
  let bound := L * X * (∑ k ∈ I, w k)
  have hpoint₁ (y : Vec d) : τ 1 *
      Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ (qigrowA_shiftSum γ f K I) y) ≤ bound := by
    refine (mul_le_mul_of_nonneg_left (hder y).1 (show 0 ≤ τ 1 by dsimp only [τ]; positivity)).trans ?_
    dsimp only [bound]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ ((show τ 1 * _ ≤ _ by
      simpa only [τ, one_mul] using (hsize k hk y).2.1)).trans
      (mul_le_mul_of_nonneg_left (hpow k hk 1 le_rfl (by norm_num)) (mul_nonneg hL.le hX))
  have hpoint₂ (y : Vec d) : τ 2 * Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (qigrowA_shiftSum γ f K I)) y) ≤ bound := by
    refine (mul_le_mul_of_nonneg_left (hder y).2 (show 0 ≤ τ 2 by dsimp only [τ]; positivity)).trans ?_
    dsimp only [bound]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ ((show τ 2 * _ ≤ _ by
      exact (hsize k hk y).2.2)).trans
      (mul_le_mul_of_nonneg_left (hpow k hk 2 (by norm_num) le_rfl) (mul_nonneg hL.le hX))
  have hb : bound ≤ B := calc
    _ ≤ L * X * (a * (1 - ρ)⁻¹) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hL.le hX)
    _ = _ := by dsimp only [B, a, X]; ring
  exact ⟨by simpa only [τ, one_mul] using (hpoint₁ y).trans hb, (hpoint₂ y).trans hb⟩

end QuenchedIntermittency.Separation
