module

public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
import QuenchedIntermittency.Separation.Growth.Errors.ShiftSize
import QuenchedIntermittency.Separation.Growth.Errors.TailDerivatives
import AnomalousScaling.Prelim.CountGeo.ShellFields
public import AnomalousScaling.Weighted.Base.ShellGauge
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Weighted

/-! # Derivative and mean budgets of the shifted shells in Step 1 -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- At scale r, the derivative budget of shifts with k ≥ k₀ has an
additional decay factor 3^(-(k₀-r)/2) when k₀ ≥ r. A restored shell mean
with k ≤ r has a uniform budget. -/
theorem qigrowA_tail_budget (d : ℕ) {cstar C_f : ℝ} (hcstar : 0 < cstar) (hCf : 0 < C_f) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (K : ℝ), 0 ≤ K →
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (I : Finset ℤ) (r : ℤ),
      (∀ k₀ : ℤ, ∀ A : ℕ, r - k₀ ≤ A → (∀ k ∈ I, k₀ ≤ k) →
        skewSize (sigmaBar M r) r (cube 0 r) (qigrowA_shiftSum γ f K I) ≤
          ENNReal.ofReal (C * (K * Real.sqrt γ) *
            (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2))) ∧
      (∀ k ∈ I, k ≤ r → (sigmaBar M r)⁻¹ *
        matrixOperatorNorm (volumeAverageMat (cube 0 r) (qicm_shellShift γ f K I k)) ≤ C * (K * Real.sqrt γ)) := by
  obtain ⟨γ₁, hγ₁, hSize⟩ := qigrowA_shift_size d hcstar
  obtain ⟨P, γ₂, hP, hγ₂, hDer⟩ := qigrowA_tail_derivatives d hcstar hCf
  let L := 2 * (Real.sqrt cstar)⁻¹ * C_f
  have hL : 0 < L := by dsimp only [L]; positivity
  let C := 2 * P + L
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ K hK f hf I r
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  let F := qicm_shellShift γ f K I
  let X := K * Real.sqrt γ
  have hX : 0 ≤ X := mul_nonneg hK (Real.sqrt_nonneg _)
  have hsize k hk y := hSize γ M hM (hγ.trans (min_le_left γ₁ γ₂)) C_f K hK f hf I k r hk y
  constructor
  · intro k₀ A hA hI
    let W := cube (0 : Vec d) r
    let a := (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2)
    let bound := P * X * a
    have hbound : 0 ≤ bound := by dsimp only [bound, a]; positivity
    let τ (p : ℤ) := (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (p * r)
    have hg (p : ℤ) (v : Vec d → ℝ) (hv : ∀ y, τ p * v y ≤ bound) :
        ENNReal.ofReal (τ p) * essSup (fun y ↦ ENNReal.ofReal (v y)) (volume.restrict W) ≤
          ENNReal.ofReal bound := by
      have ht : 0 < τ p := by dsimp only [τ]; positivity
      have hh := essSup_le_of_ae_le (μ := volume.restrict W) (ENNReal.ofReal (bound / τ p)) (Filter.Eventually.of_forall fun y ↦
        ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).2 (by simpa only [mul_comm] using hv y)))
      exact (mul_le_mul_right hh _).trans_eq (by
        rw [← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne'])
    simp only [skewSize, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le),
      ← show τ 1 = (sigmaBar M r)⁻¹ * (3 : ℝ) ^ r by simp only [τ, one_mul],
      ← show τ 2 = (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (2 * r) from rfl]
    have h := hDer γ M hM (hγ.trans (min_le_right ..)) K hK f hf I r k₀ A hA hI
    refine (add_le_add (hg 1 _ (fun y ↦ by simpa only [τ, one_mul] using (h y).1))
      (hg 2 _ (fun y ↦ (h y).2))).trans ?_
    rw [← ENNReal.ofReal_add hbound hbound]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2 * P) * X * a := by dsimp only [bound]; ring
      _ ≤ C * X * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) hX)
          (Real.rpow_nonneg three_pos.le _)
      _ = _ := by dsimp only [X, a]; ring
  · intro k hk hkr
    have hh (y : Vec d) : matrixOperatorNorm (F k y) ≤ sigmaBar M r * (L * X) := by
      have h := (hsize k hk y).1
      simp only [zero_mul, add_zero] at h
      have hpow : (3 : ℝ) ^ (γ * ((k : ℝ) - r)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonneg_of_nonpos hγ0.le (sub_nonpos.mpr (Int.cast_le.mpr hkr)))
      apply (inv_mul_le_iff₀ hσ).mp
      exact h.trans (mul_le_of_le_one_right (mul_nonneg hL.le hX) hpow)
    have hm := matrixOperatorNorm_average_sub_le (integrableOn_shell (F k) 0 r) 0
      (M := sigmaBar M r * (L * X)) (fun y _ ↦ by rw [sub_zero]; exact hh y)
    rw [sub_zero] at hm
    have hLC : L ≤ C := le_add_of_nonneg_left (by positivity)
    apply (inv_mul_le_iff₀ hσ).mpr
    exact hm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLC hX) hσ.le)

end QuenchedIntermittency.Separation
