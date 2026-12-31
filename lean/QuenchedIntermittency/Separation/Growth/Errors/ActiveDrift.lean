module

public import QuenchedIntermittency.Separation.Growth.Errors.TailDerivatives
public import AnomalousScaling.TwoLevel.Defs.Skew
import AnomalousScaling.LocalStability.Far.Drift
import AnomalousScaling.LocalStability.Pairings.Regularity
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # Size and variation of the shifted-shell drift in Step 2 -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open AnomalousScaling AnomalousScaling.LocalStability AnomalousScaling.Root AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

/-- A tail of the active shifts has a continuous drift. Its normalized size
and Lipschitz bound have the same decay as its derivative budgets. Applying
this to the shells strictly above the active shell gives the outer drift bound. -/
theorem qigrowA_active_drift (d : ℕ) {cstar C_f : ℝ} (hcstar : 0 < cstar) (hCf : 0 < C_f) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ K ≥ 0,
      ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C_f) →
      ∀ (I : Finset ℤ) (r k₀ : ℤ) (A : ℕ), r - k₀ ≤ A → (∀ k ∈ I, k₀ ≤ k) →
      let b := skewFieldDiv (qigrowA_shiftSum γ f K I)
      let W := cube (0 : Vec d) r
      let B := C * (K * Real.sqrt γ) * (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2) *
        sigmaBar M r
      Continuous b ∧ (∀ y ∈ W, vecNorm (b y) ≤ B * (3 : ℝ) ^ (-r)) ∧
        ∀ y ∈ W, ∀ z ∈ W, vecNorm (b y - b z) ≤ B * (3 : ℝ) ^ (-(2 * r)) * vecNorm (y - z) := by
  obtain ⟨L, γ₀, hL, hγ₀, hDer⟩ := qigrowA_tail_derivatives d hcstar hCf
  let D := 1 + Real.sqrt (d : ℝ) * d + (d : ℝ) ^ 3
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D * L, γ₀, mul_pos hD hL, hγ₀, ?_⟩
  intro γ M hM hγ K hK f hf I r k₀ A hA hI b W B
  let F := qigrowA_shiftSum γ f K I
  let P := L * (K * Real.sqrt γ) * (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2) * sigmaBar M r
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB : B = D * P := by dsimp only [B, P]; ring
  have hF : ContDiff ℝ 2 F :=
    ContDiff.sum (s := I) fun k _ ↦ (qicm_shellShift γ f K I k).contDiff_two
  have hentry (i j : Fin d) : ContDiff ℝ 2 (fun x ↦ F x i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp hF
  have hsize (p : ℤ) (v : ℝ) (hv : (sigmaBar M r)⁻¹ * (3 : ℝ) ^ p * v ≤
      L * (K * Real.sqrt γ) * (3 : ℝ) ^ (2 * (A : ℝ) - max ((k₀ : ℝ) - r) 0 / 2)) :
      v ≤ P * (3 : ℝ) ^ (-p) := by
    rw [mul_assoc, inv_mul_le_iff₀ hσ, mul_comm ((3 : ℝ) ^ p), ← le_div_iff₀ (zpow_pos three_pos p),
      div_eq_mul_inv, ← zpow_neg] at hv
    exact hv.trans_eq (by dsimp only [P]; ring)
  have hder y := hDer γ M hM hγ K hK f hf I r k₀ A hA hI y
  refine ⟨continuous_pi fun j ↦ continuous_skewFieldDiv_apply (fun i j ↦ (hentry i j).of_le (by norm_num)) j, ?_, ?_⟩
  · intro y _
    have hb : ‖b y‖ ≤ (d : ℝ) * (P * (3 : ℝ) ^ (-r)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
      unfold b
      rw [skewFieldDiv_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin d, P * (3 : ℝ) ^ (-r) := Finset.sum_le_sum fun i _ ↦ by
          let p := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
          have he := (p.hasFDerivAt.comp y ((hF.differentiable two_ne_zero y).hasFDerivAt)).fderiv
          change ‖fderiv ℝ (p ∘ F) y (basisVec i)‖ ≤ _
          rw [he, Real.norm_eq_abs]
          exact (abs_entry_apply_le_matrixDerivativeNorm _ i i j).trans (hsize r _ (hder y).1)
        _ = _ := by simp
    rw [hB, mul_assoc]
    refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans ?_
    rw [← mul_assoc D]
    calc
      _ ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * (P * (3 : ℝ) ^ (-r))) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ = (Real.sqrt (d : ℝ) * d) * (P * (3 : ℝ) ^ (-r)) := by ring
      _ ≤ D * (P * (3 : ℝ) ^ (-r)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [D]; nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 3])
          (by positivity)
      _ = _ := by ring
  · intro y hy z hz
    have hl := far_drift_lipschitz hF (compare_cube_domain 0 r).1.2.2
      (B := P * (3 : ℝ) ^ (-(2 * r))) (by positivity)
      (fun p _ ↦ hsize (2 * r) _ (hder p).2) hy hz
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _))
    rw [hB, mul_assoc D]
    exact mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Nat.cast_nonneg d)])
      (by positivity)

end QuenchedIntermittency.Separation
