module

public import AnomalousScaling.Prelim.Defs.Weighted
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Real bounds from the skew size

The two derivative sizes in AZ's gauge on a bounded open set are finite.
-/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_essSup_ofReal_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : ∃ C : ℝ, ∀ᵐ x ∂μ, f x ≤ C) :
    essSup (fun x ↦ ENNReal.ofReal (f x)) μ ≠ ∞ := by
  obtain ⟨C, hC⟩ := h
  exact ((essSup_le_of_ae_le (ENNReal.ofReal C)
    (hC.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)).trans_lt ENNReal.ofReal_lt_top).ne

/-- The nonnegative essential derivative bounds and their weighted budget. -/
theorem perturb_skewSize_bounds {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K) {σ : ℝ} (hσ : 0 < σ) (l : ℤ) :
    skewSize σ l U K ≠ ∞ ∧
    ∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧
      (∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D) ∧
      (∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T) ∧
      (3 : ℝ) ^ l * D + ((3 : ℝ) ^ l) ^ 2 * T = σ * (skewSize σ l U K).toReal := by
  obtain ⟨N, hN⟩ := hK.2.2
  let D := essSup (fun y ↦ ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K y))) (volume.restrict U)
  let T := essSup (fun y ↦ ENNReal.ofReal (matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y)))
    (volume.restrict U)
  have hD : D ≠ ∞ := by
    refine perturb_essSup_ofReal_ne_top ?_
    rcases U.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [h]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z).1 hb
    refine ⟨(d : ℝ) ^ 2 * ((N : ℝ) * R + ‖fderiv ℝ K z‖), ?_⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    refine (matrixDerivativeNorm_le_sq_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hdist := (hN.dist_le_mul y hy z hz).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 (hR hy)) N.coe_nonneg)
    rw [dist_eq_norm] at hdist
    calc
      ‖fderiv ℝ K y‖ = ‖(fderiv ℝ K y - fderiv ℝ K z) + fderiv ℝ K z‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add_left hdist _)
  have hT : T ≠ ∞ := by
    refine perturb_essSup_ofReal_ne_top ⟨(d : ℝ) ^ 2 * N, ?_⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    let L := fderiv ℝ (fderiv ℝ K) z
    have hL : ‖L‖ ≤ N := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hz) hN
    refine csSup_le (matrixSecondDerivativeNorm_range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    change matrixDerivativeNorm (L v.1) ≤ _
    refine (matrixDerivativeNorm_le_sq_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (L.le_opNorm _).trans ((mul_le_mul hL ((norm_vec_le_vecNorm _).trans v.2)
      (norm_nonneg _) N.coe_nonneg).trans_eq (mul_one _))
  have hg : skewSize σ l U K = ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ l) * D + ENNReal.ofReal ((3 : ℝ) ^ (2 * l)) * T) := rfl
  have hfin₁ : ENNReal.ofReal ((3 : ℝ) ^ l) * D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hfin₂ : ENNReal.ofReal ((3 : ℝ) ^ (2 * l)) * T ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  have hx : (3 : ℝ) ^ (2 * l) = ((3 : ℝ) ^ l) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_ofNat]
  refine ⟨by rw [hg]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hfin₁, hfin₂⟩),
    D.toReal, T.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · exact (ENNReal.ae_le_essSup _).mono fun _ hz ↦ ENNReal.toReal_le_of_le_ofReal
      ENNReal.toReal_nonneg (by simpa only [ENNReal.ofReal_toReal hD] using hz)
      |> fun hh ↦ (ENNReal.toReal_ofReal (matrixDerivativeNorm_nonneg _)).ge.trans hh
  · exact (ENNReal.ae_le_essSup _).mono fun _ hz ↦ ENNReal.toReal_le_of_le_ofReal
      ENNReal.toReal_nonneg (by simpa only [ENNReal.ofReal_toReal hT] using hz)
      |> fun hh ↦ (ENNReal.toReal_ofReal (matrixSecondDerivativeNorm_nonneg _)).ge.trans hh
  · rw [hg, ENNReal.toReal_mul, ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hσ.le),
      ENNReal.toReal_ofReal (zpow_nonneg three_pos.le _), ENNReal.toReal_ofReal (zpow_nonneg three_pos.le _),
      hx, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]

end AnomalousScaling
