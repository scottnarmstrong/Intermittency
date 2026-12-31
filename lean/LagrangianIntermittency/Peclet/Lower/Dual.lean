module

public import IntermittentField.Exponents.Dimension.Sphere
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Peclet.Lower.Moment

import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Frozen.structureFn_eq_structureFunction
import LagrangianIntermittency.Floor.Range.Cell

/-! # `𝒮_p ≤ κ⁻¹ G_p` (`sections/05:69-70`)

If `∫ |w·ξ|^p dσ(ξ) = κ |w|^p` for all `w`, then for every unit `e'` and every matrix `B`,
`κ |Bᵗe'|^p ≤ ∫ |Bξ|^p dσ(ξ)` (as `|(Bᵗe')·ξ| = |e'·Bξ| ≤ |Bξ|`). Averaging over the cells and over `ω`
gives `𝒮_p(m;n) ≤ κ⁻¹ G_p(m)`; no Fubini is needed, the inequality being pointwise in `ω`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- `ξ ↦ Bξ` is continuous on the sphere. -/
theorem lipec_continuous_mulVec (B : Mat d) :
    Continuous fun ξ : USphere d ↦ matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) :=
  continuous_pi fun _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))

private theorem lipec_continuous_vecNorm_pow (B : Mat d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun ξ : USphere d ↦
      Book.Ch02.vecNorm (matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p :=
  (continuous_norm.comp ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous.comp
    (lipec_continuous_mulVec B))).rpow_const fun _ ↦ Or.inr hp

/-- `κ |Bᵗe'|^p ≤ ∫ |Bξ|^p dσ(ξ)` for a unit vector `e'`, given the moment `∫ |w·ξ|^p dσ = κ|w|^p`. -/
theorem lipec_dual_le (hd : 0 < d) {p κ : ℝ} (hp : 0 ≤ p)
    (hmom : ∀ w : Vec d, ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p
      ∂sphereProb d = κ * Book.Ch02.vecNorm w ^ p) (B : Mat d) {e' : Vec d}
    (he' : Book.Ch02.vecNorm e' = 1) :
    κ * Book.Ch02.vecNorm (matVecMul (matTranspose B) e') ^ p ≤
      ∫ ξ : USphere d, Book.Ch02.vecNorm (matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p
        ∂sphereProb d := by
  have := isProbabilityMeasure_sphereProb hd
  rw [← hmom]
  refine integral_mono ?_ ?_ fun ξ ↦ ?_
  · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_abs.comp ?_).rpow_const fun _ ↦ Or.inr hp
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  · exact (lipec_continuous_vecNorm_pow B hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp only
    rw [vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
    simpa [he'] using Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm e'
      (matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))))

/-- Cell averages: `κ ⨍_Q |Bᵗ_Q e'|^p ≤ ∫ ⨍_Q |B_Q ξ|^p dσ(ξ)`. -/
theorem lipec_cellAvg_dual_le (hd : 0 < d) {p κ : ℝ} (hp : 0 ≤ p) (hκ : 0 < κ)
    (hmom : ∀ w : Vec d, ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p
      ∂sphereProb d = κ * Book.Ch02.vecNorm w ^ p) {s : Set (Fin d → ℤ)} (hs : s.Finite)
    (B : s → Mat d) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    cellAvg s (fun y ↦ Book.Ch02.vecNorm (matVecMul (matTranspose (B y)) e') ^ p) ≤
      κ⁻¹ * ∫ ξ : USphere d, cellAvg s (fun y ↦
        Book.Ch02.vecNorm (matVecMul (B y) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p)
        ∂sphereProb d := by
  have := isProbabilityMeasure_sphereProb hd
  rw [dpair_integral_cellAvg hs (fun y (ξ : USphere d) ↦ Book.Ch02.vecNorm
      (matVecMul (B y) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p) fun y ↦
    (lipec_continuous_vecNorm_pow (B y) hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ← dpair_cellAvg_const_mul hs]
  exact dpair_cellAvg_mono hs fun y ↦ (le_inv_mul_iff₀ hκ).2 (lipec_dual_le hd hp hmom (B y) he')

/-- **`𝒮_p ≤ κ⁻¹ G_p`** (`sections/05:69-70`), for unit `e'`, `n + 2 ≤ m`, `p ≥ 1`, given the moment
`∫ |w·ξ|^p dσ = κ|w|^p`. -/
theorem lipec_structureFn_le (M : ABKModel d) {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ)
    (hmom : ∀ w : Vec d, ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p
      ∂sphereProb d = κ * Book.Ch02.vecNorm w ^ p) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    {n m : ℤ} (hl : n + 2 ≤ m) :
    structureFn M e' p m n hl ≤ ENNReal.ofReal κ⁻¹ * pointwiseGradMoment M p m := by
  have hN := neZero_of_model M
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_sphereProb hd
  have hfin := (finite_cellIndex_of_le (d := d) (by omega : n ≤ m - 2))
  refine le_trans ?_ (mul_le_mul_right (lipec_cells_le_pointwiseGradMoment M hp hl) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold structureFn
  refine lintegral_mono fun ω ↦ ?_
  simp_rw [lirange_cellMatrix_eq_cubeMatrix M hl]
  have h1 := lipec_cellAvg_dual_le hd (by linarith) hκ hmom hfin
    (fun y : cellIndex d n (m - 2) ↦ cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω) he'
  have hint : Integrable (fun ξ : USphere d ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)
        (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p) (sphereProb d) :=
    dpair_integrable_cellAvg hfin _ fun _ ↦ (lipec_continuous_vecNorm_pow _ (by linarith)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ξ ↦ dpair_cellAvg_nonneg hfin fun y ↦
      Real.rpow_nonneg (norm_nonneg _) _)]

end LagrangianIntermittency.Peclet
