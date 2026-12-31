module

public import LagrangianIntermittency.Peclet.Faces.Def
public import LagrangianIntermittency.Peclet.Faces.Cell
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin
import LagrangianIntermittency.Floor.Range.Cell
import LagrangianIntermittency.Peclet.Lower.Dual

/-! # The lower bound for `E`: Jensen, the sphere moment and `𝒮_p` (`sections/05-peclet.tex:104-117`)

For `ξ ∼ σ`, `∫ |(𝔹_Q ξ)ᵢ|^p dσ(ξ) = κ_{d,p} |𝔹_Qᵗ eᵢ|^p`, so Jensen on the face (`lifaces_cell_lower`)
gives `E ≥ κ_{d,p} 𝒮_p(m;n)` with `e' = eᵢ`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem lifaces_continuous_pow (B : Mat d) (i : Fin d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun ξ : USphere d ↦ |matVecMul B (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) i| ^ p :=
  ((continuous_apply i).comp (Peclet.lipec_continuous_mulVec B)).abs.rpow_const fun _ ↦ Or.inr hp

/-- The `σ`-average of the `i`-th component moments over a family of cell matrices. -/
theorem lifaces_cellAvg_integral (hd : 0 < d) {p κ : ℝ} (hp : 0 ≤ p)
    (hmom : ∀ w : Vec d, ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p
      ∂sphereProb d = κ * vecNorm w ^ p) {s : Set (Fin d → ℤ)} (hs : s.Finite) (B : s → Mat d)
    (i : Fin d) :
    ∫ ξ : USphere d, cellAvg s (fun y ↦
      |matVecMul (B y) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) i| ^ p) ∂sphereProb d =
      κ * cellAvg s (fun y ↦ vecNorm (matVecMul (matTranspose (B y)) (Pi.single i 1)) ^ p) := by
  have := isProbabilityMeasure_sphereProb hd
  rw [dpair_integral_cellAvg hs (fun y (ξ : USphere d) ↦
      |matVecMul (B y) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) i| ^ p) fun y ↦
    (lifaces_continuous_pow (B y) i hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ← dpair_cellAvg_const_mul hs]
  congr 1
  funext y
  rw [← hmom]
  have e : ∀ x : Vec d,
      vecDot (matVecMul (matTranspose (B y)) (Pi.single i 1)) x = matVecMul (B y) x i := fun x ↦ by
    rw [vecDot_comm, vecDot_matVecMul_transpose, vecDot_single_right]
  simp_rw [e]

/-- **`E ≥ κ_{d,p} 𝒮_p(m;n)`** (`sections/05-peclet.tex:111-113`), `e' = eᵢ`. -/
theorem lifaces_ge_structureFn (M : ABKModel d) {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ)
    (hmom : ∀ w : Vec d, ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p
      ∂sphereProb d = κ * vecNorm w ^ p) (i : Fin d) {n m : ℤ} (hl : n + 2 ≤ m) :
    ENNReal.ofReal κ * structureFn M (Pi.single i 1) p m n hl ≤ lifacesE M n m p i := by
  have hN := neZero_of_model M
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_sphereProb hd
  have hfin := finite_cellIndex (d := d) (n := n) (k := m - 2)
  unfold structureFn lifacesE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  simp_rw [lirange_cellMatrix_eq_cubeMatrix M hl]
  have hint : Integrable (fun ξ : USphere d ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      |matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)
        (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) i| ^ p) (sphereProb d) :=
    dpair_integrable_cellAvg hfin _ fun _ ↦ (lifaces_continuous_pow _ i (by linarith)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ ξ : USphere d, 0 ≤ cellAvg (cellIndex d n (m - 2)) fun y ↦
      |matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)
        (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) i| ^ p := fun ξ ↦
    dpair_cellAvg_nonneg hfin fun y ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnn : 0 ≤ cellAvg (cellIndex d n (m - 2)) fun y ↦ vecNorm (matVecMul (matTranspose
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)) (Pi.single i 1)) ^ p :=
    dpair_cellAvg_nonneg hfin fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_mul hκ.le, ← lifaces_cellAvg_integral hd (by linarith) hmom hfin
    (fun y : cellIndex d n (m - 2) ↦ cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω) i,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall h0)]
  refine lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (dpair_cellAvg_mono hfin fun y ↦ ?_)
  exact lifaces_cell_lower M hl y.2 ω _ i hp

end LagrangianIntermittency
