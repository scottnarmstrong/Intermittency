module

public import AnomalousScaling.Prelim.Defs.Weighted
import Homogenization.Geometry.TriadicCubeTranslation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Rescaling skew fields to the unit cube

The regularity class in AZ §5.4 is preserved by the affine change of
coordinates and the subtraction of a constant skew offset.
-/

public section

open Homogenization
open scoped NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The scaled rigid pullback of a skew perturbation belongs to the unit-cube
regularity class. -/
theorem IsSkewW2Infty.unitPull {U : Set (Vec d)} {K : Vec d → Mat d} (hK : IsSkewW2Infty U K)
    (R : Mat d) (x : Vec d) (l : ℤ) (hsub : rotCube R x l ⊆ U)
    {H : Mat d} (hH : matTranspose H = -H) :
    IsSkewW2Infty (openCubeSet (originCube d 0))
      (fun z ↦ rigidPull R x (fun y ↦ K y - H) ((3 : ℝ) ^ l • z)) := by
  let V := openCubeSet (originCube d 0)
  let A : Vec d →L[ℝ] Vec d := (Matrix.toLin' R).toContinuousLinearMap
  let P : Vec d →L[ℝ] Vec d := (3 : ℝ) ^ l • A
  let b := A x
  let φ : Vec d → Vec d := fun z ↦ P z + b
  let B : Mat d →L[ℝ] Mat d :=
    ((mulRightLinearMap (Fin d) ℝ R).comp
      (mulLeftLinearMap (Fin d) ℝ (matTranspose R))).toContinuousLinearMap
  let f : Vec d → Mat d := fun z ↦ B (K (φ z) - H)
  have hφ (z : Vec d) : φ z = matVecMul R ((3 : ℝ) ^ l • z + x) := by
    change (3 : ℝ) ^ l • R.mulVec z + R.mulVec x = R.mulVec _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hmem : Set.MapsTo φ V U := by
    intro z hz
    rw [hφ]
    refine hsub ⟨(3 : ℝ) ^ l • z + x, ⟨(3 : ℝ) ^ l • z, ?_, ?_⟩, rfl⟩
    · rw [openCubeSet_originCube_eq_smul_originCube_zero]
      exact Set.smul_mem_smul_set hz
    · exact add_comm ..
  have hf (z : Vec d) : f z = rigidPull R x (fun y ↦ K y - H) ((3 : ℝ) ^ l • z) := by
    rw [show f z = B (K (φ z) - H) from rfl, hφ]
    rfl
  change IsSkewW2Infty V (fun z ↦ rigidPull R x (fun y ↦ K y - H) ((3 : ℝ) ^ l • z))
  rw [← funext hf]
  obtain ⟨hsk, hdiff, L, hLip⟩ := hK
  have hD (z : Vec d) (hz : z ∈ V) :
      HasFDerivAt f (B.comp ((fderiv ℝ K (φ z)).comp P)) z := by
    have hφd : HasFDerivAt φ P z := P.hasFDerivAt.add_const b
    exact B.hasFDerivAt.comp z
      (((hdiff (φ z) (hmem hz)).hasFDerivAt.comp z hφd).sub_const H)
  refine ⟨?_, fun z hz ↦ (hD z hz).differentiableAt, ?_⟩
  · intro z hz
    have hh : (K (φ z)).transpose = -(K (φ z)) := hsk _ (hmem hz)
    change H.transpose = -H at hH
    change (R.transpose * (K (φ z) - H) * R).transpose =
      -(R.transpose * (K (φ z) - H) * R)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub, hh, hH,
      neg_sub_neg, Matrix.mul_assoc]
    rw [← neg_sub]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  · let T : (Vec d →L[ℝ] Mat d) →L[ℝ] (Vec d →L[ℝ] Mat d) :=
      (ContinuousLinearMap.compL ℝ (Vec d) (Mat d) (Mat d) B).comp
        ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Mat d)).flip P)
    have hφlip : ∃ C, LipschitzWith C φ := ⟨_, P.lipschitzWith.add (LipschitzWith.const _)⟩
    obtain ⟨C, hC⟩ := hφlip
    have hl := T.lipschitzWith.comp_lipschitzOnWith
      (hLip.comp hC.lipschitzOnWith hmem)
    obtain ⟨C', hC'⟩ : ∃ C', LipschitzOnWith C' (T ∘ fderiv ℝ K ∘ φ) V :=
      ⟨_, hl⟩
    refine ⟨C', fun z hz w hw ↦ ?_⟩
    rw [(hD z hz).fderiv, (hD w hw).fderiv]
    exact hC' hz hw

end AnomalousScaling
