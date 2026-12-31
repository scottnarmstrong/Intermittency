module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The coordinates of a window

With `T q = R(q + x)` and `V = T⁻¹ U`: averages, oscillations and the Hölder-1/2 seminorm are
transported by `T⁻¹` (AZ `sections/09-two-levels.tex:55`, `sections/05-preliminaries.tex:313`).
§5 and §9 use these facts; the other quantities of a window are in
`AnomalousScaling/TwoLevel/Window/Motion.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {R : Mat d} {U V : Set (Vec d)}

/-- The coordinates `q = T⁻¹ p = Rᵗp - x` of the window, `T q = R(q + x)`. -/
@[expose] def windowCoord (R : Mat d) (x p : Vec d) : Vec d :=
  matVecMul (matTranspose R) (p + -matVecMul R x)

theorem windowCoord_motion (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x q : Vec d) :
    windowCoord R x (matVecMul R (q + x)) = q := by
  rw [windowCoord, show matVecMul R (q + x) = matVecMul R q + matVecMul R x from
    Matrix.mulVec_add R q x, add_neg_cancel_right, matVecMul_transpose_matVecMul hR]

theorem motion_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x p : Vec d) :
    matVecMul R (windowCoord R x p + x) = p := by
  rw [show matVecMul R (windowCoord R x p + x) =
      matVecMul R (windowCoord R x p) + matVecMul R x from Matrix.mulVec_add R _ x,
    windowCoord, matVecMul_matVecMul_transpose hR, neg_add_cancel_right]

/-- `U = (T⁻¹)⁻¹ V` when `V = T⁻¹ U`. -/
theorem eq_preimage_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) : U = windowCoord R x ⁻¹' V := by
  ext p
  rw [hUV, Set.mem_preimage, Set.mem_preimage, motion_windowCoord hR]

theorem measurePreserving_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) :
    MeasurePreserving (windowCoord R x) (volume.restrict U) (volume.restrict V) :=
  measurePreserving_cubeMotion (orthogonal_transpose_mem hR) (-matVecMul R x)
    (eq_preimage_windowCoord hR hUV)

/-- Averages are transported by `T⁻¹`. -/
theorem volumeAverage_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) (f : Vec d → ℝ) :
    volumeAverage U (fun p ↦ f (windowCoord R x p)) = volumeAverage V f := by
  rw [eq_preimage_windowCoord hR hUV]
  exact volumeAverage_comp_rigid (orthogonal_transpose_mem hR) (-matVecMul R x) V f

theorem cubeOscillation_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) (k : ℤ) (f : Vec d → ℝ) :
    cubeOscillation U k (fun p ↦ f (windowCoord R x p)) = cubeOscillation V k f := by
  have h1 := volumeAverage_windowCoord hR hUV f
  have h2 := volumeAverage_windowCoord hR hUV fun q ↦ (f q - volumeAverage V f) ^ 2
  rw [cubeOscillation, cubeOscillation, normalizedL2On, normalizedL2On, h1, h2]

private theorem holderHalfSeminorm_windowCoord_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) (g : Vec d → Vec d) :
    holderHalfSeminorm U (fun p ↦ matVecMul R (g (windowCoord R x p))) ≤
      holderHalfSeminorm V g := by
  refine le_iInf₂ fun g' hg' ↦ ?_
  have hae : (fun p ↦ matVecMul R (g' (windowCoord R x p))) =ᵐ[volume.restrict U]
      fun p ↦ matVecMul R (g (windowCoord R x p)) :=
    ((measurePreserving_windowCoord hR hUV).quasiMeasurePreserving.ae hg').mono
      fun p hp ↦ congrArg (matVecMul R) hp
  refine (iInf₂_le (fun p ↦ matVecMul R (g' (windowCoord R x p))) hae).trans (iSup₂_le fun p hp ↦ iSup₂_le fun p' hp' ↦ ?_)
  rw [eq_preimage_windowCoord hR hUV] at hp hp'
  refine le_iSup₂_of_le (windowCoord R x p) hp (le_iSup₂_of_le (windowCoord R x p') hp' ?_)
  have h1 : matVecMul R (g' (windowCoord R x p)) - matVecMul R (g' (windowCoord R x p')) =
      matVecMul R (g' (windowCoord R x p) - g' (windowCoord R x p')) :=
    (Matrix.mulVec_sub R _ _).symm
  have h2 : windowCoord R x p - windowCoord R x p' = matVecMul (matTranspose R) (p - p') := by
    refine (Matrix.mulVec_sub (matTranspose R) _ _).symm.trans
      (congrArg (matVecMul (matTranspose R)) ?_)
    exact add_sub_add_right_eq_sub _ _ _
  rw [h1, h2, vecNorm_matVecMul_orthogonal hR,
    vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR)]

/-- `[R g(T⁻¹·)]_{C^{0,1/2}(U)} = [g]_{C^{0,1/2}(V)}`. -/
theorem holderHalfSeminorm_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) (g : Vec d → Vec d) :
    holderHalfSeminorm U (fun p ↦ matVecMul R (g (windowCoord R x p))) =
      holderHalfSeminorm V g := by
  refine le_antisymm (holderHalfSeminorm_windowCoord_le hR hUV g) ?_
  have hback : U = (fun p ↦ matVecMul (matTranspose R) (p + -matVecMul R x)) ⁻¹' V :=
    eq_preimage_windowCoord hR hUV
  have h := holderHalfSeminorm_windowCoord_le (orthogonal_transpose_mem hR) hback
    fun p ↦ matVecMul R (g (windowCoord R x p))
  have hid : ∀ q, windowCoord (matTranspose R) (-matVecMul R x) q = matVecMul R (q + x) := by
    intro q
    rw [windowCoord, show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R,
      show matVecMul (matTranspose R) (-matVecMul R x) = -x from by
        rw [show matVecMul (matTranspose R) (-matVecMul R x) =
            -matVecMul (matTranspose R) (matVecMul R x) from Matrix.mulVec_neg _ _,
          matVecMul_transpose_matVecMul hR], neg_neg]
  simp only [hid, windowCoord_motion hR, matVecMul_transpose_matVecMul hR] at h
  exact h

end AnomalousScaling.TwoLevel
