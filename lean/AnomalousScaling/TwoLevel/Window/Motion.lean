module

public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.Prelim.Shared.WindowCoord
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Transport of the §9 quantities from the origin to a window

AZ `sections/09-two-levels.tex:55`: the objects of a window `R(x + □_m)` are defined through the
pullback of Lemma `l.pre.pullback`(b). With `T q = R(q + x)`, a set `V` in the coordinates of the
origin and `U` the set of the window with `V = T⁻¹ U`, this file records how the quantities of §9
transform: averages, oscillations, the size `𝒩`, the affine slope, solutions, the shells
`k_l - k_{l'}`, `f_{l,l'}`, and the law of the environment (`l.pre.pullback`(b), second part).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {R : Mat d} {U V : Set (Vec d)}

/-- **The slope of the affine fit under a rigid motion**: if `w = w'(T⁻¹·) + c` then
`∇ℓ(w, U) = R ∇ℓ(w', V)`. -/
theorem affineSlope_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (w : ScalarL2 U) (w' : ScalarL2 V)
    (c : ℝ) (h : w =ᵐ[volume.restrict U] fun p ↦ w' (windowCoord R x p) + c) :
    affineSlope U hU w = matVecMul R (affineSlope V hV w') := by
  have hmp := measurePreserving_cubeMotion hR x hUV
  have hpull : ∀ᵐ q ∂volume.restrict V, w (matVecMul R (q + x)) = w' q + c := by
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with q hq
    rwa [windowCoord_motion hR] at hq
  -- the affine function `(a, g)` of the window is `(a - c + g·Rx, Rᵗg)` at the origin
  have hdist : ∀ (a : ℝ) (g : Vec d), affineDistOn U w a g =
      affineDistOn V w' (a - c + vecDot g (matVecMul R x)) (matVecMul (matTranspose R) g) := by
    intro a g
    rw [affineDistOn, affineDistOn, normalizedL2On, normalizedL2On,
      ← volumeAverage_windowCoord hR hUV fun q ↦ (w' q - affineEval
        (a - c + vecDot g (matVecMul R x)) (matVecMul (matTranspose R) g) q) ^ 2]
    unfold volumeAverage
    refine congrArg (fun t ↦ Real.sqrt ((volume U).toReal⁻¹ * t)) (integral_congr_ae ?_)
    filter_upwards [h] with p hp
    have hg : vecDot g p = vecDot (matVecMul (matTranspose R) g) (windowCoord R x p) +
        vecDot g (matVecMul R x) := by
      rw [windowCoord, vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
      change dotProduct g p = dotProduct g (p + -matVecMul R x) + dotProduct g (matVecMul R x)
      rw [dotProduct_add, dotProduct_neg, neg_add_cancel_right]
    rw [hp, affineEval, affineEval, hg]
    ring
  obtain ⟨a, ha⟩ := (eq_affineSlope_iff U hU w _).1 rfl
  have hmin : IsAffineMinimizer V w' (a - c + vecDot (affineSlope U hU w) (matVecMul R x))
      (matVecMul (matTranspose R) (affineSlope U hU w)) := by
    refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn _ _ _ _)
    refine le_csInf (affineDistSet_nonempty _ _) ?_
    rintro _ ⟨⟨b, e⟩, rfl⟩
    have hback := hdist (b + c - vecDot (matVecMul R e) (matVecMul R x)) (matVecMul R e)
    rw [matVecMul_transpose_matVecMul hR,
      show b + c - vecDot (matVecMul R e) (matVecMul R x) - c +
        vecDot (matVecMul R e) (matVecMul R x) = b by ring] at hback
    change _ ≤ affineDistOn V w' b e
    rw [← hdist, ha, ← hback]
    exact affineExcessRaw_le_affineDistOn _ _ _ _
  have := (eq_affineSlope_iff V hV w' _).2 ⟨_, hmin⟩
  rw [← this, matVecMul_matVecMul_transpose hR]

/-- A constant scalar matrix is invariant under `a ↦ a^{R,x}`. -/
theorem rigidPull_const_smul_one (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (s : ℝ) : rigidPull R x (fun _ ↦ s • (1 : Mat d)) = fun _ ↦ s • (1 : Mat d) := by
  funext q
  rw [rigidPull, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, orthogonal_transpose_mul hR]

/-- **`l.pre.pullback`(b) in the coordinates of the window**: `F(U, ξ, g; a)` is
`F(V, Rᵗξ, g^{R,x}; a^{R,x})(T⁻¹·) + ξ·Rx`, and its gradient is `R ∇F(V, …)(T⁻¹·)`. -/
theorem solution_windowCoord [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    {a b : CoeffField d} (hab : b = rigidPull R x a) (ha : IsUniformlyElliptic U a)
    (hb : IsUniformlyElliptic V b) (ξ : Vec d) (g : VectorL2 U) (g' : VectorL2 V)
    (hg : ∀ᵐ q ∂volume.restrict V, g' q = rigidPullVec R x g q) :
    (∀ᵐ p ∂volume.restrict U, solutionFun U hU a ha ξ g p =
        solutionFun V hV b hb (matVecMul (matTranspose R) ξ) g' (windowCoord R x p) +
          vecDot ξ (matVecMul R x)) ∧
      ∀ᵐ p ∂volume.restrict U, solutionGrad U hU a ha ξ g p =
        matVecMul R
          (solutionGrad V hV b hb (matVecMul (matTranspose R) ξ) g' (windowCoord R x p)) := by
  subst hab
  have h := solution_rigidPull hR x hUc hVc hUV hU hV ha hb ξ g g' hg
  have hmp := (measurePreserving_windowCoord hR hUV).quasiMeasurePreserving
  constructor
  · filter_upwards [hmp.ae h.1] with p hp
    rw [motion_windowCoord hR] at hp
    exact hp
  · filter_upwards [hmp.ae h.2] with p hp
    rw [motion_windowCoord hR] at hp
    rw [hp, matVecMul_matVecMul_transpose hR]

/-! ### The shells -/

/-- `(k_l - k_{l'})(ω^{R,x}) = (k_l - k_{l'})(ω)^{R,x}`. -/
theorem shellBand_envPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (ω : ℤ → ShellField d) (l' l : ℤ) :
    shellBand (envPull R x ω) l' l = rigidPull R x (shellBand ω l' l) := by
  funext q
  have h : ∀ k, coeffField 0 k (envPull R x ω) q = rigidPull R x (coeffField 0 k ω) q :=
    fun k ↦ congrFun (rigidPull_coeffField hR x 0 k ω).symm q
  have h1 := coeffField_eq_add_shellBand 0 (envPull R x ω) l' l q
  rw [h, h, rigidPull, rigidPull, coeffField_eq_add_shellBand 0 ω l' l, Matrix.mul_add,
    Matrix.add_mul] at h1
  exact (add_left_cancel h1).symm

/-- `((k_l - k_{l'}) F)^{R,x} = (k_l - k_{l'})(ω^{R,x}) F^{R,x}`. -/
theorem transpose_mulVec_shellBand (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (ω : ℤ → ShellField d) (l' l : ℤ) (q F : Vec d) :
    matVecMul (matTranspose R) (matVecMul (shellBand ω l' l (matVecMul R (q + x))) F) =
      matVecMul (shellBand (envPull R x ω) l' l q) (matVecMul (matTranspose R) F) := by
  rw [shellBand_envPull hR]
  change (matTranspose R).mulVec ((shellBand ω l' l (matVecMul R (q + x))).mulVec F) =
    (matTranspose R * shellBand ω l' l (matVecMul R (q + x)) * R).mulVec
      ((matTranspose R).mulVec F)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (matTranspose R * _),
    orthogonal_mul_transpose hR, Matrix.mul_one]

/-! ### The law -/

end AnomalousScaling.TwoLevel
