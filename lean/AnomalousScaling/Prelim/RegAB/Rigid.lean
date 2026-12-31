module

public import AnomalousScaling.Prelim.RegAB.Iteration
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shared.WindowCoord
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransport

/-!
# Rotating the path iteration

The error, forcing and oscillation on each physical path cube are
transported simultaneously through the same orthogonal change of
coordinates. The path centres stay in the coordinate frame of the count.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ} {R : Mat d}

/-- The coordinate preimage of a rotated cube. -/
theorem reg_preimage_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ) :
    matVecMul R ⁻¹' rotCube R x l = cube x l := by
  simpa only [zero_add, add_zero] using preimage_rigid_rotCube hR 0 x l

/-- Scalar oscillation and the Hölder forcing size are preserved by rotation. -/
theorem reg_rotCube_oscillation_sizeDelta (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) (σbar : ℤ → ℝ) (f : Vec d → ℝ) (g : Vec d → Vec d) :
    cubeOscillation (rotCube R x l) l f = cubeOscillation (cube x l) l (fun y ↦ f (matVecMul R y)) ∧
    sizeDelta σbar l (rotCube R x l) g = sizeDelta σbar l (cube x l) (rigidPullVec R 0 g) := by
  have hpre : cube x l = (fun q ↦ matVecMul R (q + 0)) ⁻¹' rotCube R x l := by
    simpa only [add_zero] using (reg_preimage_rotCube hR x l).symm
  have h1 := AnomalousScaling.TwoLevel.cubeOscillation_windowCoord hR hpre l (fun q ↦ f (matVecMul R (q + 0)))
  have h2 := AnomalousScaling.TwoLevel.holderHalfSeminorm_windowCoord hR hpre (rigidPullVec R 0 g)
  simp only [AnomalousScaling.TwoLevel.motion_windowCoord hR] at h1
  simp only [rigidPullVec, AnomalousScaling.TwoLevel.motion_windowCoord hR, matVecMul_matVecMul_transpose hR] at h2
  exact ⟨by simpa only [add_zero] using h1, by rw [sizeDelta, sizeDelta, h2]⟩

private theorem reg_translateSet_neg_cube (z : Vec d) (j : ℤ) :
    translateSet (-z) (cube z j) = openCubeSet (originCube d j) := by
  ext x
  change (∃ y ∈ cube z j, x = y + -z) ↔ x ∈ openCubeSet (originCube d j)
  constructor
  · intro ⟨y, hy, hxy⟩
    rw [hxy]
    change y ∈ (fun q ↦ z + q) '' openCubeSet (originCube d j) at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rwa [show z + q + -z = q by abel]
  · intro hx
    refine ⟨z + x, ?_, by abel⟩
    exact ⟨x, hx, rfl⟩

private theorem reg_h1_transport_toFun {U V : Set (Vec d)} (h : U = V) (u : H1Function U) :
    (h ▸ u : H1Function V).toFun = u.toFun := by
  cases h
  rfl

private theorem reg_transport_weakSolution {U V : Set (Vec d)} (h : U = V)
    {b : CoeffField d} {g : Vec d → Vec d} {u : H1Function U}
    (hu : IsDivFormWeakSolutionOn b U u g) :
    IsDivFormWeakSolutionOn b V (h ▸ u) g := by
  cases h
  exact hu

private theorem reg_weakSolution_rotated (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (z : Vec d) (j : ℤ) {b : CoeffField d} {g : Vec d → Vec d}
    {u : H1Function (rotCube R z j)} (hu : IsDivFormWeakSolutionOn b (rotCube R z j) u g) :
    ∃ v : H1Function (cube z j), v.toFun = (fun y ↦ u.toFun (matVecMul R y)) ∧
      IsDivFormWeakSolutionOn (rigidPull R 0 b) (cube z j) v (rigidPullVec R 0 g) := by
  let f := H1Function.rigidPull hR z j u
  have hf := isDivFormWeakSolutionOn_rigidPull hR hu
  let W := cube z j
  have heq : translateSet (-z) W = openCubeSet (originCube d j) := reg_translateSet_neg_cube z j
  let f' : H1Function (translateSet (-z) W) := heq.symm ▸ f
  have hto : f'.toFun = f.toFun := reg_h1_transport_toFun heq.symm f
  have hf' : IsDivFormWeakSolutionOn (rigidPull R z b) (translateSet (-z) W) f'
      (rigidPullVec R z g) := reg_transport_weakSolution heq.symm hf
  let v := H1Function.untranslate (-z) f'
  have hid (y : Vec d) : y + -z + z = y := by abel
  refine ⟨v, ?_, ?_⟩
  · funext y
    change f'.toFun (y + -z) = _
    rw [hto, H1Function.rigidPull_toFun, hid]
  · have hh := isDivFormWeakSolutionOn_untranslate (-z) hf'
    have hb' : (fun y ↦ rigidPull R z b (y + -z)) = rigidPull R 0 b := by
      funext y
      simp only [rigidPull, add_zero, hid]
    have hg' : (fun y ↦ rigidPullVec R z g (y + -z)) = rigidPullVec R 0 g := by
      funext y
      simp only [rigidPullVec, add_zero, hid]
    rw [hb', hg'] at hh
    exact hh

private theorem reg_skew_rotate (R : Mat d) {H : Mat d} (hH : matTranspose H = -H) :
    matTranspose (matTranspose R * H * R) = -(matTranspose R * H * R) := by
  change (R.transpose * H * R).transpose = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show H.transpose = -H from hH, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rfl

/-- The path iteration with every cube rotated by the same orthogonal matrix. -/
theorem exists_regularity_rotatedPathIteration (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε A C : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ A ∧ 1 ≤ C ∧
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (T : Finset ℤ) (x z : Vec d) (l : ℤ) {n m : ℤ}, n ≤ m →
      let W := rotCube R z l
      (∀ j : ℤ, j ≤ m → rotCube R (pathCentre T j x) j ⊆ W) →
      ∀ (b : CoeffField d), IsUniformlyElliptic W b →
      ∀ (σbar : ℤ → ℝ), (∀ j, 0 < σbar j) →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W), IsDivFormWeakSolutionOn b W u g →
      ∀ (B : Finset ℤ), B ⊆ Finset.Icc n m →
      ∀ H : ℤ → Mat d, (∀ j, matTranspose (H j) = -(H j)) →
      let U := fun j ↦ rotCube R (pathCentre T j x) j
      let e := fun j ↦ homogErrorS (1 / 32) R (pathCentre T j x) j (fun y ↦ b y - H j) (σbar j)
      let δ := fun j ↦ sizeDelta σbar j (U j) g
      (∀ j ∈ Finset.Icc n m, δ j ≠ ∞) →
      (∀ j ∈ Finset.Icc n m, j ∉ B →
        pathCentre T (j - (k : ℤ)) x = pathCentre T j x ∧ e j ≤ ε) →
      cubeOscillation (U n) n u.toFun ≤
        Real.exp (A * ((k : ℝ) + 1) * ((B.card : ℝ) + 1) +
          A * C * ∑ j ∈ Finset.Icc n m, if j ∈ B then 0 else e j) *
          (cubeOscillation (U m) m u.toFun + C * ∑ j ∈ Finset.Icc n m, (δ j).toReal) := by
  classical
  obtain ⟨k, ε, A, C, hk, hε, hA, hC, hit⟩ := exists_regularity_pathIteration d
  refine ⟨k, ε, A, C, hk, hε, hA, hC, ?_⟩
  intro R hR T x z l n m hnm W hsub b hb σbar hσ g hg u hu B hB H hH U e δ hδ hgood
  obtain ⟨v, hv, hvEq⟩ := reg_weakSolution_rotated hR z l hu
  have hpre : cube z l = (fun y ↦ matVecMul R (y + 0)) ⁻¹' W := by
    simpa only [add_zero] using (reg_preimage_rotCube hR z l).symm
  have hsub' (j : ℤ) (hj : j ≤ m) : cube (pathCentre T j x) j ⊆ cube z l := by
    rw [← reg_preimage_rotCube hR (pathCentre T j x) j, ← reg_preimage_rotCube hR z l]
    exact Set.preimage_mono (hsub j hj)
  have hg' : MemVectorL2 (cube z l) (rigidPullVec R 0 g) :=
    (Matrix.mulVecLin (matTranspose R)).toContinuousLinearMap.comp_memLp'
      (hg.comp_measurePreserving (measurePreserving_cubeMotion hR 0 hpre))
  let H' := fun j ↦ matTranspose R * H j * R
  let b' := rigidPull R 0 b
  have heq (j : ℤ) :
      homogErrorS (1 / 32) 1 (pathCentre T j x) j (fun y ↦ b' y - H' j) (σbar j) = e j := by
    have hh : (fun y ↦ b' y - H' j) = rigidPull R 0 (fun y ↦ b y - H j) := by
      funext y
      simp only [b', H', rigidPull, Matrix.mul_sub, Matrix.sub_mul]
    have hzero : matVecMul (matTranspose (1 : Mat d)) 0 = 0 := Matrix.mulVec_zero _
    simp only [hh, homogErrorS, homogError_rigidPull (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)),
      mul_one, hzero, add_zero, e]
  have hδeq (j : ℤ) : sizeDelta σbar j (cube (pathCentre T j x) j) (rigidPullVec R 0 g) = δ j :=
    (reg_rotCube_oscillation_sizeDelta hR _ _ σbar u.toFun g).2.symm
  have hosc (j : ℤ) : cubeOscillation (cube (pathCentre T j x) j) j v.toFun =
      cubeOscillation (U j) j u.toFun := by
    rw [hv, (reg_rotCube_oscillation_sizeDelta hR _ _ σbar u.toFun g).1]
  have h := hit T x (cube z l) hnm hsub' b' (hb.rigidPull hR hpre) σbar hσ
    (rigidPullVec R 0 g) hg' v hvEq B hB H' (fun j ↦ reg_skew_rotate R (hH j))
    (fun j hj ↦ by
      change sizeDelta σbar j (cube (pathCentre T j x) j) (rigidPullVec R 0 g) ≠ ∞
      rw [hδeq]; exact hδ j hj) (fun j hj hjB ↦
      ⟨(hgood j hj hjB).1, by
        change homogErrorS (1 / 32) 1 (pathCentre T j x) j (fun y ↦ b' y - H' j) (σbar j) ≤ ε
        rw [heq]; exact (hgood j hj hjB).2⟩)
  simpa only [heq, hδeq, hosc] using h

end AnomalousScaling.Prelim
