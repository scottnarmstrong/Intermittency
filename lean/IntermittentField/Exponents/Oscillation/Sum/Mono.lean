module

public import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Projections.Approx
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Face gradients are additive over the children of a cube (08:190-195)

For `φ` continuous, the face gradient `P_j∇φ` of a cube of `𝒬_{i-j}` is the average of those of its children
(`exists_contDiff_faceExact` reduces it to `C¹` functions, where it is the cube average of `∇g`). Hence the
`p`-th moments of `|P_j∇φ|` over the depth-`j` cubes increase with `j` for `p ≥ 1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The face gradient of a cube is the average of the face gradients of its children. -/
theorem exosc_faceGrad_children (i : ℤ) {φ : Vec d → ℝ} (hφ : Continuous φ) {j : ℕ} {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d i) j) :
    cubeFaceGrad (latticePt R.scale R.index) R.scale φ =
      ((3 : ℝ) ^ d)⁻¹ •
        ∑ R' ∈ childCubes R, cubeFaceGrad (latticePt R'.scale R'.index) R'.scale φ := by
  obtain ⟨K₀, hK⟩ := exists_contDiff_faceExact i hφ one_pos
  obtain ⟨g, hg, -, -, hface⟩ := hK (max K₀ (j + 1)) (le_max_left _ _)
  have hch : ∀ R' ∈ childCubes R, R' ∈ descendantsAtDepth (originCube d i) (j + 1) := fun R' h ↦ by
    rw [descendantsAtDepth_succ]
    exact Finset.mem_biUnion.2 ⟨R, hR, h⟩
  rw [← hface j (by omega) R hR, cubeFaceGrad_eq_average_grad _ _ hg]
  funext a
  have hG : Continuous fun x ↦ fderiv ℝ g x (Pi.single a 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : IntegrableOn (fun x ↦ fderiv ℝ g x (Pi.single a 1)) (cubeSet R) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube hG
  rw [← cubeAverage_eq_volumeAverage_cube,
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R 1 _ hint, descendantsAverage,
    descendantsAtDepth_one, childCubes_card]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun R' hR' ↦ ?_
  rw [← hface (j + 1) (by omega) R' (hch R' hR'), cubeFaceGrad_eq_average_grad _ _ hg,
    cubeAverage_eq_volumeAverage_cube]

omit [NeZero d] in
/-- Jensen for the `p`-th moment of a norm over a finite average. -/
theorem exosc_norm_rpow_avg_le {ι : Type*} (s : Finset ι) (v : ι → Vec d) {p : ℝ} (hp : 1 ≤ p)
    (hs : s.Nonempty) :
    vecNorm ((s.card : ℝ)⁻¹ • ∑ i ∈ s, v i) ^ p ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, vecNorm (v i) ^ p := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have h1 : vecNorm ((s.card : ℝ)⁻¹ • ∑ i ∈ s, v i) ≤ ∑ i ∈ s, (s.card : ℝ)⁻¹ * vecNorm (v i) := by
    have : (WithLp.toLp 2 ((s.card : ℝ)⁻¹ • ∑ i ∈ s, v i) : EuclideanSpace ℝ (Fin d)) =
        (s.card : ℝ)⁻¹ • ∑ i ∈ s, WithLp.toLp 2 (v i) := by simp
    rw [vecNorm, this, norm_smul, ← Finset.mul_sum, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.2 hc).le
  have h2 := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ)⁻¹) (fun i ↦ vecNorm (v i))
    (fun _ _ ↦ (inv_pos.2 hc).le) (by simp [Finset.sum_const, hc.ne']) (fun i _ ↦ by simp [vecNorm]) hp
  exact ((Real.rpow_le_rpow (by simp [vecNorm]) h1 (by linarith)).trans h2).trans_eq
    (Finset.mul_sum _ _ _).symm

/-- The `p`-th moment of `|P_j∇φ|` over the depth-`j` cubes of `□_i` increases with `j`. -/
theorem exosc_faceMoment_mono (i : ℤ) {φ : Vec d → ℝ} (hφ : Continuous φ) {p : ℝ} (hp : 1 ≤ p)
    {j j' : ℕ} (h : j ≤ j') :
    descendantsAverage (originCube d i) j
        (fun R ↦ vecNorm (cubeFaceGrad (latticePt R.scale R.index) R.scale φ) ^ p) ≤
      descendantsAverage (originCube d i) j'
        (fun R ↦ vecNorm (cubeFaceGrad (latticePt R.scale R.index) R.scale φ) ^ p) := by
  induction h with
  | refl => exact le_rfl
  | @step j' _ ih =>
    refine ih.trans ?_
    set Q := originCube d i
    set F : TriadicCube d → ℝ :=
      fun R ↦ vecNorm (cubeFaceGrad (latticePt R.scale R.index) R.scale φ) ^ p
    have hsum : ∑ S ∈ descendantsAtDepth Q (j' + 1), F S = ∑ R ∈ descendantsAtDepth Q j', ∑ S ∈ childCubes R, F S := by
      rw [descendantsAtDepth_succ, Finset.sum_biUnion]
      intro R _ S _ hRS
      exact disjoint_childCubes_of_ne hRS
    have hD : (0 : ℝ) < (descendantsAtDepth Q j').card := Nat.cast_pos.2 (descendantsAtDepth_nonempty Q j').card_pos
    dsimp only [descendantsAverage]
    rw [Nat.succ_eq_add_one, descendantsAtDepth_card_succ, hsum]
    push_cast
    rw [mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hD).le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR ↦ ?_
    have hc := childCubes_card R
    have := exosc_norm_rpow_avg_le (childCubes R)
      (fun R' ↦ cubeFaceGrad (latticePt R'.scale R'.index) R'.scale φ) hp
      (Finset.card_pos.1 (by rw [hc]; positivity))
    rw [hc] at this
    push_cast at this
    rw [← exosc_faceGrad_children i hφ hR] at this
    exact this
