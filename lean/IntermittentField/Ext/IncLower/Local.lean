module

public import IntermittentField.Exponents.Projections.Face
import IntermittentField.Ext.IncLower.BoundaryPairing
import IntermittentField.Ext.IncLower.Duality
import IntermittentField.Ext.IncLower.Moments
import IntermittentField.Inviscid.Cells.Diff
import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.HomogDet.CompareNorms

/-!
# The local increment estimate

For smooth face data, split the mean directional derivative into the cutoff
increment pairing and the boundary pairing. Uniform approximation changes the
cutoff increment by at most twice the approximation error divided by its length.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private theorem incLower_cubeCenter_eq_latticePt (Q : TriadicCube d) :
    cubeCenter Q = latticePt Q.scale Q.index := by
  ext i
  simp [cubeCenter, cubeScaleFactor, latticePt, mul_comm]

private theorem incLower_fderiv_sum (g : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ g x v = ∑ i : Fin d, v i * fderiv ℝ g x (Pi.single i 1) := by
  classical
  have hv : (∑ i : Fin d, v i • (Pi.single i (1 : ℝ) : Vec d)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  conv_lhs => rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem incLower_directional_average (Q : TriadicCube d) (v : Vec d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) :
    cubeAverage Q (fun x ↦ fderiv ℝ g x v) =
      vecDot v (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale g) := by
  have hc := hg.continuous_fderiv (by simp)
  have hi (i : Fin d) : IntegrableOn (fun x ↦ v i * fderiv ℝ g x (Pi.single i 1))
      (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube (continuous_const.mul (hc.clm_apply continuous_const))
  simp only [vecDot, cubeFaceGrad_eq_average_grad _ _ hg]
  simp_rw [← cubeAverage_eq_volumeAverage_cube, incLower_fderiv_sum g _ v]
  simp only [Homogenization.cubeAverage]
  rw [integral_finsetSum _ (fun i _ ↦ hi i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  ring

private theorem incLower_test_approximation (Q : TriadicCube d)
    {h : ℝ≥0} (hh : 0 < h) {r : ℝ} (hr : 0 < r) (hrh : r < h)
    {v : Vec d} (hv : ‖v‖ ≤ 1) {g u : Vec d → ℝ}
    (hg : Continuous g) (hu : Continuous u) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ openCubeSet Q, |g x - u x| ≤ ε) :
    let φ := incLowerCutoff (cubeCenter Q) (cubeRadius Q) h
    let Δ := fun (f : Vec d → ℝ) (x : Vec d) ↦ (f (x + r • v) - f x) / r
    |cubeAverage Q (fun x ↦ φ x * Δ g x)| ≤
      |cubeAverage Q (fun x ↦ φ x * Δ u x)| + 2 * ε / r := by
  intro φ Δ
  have hφ := incLowerCutoff_properties (cubeCenter Q) (cubeRadius Q) h hh
  have hdelta (f : Vec d → ℝ) (hf : Continuous f) : Continuous (Δ f) := by
    exact ((hf.comp (by fun_prop)).sub hf).div_const r
  have hij (f : Vec d → ℝ) (hf : Continuous f) :
      IntegrableOn (fun x ↦ φ x * Δ f x) (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube (hφ.1.continuous.mul (hdelta f hf))
  have hd :
      cubeAverage Q (fun x ↦ φ x * Δ g x) - cubeAverage Q (fun x ↦ φ x * Δ u x) =
        cubeAverage Q (fun x ↦ φ x * (Δ g x - Δ u x)) := by
    simp only [Homogenization.cubeAverage, ← mul_sub, ← integral_sub (hij g hg) (hij u hu)]
  have he : |cubeAverage Q (fun x ↦ φ x * (Δ g x - Δ u x))| ≤ 2 * ε / r := by
    rw [cubeAverage_eq_integral_normalizedCubeMeasure, integral_normalizedCubeMeasure_eq_volumeAverage]
    refine ivcells_abs_volumeAverage_le (isBounded_openCubeSet Q) (by positivity) fun x hx ↦ ?_
    by_cases hz : φ x = 0
    · simp only [hz, zero_mul, abs_zero]
      positivity
    · have hnx : ‖x - cubeCenter Q‖ < cubeRadius Q - h :=
        lt_of_not_ge fun hx' ↦ hz (hφ.2.2.1 x hx')
      have hmove : ‖r • v‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact (mul_le_mul_of_nonneg_left hv hr.le).trans_eq (mul_one r)
      have hx' : x + r • v ∈ openCubeSet Q := by
        rw [← ball_cubeCenter_eq_openCubeSet, Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
        exact (norm_add_le _ _).trans_lt (by linarith only [hnx, hmove, hrh])
      have habs : |Δ g x - Δ u x| ≤ 2 * ε / r := by
        change |(g (x + r • v) - g x) / r - (u (x + r • v) - u x) / r| ≤ _
        rw [← sub_div, abs_div, abs_of_pos hr]
        apply div_le_div_of_nonneg_right _ hr.le
        rw [show g (x + r • v) - g x - (u (x + r • v) - u x) =
          (g (x + r • v) - u (x + r • v)) - (g x - u x) by ring]
        exact (abs_sub _ _).trans (by linarith only [hclose x hx, hclose _ hx'])
      rw [abs_mul, abs_of_nonneg (hφ.2.1 x).1]
      exact (mul_le_mul (hφ.2.1 x).2 habs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← hd] at he
  calc
    _ ≤ |cubeAverage Q (fun x ↦ φ x * Δ u x)| +
          |cubeAverage Q (fun x ↦ φ x * Δ g x) - cubeAverage Q (fun x ↦ φ x * Δ u x)| := by
      simpa only [add_sub_cancel] using abs_add_le (cubeAverage Q (fun x ↦ φ x * Δ u x))
        (cubeAverage Q (fun x ↦ φ x * Δ g x) - cubeAverage Q (fun x ↦ φ x * Δ u x))
    _ ≤ _ := add_le_add_right he _

/-- Finite-scale lower estimate on a single cube, using the face data of a smooth approximation. -/
theorem incLower_local_finite [NeZero d] (Q : TriadicCube d) {j : ℕ} (hj : 2 ≤ j) {r : ℝ}
    (hr : 0 < r) (hrh : r < cubeScaleFactor Q / 3 ^ j)
    (v : Vec d) (hv : Book.Ch02.vecNorm v = 1) {g u : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) (hu : Continuous u) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ openCubeSet Q, |g x - u x| ≤ ε)
    {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ x ∈ openCubeSet Q, ∀ i, |fderiv ℝ g x (Pi.single i 1)| ≤ B)
    {p : ℝ} (hp : 2 ≤ p) (J : ℕ) :
    |vecDot v (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale g)| ≤
      (cubeAverage Q (fun x ↦ |(u (x + r • v) - u x) / r| ^ p)) ^ (1 / p) +
        ((32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) *
          (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s *
            (descendantsAverage Q (j + s) (fun R ↦
              Book.Ch02.vecNorm (cubeFaceGrad (latticePt R.scale R.index) R.scale g) ^ p)) ^
                (1 / p)) + (2 * ε / r + ((d : ℝ) * B) / 3 ^ J)) := by
  let c := cubeCenter Q
  let R := cubeRadius Q
  let h : ℝ≥0 := ⟨cubeScaleFactor Q / 3 ^ j, by unfold cubeScaleFactor; positivity⟩
  have hh : 0 < h := by change 0 < cubeScaleFactor Q / 3 ^ j; unfold cubeScaleFactor; positivity
  have hv₁ : ‖v‖ ≤ 1 := (AnomalousScaling.norm_le_vecNorm v).trans_eq hv
  let φ := incLowerCutoff c R h
  let ψ := incLowerSegmentAvg φ r v
  let w := fun x ↦ 1 - ψ x
  let F := fun x ↦ fderiv ℝ g x v
  let Δ := fun (f : Vec d → ℝ) (x : Vec d) ↦ (f (x + r • v) - f x) / r
  have hφ := incLowerCutoff_properties c R h hh
  have hψ := incLowerSegmentAvg_properties hφ.1 hφ.2.1 hr v
  have hw : LipschitzWith h⁻¹ w := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [w, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using hψ.1.dist_le_mul x y
  have hw₁ (x : Vec d) : |w x| ≤ 1 := abs_le.2 (by
    dsimp only [w]; constructor <;> linarith only [(hψ.2 x).1, (hψ.2 x).2])
  have hwzero (x : Vec d) (hx : ‖x - c‖ ≤ R - 3 * h) : w x = 0 := by
    dsimp only [w, ψ, φ]
    rw [incLowerSegmentAvg_eq_one c R hh hr hrh.le hv₁ hx, sub_self]
  have hF : Continuous F := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : cubeAverage Q (fun x ↦ ψ x * F x) = cubeAverage Q (fun x ↦ φ x * Δ g x) := by
    have hR : R = (3 : ℝ) ^ Q.scale / 2 := by simp [R, cubeRadius, cubeScaleFactor, div_eq_mul_inv, mul_comm]
    simp only [cubeAverage_eq_volumeAverage_cube, ← incLower_cubeCenter_eq_latticePt, volumeAverage]
    congr 1
    have he := incLower_segment_duality c Q.scale hh hr hrh v hv₁ hg
    dsimp only at he
    simpa only [ψ, F, Δ, φ, hR] using he
  have hi {f : Vec d → ℝ} (hf : Continuous f) : IntegrableOn f (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube hf
  have hsplit : cubeAverage Q F =
      cubeAverage Q (fun x ↦ ψ x * F x) + cubeAverage Q (fun x ↦ w x * F x) := by
    have hadd :
        (∫ x in cubeSet Q, ψ x * F x) + (∫ x in cubeSet Q, w x * F x) =
          ∫ x in cubeSet Q, ψ x * F x + w x * F x :=
      (integral_add (hi (hψ.1.continuous.mul hF)) (hi (hw.continuous.mul hF))).symm
    rw [Homogenization.cubeAverage, Homogenization.cubeAverage,
      Homogenization.cubeAverage, ← mul_add, hadd]
    congr 2
    funext x
    dsimp only [w]
    ring
  have hdu : Continuous (Δ u) := ((hu.comp (by fun_prop)).sub hu).div_const r
  have htest (x : Vec d) : |φ x| ≤ 1 :=
    (abs_of_nonneg (hφ.2.1 x).1).trans_le (hφ.2.1 x).2
  have hinc := (incLower_test_approximation Q hh hr hrh hv₁ hg.continuous hu hε hclose).trans
    (add_le_add_left (incLower_abs_test_average_le Q hφ.1.continuous htest hdu
      (one_le_two.trans hp)) _)
  have hdir (x : Vec d) (hx : x ∈ openCubeSet Q) : |F x| ≤ (d : ℝ) * B := by
    change |fderiv ℝ g x v| ≤ _
    rw [incLower_fderiv_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        have hvi : |v i| ≤ 1 := (norm_le_pi_norm v i).trans hv₁
        exact (mul_le_mul hvi (hFB x hx i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  have hBnd := incLower_boundary_pairing_le Q hj w F hw₁ hwzero hw hF
    (mul_nonneg (Nat.cast_nonneg d) hB) hdir (one_lt_two.trans_le hp) J
  have hc : ∀ S : TriadicCube d, |cubeAverage S F| ≤
      Book.Ch02.vecNorm (cubeFaceGrad (latticePt S.scale S.index) S.scale g) := fun S ↦ by
    rw [incLower_directional_average S v hg]
    exact (Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq (by rw [hv, one_mul])
  have hcmp (s : ℕ) :
      (descendantsAverage Q (j + s) (fun S ↦ |cubeAverage S F| ^ p)) ^ (1 / p) ≤
        (descendantsAverage Q (j + s) (fun S ↦
          Book.Ch02.vecNorm (cubeFaceGrad (latticePt S.scale S.index) S.scale g) ^ p)) ^ (1 / p) :=
    Real.rpow_le_rpow
      (descendantsAverage_nonneg _ _ _ fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (descendantsAverage_le_descendantsAverage _ _ fun S _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (hc S) (zero_le_two.trans hp))
      (div_nonneg zero_le_one (zero_le_two.trans hp))
  have hsum := Finset.sum_le_sum (s := Finset.range (J + 1)) fun s _ ↦
    mul_le_mul_of_nonneg_left (hcmp s) (by positivity : 0 ≤ (1 / 3 : ℝ) ^ s)
  rw [← incLower_directional_average Q v hg, ← show cubeAverage Q (fun x ↦ fderiv ℝ g x v) =
    cubeAverage Q F from rfl, hsplit, hd]
  refine (abs_add_le ..).trans ?_
  have hBnd' := hBnd.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsum (by positivity)) _)
  linarith only [hinc, hBnd']

end

end IntermittentField
