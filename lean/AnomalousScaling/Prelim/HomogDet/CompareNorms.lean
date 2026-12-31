module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualFieldPairing
import Homogenization.Book.Ch03.ABK26.FluxComparisonCZ
import Homogenization.Multiscale.NormalizedDomainCube

/-!
# The norm `‖·‖_{W̲^{s,2}}` and CoarseGraining's dual norms

ABK26's dual norm `‖F‖_{W̲^{-s,2}(Q)}` is the least `B` with `|⨍_Q F·ψ| ≤ B ‖ψ‖_{W̲^{s,2}(Q)}`.
The comparison estimates are therefore stated against all test fields `ψ ∈ H^s(Q)`, with
`‖ψ‖_{W̲^{s,2}(Q)}` the quantity `fracFullNorm`. This file identifies it with the library's norm
on a triadic cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- `‖ψ‖_{W̲^{s,2}(U)} = 3^{-sl} ‖ψ‖_{L̲²(U)} + 𝔥_s(ψ;U)` for a cube `U` of scale `l`. -/
@[expose] noncomputable def fracFullNorm (s : ℝ) (l : ℤ) (U : Set (Vec d))
    (ψ : Vec d → Vec d) : ℝ :=
  (3 : ℝ) ^ (-(s * l)) * Real.sqrt (volumeAverage U fun y ↦ vecNormSq (ψ y)) +
    (fracSeminorm s U ψ).toReal

theorem fracFullNorm_nonneg (s : ℝ) (l : ℤ) (U : Set (Vec d)) (ψ : Vec d → Vec d) :
    0 ≤ fracFullNorm s l U ψ :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _))
    ENNReal.toReal_nonneg

/-- Averages of dot products are invariant under the pullback. -/
theorem volumeAverage_dot_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x w : Vec d) (k : ℤ) (F G : Vec d → Vec d) :
    volumeAverage (cube w k) (fun y ↦ vecDot (rigidPullVec R x F y) (rigidPullVec R x G y)) =
      volumeAverage (rotCube R (x + w) k) fun z ↦ vecDot (F z) (G z) := by
  rw [← preimage_rigid_rotCube hR x w k,
    ← volumeAverage_comp_rigid hR x (rotCube R (x + w) k)]
  exact congrArg (volumeAverage _) (funext fun y ↦
    vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) _ _)

theorem fracFullNorm_rigidPullVec (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (s : ℝ) (x w : Vec d) (k : ℤ) (ψ : Vec d → Vec d) :
    fracFullNorm s k (cube w k) (rigidPullVec R x ψ) =
      fracFullNorm s k (rotCube R (x + w) k) ψ := by
  unfold fracFullNorm vecNormSq
  rw [fracSeminorm_rigidPullVec hR, volumeAverage_dot_rigidPullVec hR]

/-! ### The library's normalized norms on a triadic cube -/

/-- The normalized measure of a triadic cube, on the open cube. -/
theorem normalizedCubeMeasure_eq_smul_openCubeSet (Q : TriadicCube d) :
    normalizedCubeMeasure Q =
      (volume (openCubeSet Q))⁻¹ • volume.restrict (openCubeSet Q) := by
  have hvol : volume (openCubeSet Q) = ENNReal.ofReal (cubeVolume Q) := by
    rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal]
  rw [normalizedCubeMeasure, cubeMeasure,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet, hvol,
    ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]

theorem integral_normalizedCubeMeasure_eq_volumeAverage (Q : TriadicCube d) (f : Vec d → ℝ) :
    ∫ y, f y ∂normalizedCubeMeasure Q = volumeAverage (openCubeSet Q) f := by
  rw [normalizedCubeMeasure_eq_smul_openCubeSet, integral_smul_measure, ENNReal.toReal_inv]
  rfl

private theorem isFiniteMeasure_cubeMeasure_aux (Q : TriadicCube d) :
    IsFiniteMeasure (cubeMeasure Q) :=
  ⟨lt_top_iff_ne_top.2 (cubeMeasure_apply_univ_ne_top Q)⟩

private theorem kernel_aestronglyMeasurable {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g) :
    AEStronglyMeasurable (cubeEuclideanWspKernel s FiniteLpExponent.two g)
      (Gagliardo.gagliardoCubeMeasure Q) := by
  have hrestr : volume.restrict (cubeSet Q) = volume.restrict (openCubeSet Q) :=
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  have hgm : AEStronglyMeasurable (fun y ↦ HilbertVec.ofVec (g y)) (cubeMeasure Q) := by
    rw [cubeMeasure, hrestr]
    exact (memHilbertVectorL2_hilbertifyVecField hg).aestronglyMeasurable
  have hnm := (ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg).aestronglyMeasurable
  have := isFiniteMeasure_cubeMeasure_aux Q
  have hdist : Measurable fun z : Vec d × Vec d ↦ euclideanDist z.1 z.2 := by
    unfold euclideanDist euclideanNorm vecNormSq vecDot
    fun_prop
  exact (hdist.pow_const _).aestronglyMeasurable.smul
    ((hnm.comp_fst (ν := cubeMeasure Q)).sub (hgm.comp_snd (μ := normalizedCubeMeasure Q)))

private theorem wspESeminorm_eq_fracSeminorm {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g) :
    cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g =
      fracSeminorm s.1 (openCubeSet Q) g := by
  have := isFiniteMeasure_cubeMeasure_aux Q
  have hk := kernel_aestronglyMeasurable s hg
  have hp : (FiniteLpExponent.two.exponent).toReal = 2 := by
    change (2 : ℝ≥0∞).toReal = 2
    exact ENNReal.toReal_ofNat 2
  have hpt : ∀ x y : Vec d,
      ‖cubeEuclideanWspKernel s FiniteLpExponent.two g (x, y)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (vecNormSq (g x - g y)) *
          ENNReal.ofReal (Ch02.vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s.1)) := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [cubeEuclideanWspKernel_apply, vecNormSq, vecDot]
    have hn : ∀ v : Vec d, euclideanNorm v = Ch02.vecNorm v := fun v ↦ by
      rw [← Real.sqrt_sq (Ch02.vecNorm_nonneg v), Ch02.vecNorm_sq_eq_vecNormSq]
      rfl
    have hv : 0 < Ch02.vecNorm (x - y) := by
      refine (Ch02.vecNorm_nonneg _).lt_of_ne fun h ↦ hxy (sub_eq_zero.1 ?_)
      have h0 : vecNormSq (x - y) = 0 := by
        rw [← Ch02.vecNorm_sq_eq_vecNormSq, ← h, sq, mul_zero]
      funext i
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_self_nonneg ((x - y) j)).1 (by simpa only [vecNormSq, vecDot] using h0) i
          (Finset.mem_univ i))
    have hsq : 0 ≤ vecNormSq (g x - g y) := vecNormSq_nonneg _
    rw [← ofReal_norm, norm_cubeEuclideanWspKernel, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _) (euclideanNorm_nonneg _))
      (by norm_num), ENNReal.ofReal_rpow_of_pos hv, ← ENNReal.ofReal_mul hsq]
    congr 1
    rw [hp, euclideanDist, hn, hn, Real.mul_rpow (Real.rpow_nonneg (Ch02.vecNorm_nonneg _) _)
      (Ch02.vecNorm_nonneg _), ← Real.rpow_mul (Ch02.vecNorm_nonneg _), Real.rpow_two,
      Ch02.vecNorm_sq_eq_vecNormSq, mul_comm]
    congr 2
    ring
  have hpne : FiniteLpExponent.two.exponent ≠ 0 := by
    change (2 : ℝ≥0∞) ≠ 0
    norm_num
  rw [cubeEuclideanWspESeminorm_eq_lintegral Q s _ g hk, hp, fracSeminorm,
    Gagliardo.gagliardoCubeMeasure, lintegral_prod _ (hk.enorm.pow_const _),
    normalizedCubeMeasure_eq_smul_openCubeSet, lintegral_smul_measure, smul_eq_mul]
  simp only [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet, hpt]

private theorem wspFullENorm_eq {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g)
    (hfin : fracSeminorm s.1 (openCubeSet Q) g ≠ ∞) :
    cubeEuclideanWspFullENorm Q s FiniteLpExponent.two g =
      ENNReal.ofReal (Real.sqrt (((3 : ℝ) ^ (-(s.1 * Q.scale)) *
          Real.sqrt (volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (g y))) ^ 2 +
        (fracSeminorm s.1 (openCubeSet Q) g).toReal ^ 2)) := by
  set L := Real.sqrt (volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (g y)) with hL
  set H := (fracSeminorm s.1 (openCubeSet Q) g).toReal with hH
  have hp : (FiniteLpExponent.two.exponent).toReal = 2 := by
    change (2 : ℝ≥0∞).toReal = 2
    exact ENNReal.toReal_ofNat 2
  have hmem := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg
  have hnorm : ∀ y, euclideanNorm (g y) = ‖HilbertVec.ofVec (g y)‖ := fun y ↦
    euclideanNorm_eq_norm_ofVec _
  have hsq : ∀ y, ‖HilbertVec.ofVec (g y)‖ ^ 2 = vecNormSq (g y) := fun y ↦ by
    rw [← hnorm, euclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  have hL2 : (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm
      FiniteLpExponent.two.exponent g = ENNReal.ofReal L := by
    change eLpNorm (fun y ↦ euclideanNorm (g y)) 2
      (cubeBoundedMeasurableDomain Q).normalizedVolume = _
    rw [cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
    simp only [hnorm]
    rw [eLpNorm_norm _ hmem.aestronglyMeasurable,
      hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, hL,
      ← integral_normalizedCubeMeasure_eq_volumeAverage, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hsq, one_div]
  have hsemi : cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g = ENNReal.ofReal H := by
    rw [wspESeminorm_eq_fracSeminorm s hg, hH, ENNReal.ofReal_toReal hfin]
  have hweight : cubeEuclideanWspScalePowerWeight Q s FiniteLpExponent.two =
      ENNReal.ofReal (((3 : ℝ) ^ (-(s.1 * Q.scale))) ^ 2) := by
    have h3 : 0 < cubeScaleFactor Q := by
      simpa [cubeScaleFactor] using zpow_pos (show (0 : ℝ) < 3 by norm_num) Q.scale
    rw [cubeEuclideanWspScalePowerWeight, hp, ENNReal.ofReal_rpow_of_pos h3]
    congr 1
    rw [cubeScaleFactor, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_two,
      ← Real.rpow_mul three_pos.le]
    congr 1
    ring
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  rw [cubeEuclideanWspFullENorm, hp, hL2, hsemi, hweight, ENNReal.rpow_two, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow hL0, ← ENNReal.ofReal_pow hH0, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num),
    Real.sqrt_eq_rpow]
  norm_num

/-- A smooth test field of norm at most one has `fracFullNorm` at most two. -/
theorem fracFullNorm_le_two_of_unit {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g)
    (h1 : cubeEuclideanWspFullENorm Q s FiniteLpExponent.two g ≤ 1) :
    fracSeminorm s.1 (openCubeSet Q) g ≠ ∞ ∧
      fracFullNorm s.1 Q.scale (openCubeSet Q) g ≤ 2 := by
  have hfin : fracSeminorm s.1 (openCubeSet Q) g ≠ ∞ := by
    rw [← wspESeminorm_eq_fracSeminorm s hg]
    intro htop
    have h2 : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
    have hp : (FiniteLpExponent.two.exponent).toReal = 2 := h2
    rw [cubeEuclideanWspFullENorm, htop, hp, ENNReal.top_rpow_of_pos two_pos, add_top,
      ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact ENNReal.one_ne_top (top_le_iff.1 h1)
  refine ⟨hfin, ?_⟩
  rw [wspFullENorm_eq s hg hfin, ENNReal.ofReal_le_one, Real.sqrt_le_one] at h1
  have ha : 0 ≤ (3 : ℝ) ^ (-(s.1 * Q.scale)) *
      Real.sqrt (volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (g y)) :=
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hb : 0 ≤ (fracSeminorm s.1 (openCubeSet Q) g).toReal := ENNReal.toReal_nonneg
  unfold fracFullNorm
  set A := (3 : ℝ) ^ (-(s.1 * Q.scale)) *
    Real.sqrt (volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (g y))
  set B := (fracSeminorm s.1 (openCubeSet Q) g).toReal
  nlinarith only [h1, ha, hb, sq_nonneg (A - 1), sq_nonneg (B - 1)]

private theorem wspFullENorm_le_fracFullNorm {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g)
    (hfin : fracSeminorm s.1 (openCubeSet Q) g ≠ ∞) :
    cubeEuclideanWspFullENorm Q s FiniteLpExponent.two g ≤
      ENNReal.ofReal (fracFullNorm s.1 Q.scale (openCubeSet Q) g) := by
  rw [wspFullENorm_eq s hg hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha : 0 ≤ (3 : ℝ) ^ (-(s.1 * Q.scale)) *
      Real.sqrt (volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (g y)) :=
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hb : 0 ≤ (fracSeminorm s.1 (openCubeSet Q) g).toReal := ENNReal.toReal_nonneg
  unfold fracFullNorm
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  nlinarith

/-- `|⨍_Q F·ψ| ≤ ‖F‖_{W̲^{-s,2}(Q)} ‖ψ‖_{W̲^{s,2}(Q)}`. -/
theorem ofReal_abs_average_le_dualENorm {Q : TriadicCube d} (s : FractionalOrder)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) {g : Vec d → Vec d}
    (hg : MemVectorL2 (openCubeSet Q) g) (hfin : fracSeminorm s.1 (openCubeSet Q) g ≠ ∞) :
    ENNReal.ofReal |volumeAverage (openCubeSet Q) fun y ↦ vecDot (F.toField y) (g y)| ≤
      cubeEuclideanNegativeWspSmoothDualENorm Q s FiniteLpExponent.two F *
        ENNReal.ofReal (fracFullNorm s.1 Q.scale (openCubeSet Q) g) := by
  have hW : MemCubeEuclideanWsp Q s FiniteLpExponent.two g :=
    memCubeEuclideanWsp_iff.2 ⟨kernel_aestronglyMeasurable s hg, by
      rw [wspESeminorm_eq_fracSeminorm s hg]
      exact hfin.lt_top⟩
  let G : CubeEuclideanWspL2Field Q s FiniteLpExponent.two.conjugate :=
    { toField := g
      euclideanMemLp := by
        rw [FiniteLpExponent.conjugate_two]
        exact ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg
      euclideanMemWsp := by
        rw [FiniteLpExponent.conjugate_two]
        exact hW
      euclideanMemL2 := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg }
  have h := ennreal_ofReal_abs_cubeEuclideanNormalizedFieldPairing_le
    (p := FiniteLpExponent.two) F G
  rw [cubeEuclideanNormalizedFieldPairing, integral_normalizedCubeMeasure_eq_volumeAverage] at h
  have e : cubeEuclideanWspFullENorm Q s FiniteLpExponent.two.conjugate g =
      cubeEuclideanWspFullENorm Q s FiniteLpExponent.two g :=
    congrArg (fun q ↦ cubeEuclideanWspFullENorm Q s q g) FiniteLpExponent.conjugate_two
  exact h.trans (mul_le_mul_right (e.trans_le (wspFullENorm_le_fracFullNorm s hg hfin)) _)

end AnomalousScaling
