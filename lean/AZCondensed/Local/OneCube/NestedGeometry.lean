module

public import AZCondensed.Frozen.Defs.rotCube
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Homogenization.Sobolev.H1.Definitions
import AZCondensed.Model.Basic.Domains
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import Algsuperdiff.Section4.Provider.ExcessDecay.QuasiMonotone
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Volume and interior inclusions for differently oriented nested cubes -/

public section

open MeasureTheory Homogenization Metric
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

theorem rotCube_volume_toReal (R : Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) (j : ℤ) :
    (volume (rotCube R.1 z j)).toReal = ((3 : ℝ) ^ j) ^ d := by
  let e := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have he : MeasurableEmbedding (matVecMul R.1) := e.toHomeomorph.measurableEmbedding
  unfold rotCube
  rw [← (Model.measurePreserving_rotation R.2).measure_preimage_emb he, he.injective.preimage_image,
    Prelim.volume_cube_toReal]

theorem rotCube_centre_mem (R : Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) (j : ℤ) :
    matVecMul R.1 z ∈ rotCube R.1 z j :=
  ⟨z, Prelim.mem_cube_iff_coord.2 (fun i ↦ by rw [sub_self, abs_zero]; positivity), rfl⟩

private theorem rotation_preserves_vecNorm (R : Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    Book.Ch02.vecNorm (matVecMul R.1 v) = Book.Ch02.vecNorm v := by
  apply (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) (Book.Ch02.vecNorm_nonneg _)).mp
  simp only [Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq, Model.rotation_vecDot R.2]

theorem rotCube_subset_wider_cube (R : Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d)
    (j k : ℤ) (hk : Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ k) :
    rotCube R.1 z j ⊆ cube (matVecMul R.1 z) (j+k) := by
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x - z‖ < (3 : ℝ) ^ j / 2 := by
    refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
    have h := Prelim.mem_cube_iff_coord.1 hx i
    change |x i - z i| < _
    linarith only [h]
  have hT : (3 : ℝ) ^ j * (3 : ℝ) ^ k = (3 : ℝ) ^ (j+k) :=
    (zpow_add₀ three_pos.ne' _ _).symm
  have hdist : ‖matVecMul R.1 x - matVecMul R.1 z‖ < (3 : ℝ) ^ (j+k) / 2 := by
    change ‖R.1.mulVec x - R.1.mulVec z‖ < _
    rw [← Matrix.mulVec_sub]
    change ‖matVecMul R.1 (x-z)‖ < _
    refine (norm_le_vecNorm _).trans_lt ?_
    rw [rotation_preserves_vecNorm]
    refine (vecNorm_le_sqrt_dim_mul_norm (x-z)).trans_lt ?_
    calc
      _ ≤ (3 : ℝ) ^ k * ‖x-z‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ < (3 : ℝ) ^ k * ((3 : ℝ) ^ j / 2) := mul_lt_mul_of_pos_left hnorm (by positivity)
      _ = _ := by rw [← mul_div_assoc, mul_comm ((3 : ℝ) ^ k), hT]
  apply Prelim.mem_cube_iff_coord.2
  intro i
  have h := (norm_le_pi_norm (matVecMul R.1 x - matVecMul R.1 z) i).trans_lt hdist
  change |matVecMul R.1 x i - matVecMul R.1 z i| < _ at h
  linarith only [h]

theorem cube_subset_of_euclidean_boundary_gap {U : Set (Vec d)} (hU : IsOpen U)
    {x : Vec d} (hx : x ∈ U) (j k : ℤ) (hk : Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ (k-2))
    (hgap : ∀ y ∈ frontier U, (3 : ℝ) ^ (j+k-2) ≤ Book.Ch02.vecNorm (x-y)) :
    cube x j ⊆ U := by
  let r : ℝ := (3 : ℝ) ^ (j+k-2)
  have hr : 0 < r := by positivity
  have hnorm (v : Vec d) :
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm v = Book.Ch02.vecNorm v := by
    apply (sq_eq_sq₀ (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm_nonneg _)
      (Book.Ch02.vecNorm_nonneg _)).mp
    rw [sq_euclideanNorm, Book.Ch02.vecNorm_sq_eq_vecNormSq]
  have hball : euclideanBall x r ⊆ U := by
    refine (convex_euclideanBall x r).isPreconnected.subset_of_closure_inter_subset hU
      ⟨x, ?_, hx⟩ ?_
    · rw [mem_euclideanBall_iff_euclideanNorm_lt hr.le, sub_self]
      simpa [hnorm, Book.Ch02.vecNorm] using hr
    · intro y hy
      by_contra hnot
      have hyf : y ∈ frontier U := ⟨hy.1, by rwa [hU.interior_eq]⟩
      have hyb := (mem_euclideanBall_iff_euclideanNorm_lt hr.le).1 hy.2
      have hsym : Book.Ch02.vecNorm (x-y) = Book.Ch02.vecNorm (y-x) := by
        change ‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin d))‖ = _
        rw [← norm_neg (WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin d))]
        congr 1
        rw [← WithLp.toLp_neg, neg_sub]
      exact (not_lt_of_ge ((hgap y hyf).trans_eq hsym)) (by simpa only [hnorm] using hyb)
  intro y hy
  apply hball
  rw [mem_euclideanBall_iff_euclideanNorm_lt hr.le, hnorm]
  have hy' : ‖y-x‖ < (3 : ℝ) ^ j / 2 := by
    refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
    have h := Prelim.mem_cube_iff_coord.1 hy i
    change |y i - x i| < _
    linarith only [h]
  have hh : (3 : ℝ) ^ (j+k-2) = (3 : ℝ) ^ j * (3 : ℝ) ^ (k-2) := by
    rw [show j+k-2 = j+(k-2) by ring, zpow_add₀ three_pos.ne']
  change _ < (3 : ℝ) ^ (j+k-2)
  rw [hh]
  refine (vecNorm_le_sqrt_dim_mul_norm _).trans_lt ?_
  calc
    _ ≤ (3 : ℝ) ^ (k-2) * ‖y-x‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ < (3 : ℝ) ^ (k-2) * (3 : ℝ) ^ j := by
      exact mul_lt_mul_of_pos_left (hy'.trans_le (half_le_self (by positivity)))
        (by positivity)
    _ = _ := mul_comm _ _

theorem cube_scaled_restriction {S U : Set (Vec d)} {i j : ℤ}
    (hvolS : (volume S).toReal = ((3 : ℝ) ^ i) ^ d) (hvolU : (volume U).toReal = ((3 : ℝ) ^ j) ^ d)
    (hsub : S ⊆ U) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {u : Vec d → ℝ} (hu : MemL2On U u) :
    let K := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((j - i : ℤ) : ℝ))
    ((3 : ℝ) ^ (-i) * normalizedL2On S u ≤ K * ((3 : ℝ) ^ (-j) * normalizedL2On U u)) ∧
    (oscillationScaled i S u ≤ K * oscillationScaled j U u) ∧
    (affineExcessScaled i S u ≤ K * affineExcessScaled j U u) := by
  have hS : 0 < (volume S).toReal := by rw [hvolS]; positivity
  have hU : 0 < (volume U).toReal := by rw [hvolU]; positivity
  have hSfin : volume S ≠ ∞ := (ENNReal.toReal_pos_iff.1 hS).2.ne
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.1 hU).2.ne
  have hratio : Real.sqrt ((volume U).toReal / (volume S).toReal) =
      (3 : ℝ) ^ ((d : ℝ) * ((j-i : ℤ) : ℝ) / 2) := by
    rw [hvolS, hvolU, ← div_pow, ← zpow_sub₀ three_pos.ne', Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le]
    congr 1
    ring
  intro K
  have hscale {A B : ℝ} (h : A ≤ Real.sqrt ((volume U).toReal / (volume S).toReal) * B) :
      (3 : ℝ) ^ (-i) * A ≤ K * ((3 : ℝ) ^ (-j) * B) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [hratio, ← mul_assoc, ← mul_assoc]
    congr 1
    dsimp [K]
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  refine ⟨hscale (normalizedL2On_le_of_subset hsub hU hS hu.integrable_sq), ?_, ?_⟩
  · have hs : MemL2On S u := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
    apply hscale
    refine (normalizedL2On_sub_average_le_sub_const (ENNReal.toReal_pos_iff.1 hS).1
      hSfin (hs.integrable one_le_two) hs.integrable_sq (volumeAverage U u)).trans ?_
    exact normalizedL2On_le_of_subset hsub hU hS (hu.sub (memLp_const _)).integrable_sq
  · apply hscale
    apply affineExcessRaw_le_of_subset hsub hU hS
    intro c p
    have hc := continuous_affineEval c p
    have hcompact : IsCompact (closure U) := Metric.isCompact_iff_isClosed_bounded.2
      ⟨isClosed_closure, hUb.closure⟩
    obtain ⟨N, hN⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
    have haff : MemL2On U (affineEval c p) := by
      refine MemLp.of_bound hc.aestronglyMeasurable N ?_
      filter_upwards [self_mem_ae_restrict hUo.measurableSet] with x hx
      exact hN x (subset_closure hx)
    exact (hu.sub haff).integrable_sq

end AZCondensed.Local.OneCube
