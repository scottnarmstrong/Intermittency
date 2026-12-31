module

public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.Geometry.ConvexDomain
import Mathlib.Analysis.MeanInequalities

/-! # Exact localization of the mixed fractional forcing norm.

The translated subcubes are indexed by the descendants of the origin cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem frac_descendants_average_le (Q : TriadicCube d) (j : ℕ)
    (f g : TriadicCube d → ℝ≥0∞) (h : ∀ R ∈ descendantsAtDepth Q j, f R ≤ g R) :
    descendantsENNAverage Q j f ≤ descendantsENNAverage Q j g := by
  unfold descendantsENNAverage
  exact mul_le_mul' le_rfl (Finset.sum_le_sum h)

private theorem frac_descendants_average_mul (Q : TriadicCube d) (j : ℕ) (a : ℝ≥0∞)
    (f : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ a * f R) = a * descendantsENNAverage Q j f := by
  rw [descendantsENNAverage, descendantsENNAverage, ← Finset.mul_sum]
  ac_rfl

private theorem frac_descendants_minkowski (Q : TriadicCube d) (j : ℕ)
    (a b : TriadicCube d → ℝ≥0∞) :
    (descendantsENNAverage Q j (fun R ↦ (a R + b R) ^ 2)) ^ (1 / 2 : ℝ) ≤
      (descendantsENNAverage Q j (fun R ↦ a R ^ 2)) ^ (1 / 2 : ℝ) +
      (descendantsENNAverage Q j (fun R ↦ b R ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold descendantsENNAverage
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  simpa only [ENNReal.rpow_two] using
    (ENNReal.Lp_add_le (descendantsAtDepth Q j) a b (p := 2) (by norm_num))

private theorem frac_normalized_lintegral_translate (x : Vec d) (Q : TriadicCube d)
    (f : Vec d → ℝ≥0∞) :
    (volume (translateSet x (openCubeSet Q)))⁻¹ *
      (∫⁻ y in translateSet x (openCubeSet Q), f y) =
      ∫⁻ y, f (y + x) ∂normalizedCubeMeasure Q := by
  rw [volume_translateSet_eq, normalizedCubeMeasure, lintegral_smul_measure,
    cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have he := (measurePreserving_addRight_restrict_translateSet x (openCubeSet Q)).lintegral_comp_emb
    (Homeomorph.addRight x).measurableEmbedding f
  rw [he]
  congr 1
  rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal,
    ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]

private theorem frac_descendants_normalized_lintegral (x : Vec d) (Q : TriadicCube d) (j : ℕ)
    (f : Vec d → ℝ≥0∞) :
    descendantsENNAverage Q j (fun R ↦ (volume (translateSet x (openCubeSet R)))⁻¹ *
      ∫⁻ y in translateSet x (openCubeSet R), f y) =
      (volume (translateSet x (openCubeSet Q)))⁻¹ * ∫⁻ y in translateSet x (openCubeSet Q), f y := by
  simp_rw [frac_normalized_lintegral_translate]
  exact descendantsENNAverage_lintegral_normalizedCubeMeasure_eq Q j _

private theorem frac_normalized_l2_sq (U : Set (Vec d)) (g : Vec d → Vec d)
    (hg : MemVectorL2 U g) (h0 : volume U ≠ 0) (ht : volume U ≠ ∞) :
    ENNReal.ofReal (normalizedL2On U (fun y ↦ euclideanNorm (g y))) ^ 2 =
      (volume U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g y)) := by
  have hI : IntegrableOn (fun y ↦ vecNormSq (g y)) U := integrableOn_vecDot_of_memVectorL2 hg hg
  have hnonneg : 0 ≤ ∫ y in U, vecNormSq (g y) := integral_nonneg fun y ↦ vecNormSq_nonneg (g y)
  unfold normalizedL2On volumeAverage
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  simp_rw [euclideanNorm_sq]
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hnonneg),
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg), ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun y ↦ vecNormSq_nonneg (g y))]
  congr 1
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]

private theorem frac_l2_center_le (U : Set (Vec d)) (g : Vec d → Vec d)
    [IsFiniteMeasure (volumeMeasureOn U)] (hvol : (volume U).toReal ≠ 0)
    (hg : MemVectorL2 U g) :
    normalizedL2On U (fun y ↦ euclideanNorm (g y - volumeAverageVec U g)) ≤
      normalizedL2On U (fun y ↦ euclideanNorm (g y)) := by
  let m := volumeAverageVec U g
  have hm := memVectorL2_const (U := U) m
  have hI : IntegrableOn (fun y ↦ vecNormSq (g y)) U := integrableOn_vecDot_of_memVectorL2 hg hg
  have hJ : IntegrableOn (fun y ↦ vecDot (g y) m) U := integrableOn_vecDot_of_memVectorL2 hg hm
  have hJ2 : IntegrableOn (fun y ↦ 2 * vecDot (g y) m) U := hJ.const_mul 2
  have hcoord (i : Fin d) : IntegrableOn (fun y ↦ g y i) U :=
    (memScalarL2_coord_of_memVectorL2 hg i).integrable (by norm_num)
  have hdot : volumeAverage U (fun y ↦ vecDot (g y) m) = vecNormSq m :=
    volumeAverage_vecDot_right g m hcoord
  have he : (fun y ↦ vecNormSq (g y - m)) =
      (fun y ↦ vecNormSq (g y)) - (fun y ↦ 2 * vecDot (g y) m) + (fun _ ↦ vecNormSq m) := by
    funext y
    change vecNormSq (g y - m) = vecNormSq (g y) - 2 * vecDot (g y) m + vecNormSq m
    simp only [vecNormSq, sub_eq_add_neg, vecDot_add_left,
      vecDot_add_right, vecDot_neg_left, vecDot_neg_right, vecDot_comm m (g y)]
    ring
  unfold normalizedL2On
  simp_rw [euclideanNorm_sq]
  apply Real.sqrt_le_sqrt
  change volumeAverage U (fun y ↦ vecNormSq (g y - m)) ≤ _
  rw [he, volumeAverage_add (hI.sub hJ2) (integrable_const _), volumeAverage_sub hI hJ2]
  have hmul : volumeAverage U (fun y ↦ 2 * vecDot (g y) m) = 2 * vecNormSq m := by
    rw [← hdot]
    exact volumeAverage_smul _ _ _
  rw [hmul, volumeAverage_const hvol]
  linarith only [vecNormSq_nonneg m]

private theorem frac_descendants_seminorm_sq_le (x : Vec d) (Q : TriadicCube d) (j : ℕ)
    (g : Vec d → Vec d) :
    descendantsENNAverage Q j (fun R ↦ fracSeminorm (1 / 4) (translateSet x (openCubeSet R)) g ^ 2) ≤
      fracSeminorm (1 / 4) (translateSet x (openCubeSet Q)) g ^ 2 := by
  let U := translateSet x (openCubeSet Q)
  let K : Vec d → Vec d → ℝ≥0∞ := fun y z ↦ ENNReal.ofReal (vecNormSq (g y - g z)) *
    ENNReal.ofReal (euclideanDist y z) ^ (-((d : ℝ) + 2 * (1 / 4)))
  have hpow (V : Set (Vec d)) : fracSeminorm (1 / 4) V g ^ 2 =
      (volume V)⁻¹ * ∫⁻ y in V, ∫⁻ z in V, K y z := by
    rw [fracSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [K]
  simp_rw [hpow]
  rw [← frac_descendants_normalized_lintegral x Q j (fun y ↦ ∫⁻ z in U, K y z)]
  apply frac_descendants_average_le
  intro R hR
  refine mul_le_mul' le_rfl (lintegral_mono fun y ↦ ?_)
  apply lintegral_mono_set
  intro z hz
  exact ⟨_, openCubeSet_subset_of_mem_descendantsAtDepth hR hz.choose_spec.1, hz.choose_spec.2⟩

/-- Equation (3.48). The square mean of the restricted, centred mixed forcing norms is bounded by
the parent norm. -/
theorem fracFullNorm_restriction (x : Vec d) (n c l : ℤ) (_hc : c ≤ n) (_hl : l ≤ n)
    (g : Vec d → Vec d) (hg : MemVectorL2 (cube x n) g) (_hmean : volumeAverageVec (cube x n) g = 0) :
    (descendantsENNAverage (originCube d n) (n - l).toNat (fun R ↦
      fracFullNorm (min c l) (translateSet x (openCubeSet R))
        (fun y ↦ g y - volumeAverageVec (translateSet x (openCubeSet R)) g) ^ 2)) ^ (1 / 2 : ℝ) ≤
      fracFullNorm c (cube x n) g := by
  let Q := originCube d n
  let j := (n - l).toNat
  let U (R : TriadicCube d) := translateSet x (openCubeSet R)
  have hQ : cube x n = U Q := Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet x n
  have hsub (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) : U R ⊆ U Q := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y, openCubeSet_subset_of_mem_descendantsAtDepth hR hy, rfl⟩
  let a (R : TriadicCube d) := ENNReal.ofReal (normalizedL2On (U R)
    (fun y ↦ euclideanNorm (g y)))
  let b (R : TriadicCube d) := ENNReal.ofReal ((3 : ℝ) ^ ((c : ℝ) / 4)) *
    fracSeminorm (1 / 4) (U R) g
  have hm (R : TriadicCube d) : (volume (U R)).toReal ≠ 0 := by
    dsimp [U]
    rw [volume_translateSet_eq, volume_openCubeSet_toReal]
    exact (cubeVolume_pos R).ne'
  have htop (R : TriadicCube d) : volume (U R) ≠ ∞ := by
    dsimp [U]
    rw [volume_translateSet_eq]
    exact (volume_openCubeSet_lt_top R).ne
  have hzero (R : TriadicCube d) : volume (U R) ≠ 0 := (ENNReal.toReal_ne_zero.1 (hm R)).1
  have hgR (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) : MemVectorL2 (U R) g := by
    rw [hQ] at hg
    exact hg.mono_measure (Measure.restrict_mono_set _ (hsub R hR))
  have hlocal (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      fracFullNorm (min c l) (U R) (fun y ↦ g y - volumeAverageVec (U R) g) ≤ a R + b R := by
    have : IsFiniteMeasure (volumeMeasureOn (U R)) := isFiniteMeasure_restrict.2 (htop R)
    rw [fracFullNorm, fracSeminorm_sub_const]
    refine add_le_add (ENNReal.ofReal_le_ofReal (frac_l2_center_le (U R) g (hm R) (hgR R hR))) ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)) le_rfl
    have hh : ((min c l : ℤ) : ℝ) ≤ c := by exact_mod_cast min_le_left c l
    linarith
  have hL : descendantsENNAverage Q j (fun R ↦ a R ^ 2) = a Q ^ 2 := by
    unfold a
    calc
      _ = descendantsENNAverage Q j (fun R ↦ (volume (U R))⁻¹ *
          ∫⁻ y in U R, ENNReal.ofReal (vecNormSq (g y))) := by
        unfold descendantsENNAverage
        congr 1
        exact Finset.sum_congr rfl fun R hR ↦ frac_normalized_l2_sq _ _ (hgR R hR) (hzero R) (htop R)
      _ = _ := by
        rw [frac_descendants_normalized_lintegral, frac_normalized_l2_sq _ _ (hQ ▸ hg) (hzero Q) (htop Q)]
  have hS : descendantsENNAverage Q j (fun R ↦ b R ^ 2) ≤ b Q ^ 2 := by
    unfold b
    simp_rw [mul_pow]
    rw [frac_descendants_average_mul]
    exact mul_le_mul' le_rfl (frac_descendants_seminorm_sq_le x Q j g)
  rw [hQ, fracFullNorm]
  change _ ≤ a Q + b Q
  refine (ENNReal.rpow_le_rpow (frac_descendants_average_le Q j _ _ fun R hR ↦
    pow_le_pow_left' (hlocal R hR) 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  refine (frac_descendants_minkowski Q j a b).trans ?_
  rw [hL]
  have hroot (r : ℝ≥0∞) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hroot]
  exact add_le_add le_rfl ((ENNReal.rpow_le_rpow hS (by norm_num)).trans_eq (hroot _))

end AZCondensed.Prelim
