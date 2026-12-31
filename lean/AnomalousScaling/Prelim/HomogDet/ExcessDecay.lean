module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import AnomalousScaling.Prelim.HomogDet.HarmonicApprox
import Homogenization.Book.Ch02.Theorems.HomogenizationError
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseBoundaryClause
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepAssembly
import Algsuperdiff.Section4.Provider.ExcessDecay.ReplacementDatumHarmonic
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderProducer
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative

/-!
# One step of excess decay

AZ Lemma `l.pre.homog`(g) (`05:105`): ABK26 Lemma 4.11, (4.49), in the interior case, for a field
which is uniformly elliptic on `R(x + □_n)`, without the good event and with `s⁻¹ 𝓔_n` in place of
`δ^{1/2}`, if `𝓔_n ≤ C⁻¹ s⁴`. Here `E(u, U)` is `affineExcess U u` and `∇ℓ(u, U)` is the slope of
an affine minimizer (`AnomalousScaling.affineSlope`).
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

private theorem affineEval_comp_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (c : ℝ) (g y : Vec d) :
    affineEval c g (matVecMul R (y + x)) =
      affineEval (c + vecDot g (matVecMul R x)) (matVecMul (matTranspose R) g) y := by
  have hdot : vecDot g (matVecMul R y) = vecDot (matVecMul (matTranspose R) g) y := by
    rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) g (matVecMul R y),
      matVecMul_transpose_matVecMul hR]
  have hadd : matVecMul R (y + x) = matVecMul R y + matVecMul R x := Matrix.mulVec_add _ _ _
  have hsplit : vecDot g (matVecMul R y + matVecMul R x) =
      vecDot g (matVecMul R y) + vecDot g (matVecMul R x) := dotProduct_add _ _ _
  unfold affineEval
  rw [hadd, hsplit, hdot]
  ring

private theorem affineDistOn_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (j : ℤ) (u : Vec d → ℝ) (c : ℝ) (g : Vec d) :
    affineDistOn (openCubeSet (originCube d j)) (fun y ↦ u (matVecMul R (y + x)))
        (c + vecDot g (matVecMul R x)) (matVecMul (matTranspose R) g) =
      affineDistOn (rotCube R x j) u c g := by
  have hpre := preimage_rigid_rotCube hR x 0 j
  rw [add_zero, cube_zero_eq] at hpre
  have h := volumeAverage_comp_rigid hR x (rotCube R x j) fun z ↦ (u z - affineEval c g z) ^ 2
  rw [hpre] at h
  unfold affineDistOn normalizedL2On
  rw [← h]
  refine congrArg Real.sqrt (congrArg (volumeAverage _) (funext fun y ↦ ?_))
  simp only [affineEval_comp_rigid hR]

/-- The excess is invariant under the pullback. -/
private theorem affineExcessRaw_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (j : ℤ) (u : Vec d → ℝ) :
    affineExcessRaw (openCubeSet (originCube d j)) (fun y ↦ u (matVecMul R (y + x))) =
      affineExcessRaw (rotCube R x j) u := by
  refine congrArg sInf (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨c, g⟩, rfl⟩
    refine ⟨(c - vecDot (matVecMul R g) (matVecMul R x), matVecMul R g), ?_⟩
    have h := affineDistOn_rigid hR x j u
      (c - vecDot (matVecMul R g) (matVecMul R x)) (matVecMul R g)
    rw [sub_add_cancel, matVecMul_transpose_matVecMul hR] at h
    exact h.symm
  · rintro _ ⟨⟨c, g⟩, rfl⟩
    exact ⟨(c + vecDot g (matVecMul R x), matVecMul (matTranspose R) g),
      affineDistOn_rigid hR x j u c g⟩

private theorem affineExcess_rigid (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (j : ℤ) (u : Vec d → ℝ) :
    affineExcess (openCubeSet (originCube d j)) (fun y ↦ u (matVecMul R (y + x))) =
      affineExcess (rotCube R x j) u := by
  unfold affineExcess
  rw [affineExcessRaw_rigid hR, ← cube_zero_eq, volume_cube_eq_rotCube hR x 0, add_zero]

private theorem truncatedWindow_zero_eq {j m : ℤ} (hjm : j ≤ m) :
    truncatedWindow (0 : Vec d) m j = openCubeSet (originCube d j) := by
  have h : openCubeSet (originCube d j) ⊆ openCubeSet (originCube d m) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j = m - k := ⟨(m - j).toNat, by lia⟩
    have hkm : m - (k : ℤ) ≤ (originCube d m).scale := by
      change m - (k : ℤ) ≤ m
      lia
    refine openCubeSet_subset_of_mem_descendantsAtScale hkm ?_ |>.trans_eq' (by rw [hk])
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d m) hkm,
      show ((originCube d m).scale - (m - (k : ℤ))).toNat = k by
        change (m - (m - (k : ℤ))).toNat = k
        lia]
    exact Algsuperdiff.Section3.Provider.ErrorComparison.originCube_mem_descendantsAtDepth d m k
  unfold truncatedWindow
  simp only [zero_add, Set.image_id']
  exact Set.inter_eq_left.2 h

/-- `3^{-n} ‖u - c‖_{L̲²(□_n)} ≤ E(u, □_n) + d |∇ℓ|` for an affine competitor `ℓ = c + ξ·y`. -/
private theorem scaled_sub_const_le [NeZero d] (n : ℤ) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (openCubeSet (originCube d n)))) (c : ℝ) (ξ : Vec d) :
    (3 : ℝ) ^ (-n) * normalizedL2On (openCubeSet (originCube d n)) (fun y ↦ u y - c) ≤
      (3 : ℝ) ^ (-n) * affineDistOn (openCubeSet (originCube d n)) u c ξ +
        d * slopeMagnitude ξ := by
  set Q := originCube d n with hQ
  have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) :=
    isFiniteMeasure_restrict.2 (volume_openCubeSet_lt_top Q).ne
  have h3n : 0 < (3 : ℝ) ^ n := zpow_pos three_pos _
  set B : ℝ := slopeMagnitude ξ * (d * (3 : ℝ) ^ n) with hB
  have hB0 : 0 ≤ B := mul_nonneg (slopeMagnitude_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) h3n.le)
  have hbound : ∀ y ∈ openCubeSet Q, |vecDot ξ y| ≤ B := fun y hy ↦ by
    have hcoord : ∀ i, |y i| ≤ (3 : ℝ) ^ n := fun i ↦ by
      have h := (mem_openCubeSet_originCube_iff.1 hy) i
      rw [abs_le]
      constructor <;> linarith [h.1, h.2, h3n]
    have hξ : ∀ i, |ξ i| ≤ slopeMagnitude ξ := fun i ↦ by
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun i ↦ ξ i * ξ i) (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (abs_mul _ _).trans_le
      (mul_le_mul (hξ i) (hcoord i) (abs_nonneg _) (slopeMagnitude_nonneg _))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
    ring
  have hlin : MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict (openCubeSet Q)) := by
    refine MemLp.of_bound ?_ B ((ae_restrict_mem (measurableSet_openCubeSet Q)).mono hbound)
    unfold vecDot
    exact (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).const_mul _).aestronglyMeasurable
  have haff : MemLp (fun y ↦ u y - affineEval c ξ y) 2 (volume.restrict (openCubeSet Q)) := by
    have h : (fun y ↦ u y - affineEval c ξ y) = fun y ↦ (u y - c) - vecDot ξ y :=
      funext fun y ↦ by rw [affineEval]; ring
    rw [h]
    exact (hu.sub (memLp_const c)).sub hlin
  have htri : normalizedL2On (openCubeSet Q) (fun y ↦ u y - c) ≤
      affineDistOn (openCubeSet Q) u c ξ + B := by
    have hsplit : (fun y ↦ u y - c) =
        fun y ↦ (u y - affineEval c ξ y) - (-vecDot ξ y) := funext fun y ↦ by
      rw [affineEval]; ring
    have hneg : MemLp (fun y ↦ -vecDot ξ y) 2 (volume.restrict (openCubeSet Q)) := hlin.neg
    have hsum : MemLp (fun y ↦ (u y - affineEval c ξ y) - (-vecDot ξ y)) 2
        (volume.restrict (openCubeSet Q)) := haff.sub hneg
    have h1 : cubeLpNorm Q 2 (fun y ↦ -vecDot ξ y) ≤ B := by
      have h2 : cubeLpNorm Q 2 (fun y ↦ -vecDot ξ y) =
          normalizedL2On (openCubeSet Q) (fun y ↦ -vecDot ξ y) :=
        (normalizedL2On_openCubeSet_eq_cubeLpNorm Q hneg).symm
      rw [h2, normalizedL2On, Real.sqrt_le_left hB0]
      have hvol : 0 < (volume (openCubeSet Q)).toReal := by
        rw [volume_openCubeSet_toReal]
        exact cubeVolume_pos Q
      unfold volumeAverage
      rw [inv_mul_le_iff₀ hvol]
      have hint := hneg.integrable_sq
      refine (setIntegral_mono_on hint (integrableOn_const (volume_openCubeSet_lt_top Q).ne)
        (measurableSet_openCubeSet Q) fun y hy ↦ ?_).trans_eq
        (setIntegral_const (B ^ 2))
      rw [neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound y hy) 2
    have huc : MemLp (fun y ↦ u y - c) 2 (volume.restrict (openCubeSet Q)) :=
      hu.sub (memLp_const c)
    rw [affineDistOn, normalizedL2On_openCubeSet_eq_cubeLpNorm Q huc,
      normalizedL2On_openCubeSet_eq_cubeLpNorm Q haff, hsplit]
    refine (cubeLpNorm_two_sub_le Q (g := fun y ↦ u y - affineEval c ξ y)
      (h := fun y ↦ -vecDot ξ y) (fun _ ↦ rfl) (memLp_scalar_normalizedCubeMeasure haff)
      (memLp_scalar_normalizedCubeMeasure hneg)).trans (add_le_add le_rfl h1)
  refine (mul_le_mul_of_nonneg_left htri (zpow_nonneg three_pos.le _)).trans_eq ?_
  rw [mul_add, hB, zpow_neg]
  field_simp

/-- ABK26 Lemma 4.11, (4.49), in the interior case, on `R(x + □_n)`: one step of excess decay for
every uniformly elliptic field with `𝓔_n = 𝓔_{s/8,∞,2}(R(x+□_n); a, σ) ≤ C⁻¹ s⁴`. -/
theorem exists_excessDecay_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x n) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x n) g → fracSeminorm s (rotCube R x n) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x n), IsDivFormWeakSolutionOn a (rotCube R x n) u g →
        homogError (s / 8) .infinity (.finite 2) R x n a σ ≤ C⁻¹ * s ^ 4 →
      ∀ k : ℕ, 3 ≤ k → ∀ (c : ℝ) (ξ : Vec d), IsAffineMinimizer (rotCube R x n) u.toFun c ξ →
        affineExcess (rotCube R x (n - k)) u.toFun ≤
          C * ((3 : ℝ) ^ (-((k : ℝ) / 2)) +
              (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * s ^ (-4 : ℝ) *
                homogError (s / 8) .infinity (.finite 2) R x n a σ) *
              affineExcess (rotCube R x n) u.toFun +
            C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * s ^ (-7 : ℝ) *
              (homogError (s / 8) .infinity (.finite 2) R x n a σ * slopeMagnitude ξ +
                σ⁻¹ * (3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R x n) g).toReal) := by
  obtain ⟨K, hK, H⟩ := exists_harmonicApprox_rotCube d
  have hd : d ≠ 0 := NeZero.ne d
  set A : ℝ := taylorContractionConst d * schauderWindowConst d * windowRatioConst d 2 with hA
  set T : ℝ := 81 * taylorContractionConst d * schauderWindowConst d + 9 with hT
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (taylorContractionConst_nonneg d)
    (schauderWindowConst_nonneg d)) (windowRatioConst_nonneg d 2)
  have hT9 : 9 ≤ T := le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num)
    (taylorContractionConst_nonneg d)) (schauderWindowConst_nonneg d))
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT9
  refine ⟨1 + A + T * K * (d + 1), by
    have : 0 ≤ T * K * (d + 1) := mul_nonneg (mul_nonneg hT0 hK.le) (by positivity)
    linarith, fun R hR x n a ha σ hσ s hs hs4 g hg hfin u hu hE k hk c ξ hmin ↦ ?_⟩
  set C : ℝ := 1 + A + T * K * (d + 1) with hC
  have hTK : 0 ≤ T * K * (d + 1) := mul_nonneg (mul_nonneg hT0 hK.le) (by positivity)
  have hC1 : 1 ≤ C := by linarith
  have hE' : homogError (s / 8) .infinity (.finite 2) R x n a σ ≤ s ^ 4 :=
    hE.trans (mul_le_of_le_one_left (pow_nonneg hs.le _) (inv_le_one_of_one_le₀ hC1))
  obtain ⟨v, hvharm, hv⟩ := H R hR x n a ha σ hσ s hs hs4 g hg hfin u hu hE'
  have hE0 : 0 ≤ homogError (s / 8) .infinity (.finite 2) R x n a σ := by
    obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
    rw [homogError_eq hF]
    have h := homogenizationErrorOnCube_one_le_two_half F (originCube d n) (σ • (1 : Mat d))
      (s := s / 4) (by linarith)
    rw [show s / 4 / 2 = s / 8 by ring] at h
    exact (Book.Ch02.HomogenizationErrorOnCube_infinity_one_nonneg _ F _
      (by linarith : 0 < s / 4)).trans h
  set E := homogError (s / 8) .infinity (.finite 2) R x n a σ
  set u' : Vec d → ℝ := fun y ↦ u.toFun (matVecMul R (y + x)) with hu'
  have hu'mem : MemLp u' 2 (volume.restrict (openCubeSet (originCube d n))) :=
    (H1Function.rigidPull hR x n u).memL2.ae_eq (.of_forall fun y ↦
      H1Function.rigidPull_toFun hR x n u y)
  -- the classical representative of the harmonic competitor
  obtain ⟨w, hwharm, hwae⟩ :=
    exists_harmonicRepresentative_full (isOpen_openCubeSet (originCube d (n - 2))) hvharm
  have hwmem : MemLp w 2 volume := by
    refine MemLp.ae_eq hwae.symm ?_
    exact (memLp_indicator_iff_restrict (measurableSet_openCubeSet _)).2 v.memL2
  have hwv : w =ᵐ[volume.restrict (openCubeSet (originCube d (n - 2)))] v.toFun := by
    filter_upwards [ae_restrict_of_ae hwae, ae_restrict_mem (measurableSet_openCubeSet
      (originCube d (n - 2)))] with y hy hmem
    rw [hy, Set.indicator_of_mem hmem]
  set m : ℤ := n + 1 with hm
  have hW : ∀ j : ℤ, j ≤ n → truncatedWindow (0 : Vec d) m j = openCubeSet (originCube d j) :=
    fun j hj ↦ truncatedWindow_zero_eq (by lia)
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d m) := by
    refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
    have h3 : 0 < (3 : ℝ) ^ m := zpow_pos three_pos _
    exact ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; linarith⟩
  have hcube : (fun y ↦ (0 : Vec d) + y) '' openCubeSet (originCube d (n - 2)) ⊆
      openCubeSet (originCube d m) := by
    have h := hW (n - 2) (by lia)
    simp only [zero_add, Set.image_id']
    rw [← h]
    exact Set.inter_subset_right
  have hharmclass : HarmonicOnNhd (w ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
      ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' truncatedWindow (0 : Vec d) m (n - 2)) := by
    rw [hW (n - 2) (by lia)]
    exact hwharm
  have hwsub : MemLp w 2 (volume.restrict (truncatedWindow (0 : Vec d) m (n - 2))) :=
    hwmem.restrict _
  obtain ⟨Kh, hKh, hint, hgrad, hhol, hsch⟩ := exists_gradientHolder_interior hd h0
    (by lia : n - 3 ≤ m) hcube hharmclass
    (fun c' g' ↦ integrableOn_sub_affineEval_sq_truncatedWindow (0 : Vec d) hwsub c' g')
  have hstep := excessDecay_oneStep_triangle_of_schauder hd hk h0 (by lia : n - 1 ≤ m)
    (u := u') (v := w) (by rwa [hW n le_rfl]) (hwmem.restrict _) hKh
    (schauderWindowConst_nonneg d) hint hgrad hhol hsch
  rw [hW (n - k) (by lia), hW n le_rfl, hW (n - 2) (by lia), mul_zero, add_zero] at hstep
  rw [affineExcess_rigid hR, affineExcess_rigid hR] at hstep
  have hdist : normalizedL2On (openCubeSet (originCube d (n - 2))) (fun y ↦ u' y - w y) =
      normalizedL2On (openCubeSet (originCube d (n - 2))) (fun y ↦ u' y - v.toFun y) := by
    unfold normalizedL2On volumeAverage
    refine congrArg Real.sqrt (congrArg _ (integral_congr_ae ?_))
    filter_upwards [hwv] with y hy
    rw [hy]
  rw [hdist] at hstep
  -- the harmonic approximation and the slope
  have hslope := scaled_sub_const_le n hu'mem (c + vecDot ξ (matVecMul R x))
    (matVecMul (matTranspose R) ξ)
  have hshift : normalizedL2On (rotCube R x n)
        (fun y ↦ u.toFun y - (c + vecDot ξ (matVecMul R x))) =
      normalizedL2On (openCubeSet (originCube d n))
        (fun y ↦ u' y - (c + vecDot ξ (matVecMul R x))) := by
    have hpre := preimage_rigid_rotCube hR x 0 n
    rw [add_zero, cube_zero_eq] at hpre
    have h := volumeAverage_comp_rigid hR x (rotCube R x n)
      fun z ↦ (u.toFun z - (c + vecDot ξ (matVecMul R x))) ^ 2
    rw [hpre] at h
    unfold normalizedL2On
    rw [← h]
  have happ' := hv (c + vecDot ξ (matVecMul R x))
  rw [hshift] at happ'
  have hdistmin : affineDistOn (openCubeSet (originCube d n)) u'
        (c + vecDot ξ (matVecMul R x)) (matVecMul (matTranspose R) ξ) =
      affineExcessRaw (rotCube R x n) u.toFun := by
    rw [affineDistOn_rigid hR x n u.toFun c ξ]
    exact hmin
  have hslopeR : slopeMagnitude (matVecMul (matTranspose R) ξ) = slopeMagnitude ξ :=
    congrArg Real.sqrt (vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) ξ ξ)
  have hExc : affineExcess (rotCube R x n) u.toFun =
      (3 : ℝ) ^ (-n) * affineExcessRaw (rotCube R x n) u.toFun := by
    rw [← affineExcess_rigid hR, affineExcess_openCubeSet hd, affineExcessScaled,
      affineExcessRaw_rigid hR]
    rfl
  rw [hdistmin, ← hExc, hslopeR] at hslope
  set X := affineExcess (rotCube R x n) u.toFun
  set Xk := affineExcess (rotCube R x (n - k)) u.toFun
  set S := slopeMagnitude ξ
  set G := (fracSeminorm s (rotCube R x n) g).toReal
  set M := (3 : ℝ) ^ (-n) * normalizedL2On (openCubeSet (originCube d n))
    (fun y ↦ u' y - (c + vecDot ξ (matVecMul R x))) with hM
  set D := (3 : ℝ) ^ (-n) * normalizedL2On (openCubeSet (originCube d (n - 2)))
    (fun y ↦ u' y - v.toFun y) with hD
  have hX0 : 0 ≤ X := affineExcess_nonneg _ _
  have hS0 : 0 ≤ S := slopeMagnitude_nonneg _
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  -- the powers of `3` and of `s`
  set P := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num)
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hrem : triangleRemainderConst d (schauderWindowConst d) k ≤ T * P := by
    have h1 : 9 * (3 : ℝ) ^ (k : ℤ) * Real.sqrt (((3 : ℝ) ^ (k : ℤ)) ^ d) = 9 * P := by
      rw [mul_assoc, hP, zpow_natCast, Real.sqrt_eq_rpow, ← pow_mul,
        ← Real.rpow_natCast 3 (k * d), ← Real.rpow_mul three_pos.le, ← Real.rpow_natCast 3 k,
        ← Real.rpow_add three_pos]
      congr 2
      push_cast
      ring
    unfold triangleRemainderConst
    rw [h1, hT, add_mul]
    exact add_le_add (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num)
      (taylorContractionConst_nonneg d)) (schauderWindowConst_nonneg d)) hP1) le_rfl
  have hhalf : ((3 : ℝ) ^ (-(k : ℤ))) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (-((k : ℝ) / 2)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]
    congr 1
    push_cast
    ring
  rw [hhalf, ← hA] at hstep
  set Y := (3 : ℝ) ^ (-((k : ℝ) / 2))
  have hY0 : 0 ≤ Y := Real.rpow_nonneg three_pos.le _
  set s4 := s ^ (-4 : ℝ) with hs4def
  set s7 := s ^ (-7 : ℝ) with hs7def
  have hs40 : 0 ≤ s4 := Real.rpow_nonneg hs.le _
  have hs70 : 0 ≤ s7 := Real.rpow_nonneg hs.le _
  have h47 : s4 ≤ s7 := Real.rpow_le_rpow_of_exponent_ge hs (by linarith) (by norm_num)
  have h67 : s ^ (-6 : ℝ) ≤ s7 := Real.rpow_le_rpow_of_exponent_ge hs (by linarith) (by norm_num)
  set Z := σ⁻¹ * (3 : ℝ) ^ (s * n) * G with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg (inv_nonneg.2 hσ.le)
    (Real.rpow_nonneg three_pos.le _)) hG0
  have hDbound : D ≤ K * (s4 * E * (X + d * S) + s7 * Z) := by
    refine happ'.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK.le)
    · exact mul_le_mul_of_nonneg_left hslope (mul_nonneg hs40 hE0)
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h67 hZ0)
      rw [hZ]
      ring
  have hDbound' : D ≤ K * (d + 1) * (s4 * E * X + s7 * (E * S + Z)) := by
    refine hDbound.trans ?_
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have h1 : 0 ≤ s4 * E * X := mul_nonneg (mul_nonneg hs40 hE0) hX0
    have h2 : s4 * (E * S) ≤ s7 * (E * S) := mul_le_mul_of_nonneg_right h47 (mul_nonneg hE0 hS0)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h3 : 0 ≤ s7 * (E * S) := mul_nonneg hs70 (mul_nonneg hE0 hS0)
    have h4 : 0 ≤ s7 * Z := mul_nonneg hs70 hZ0
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 hd0, h3, h4, mul_nonneg hd0 h1,
      mul_nonneg hd0 h4]
  have hP0 : 0 ≤ P := le_trans zero_le_one hP1
  have hQ0 : 0 ≤ s4 * E * X + s7 * (E * S + Z) :=
    add_nonneg (mul_nonneg (mul_nonneg hs40 hE0) hX0)
      (mul_nonneg hs70 (add_nonneg (mul_nonneg hE0 hS0) hZ0))
  have hfin : triangleRemainderConst d (schauderWindowConst d) k * D ≤
      T * K * (d + 1) * P * (s4 * E * X + s7 * (E * S + Z)) := by
    refine (mul_le_mul hrem hDbound' hD0 (mul_nonneg hT0 hP0)).trans_eq ?_
    ring
  refine hstep.trans ((add_le_add le_rfl hfin).trans ?_)
  have hAC : A ≤ C := by linarith
  have hTC : T * K * (d + 1) ≤ C := by linarith
  have h1 : A * Y * X ≤ C * Y * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hY0) hX0
  have h2 : T * K * (d + 1) * P * (s4 * E * X + s7 * (E * S + Z)) ≤
      C * P * (s4 * E * X + s7 * (E * S + Z)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC hP0) hQ0
  refine (add_le_add h1 h2).trans_eq ?_
  ring

end AnomalousScaling
