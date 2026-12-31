module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.FirstOrder.OneShell12.CentredScales
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import Homogenization.Besov.Localization
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds

/-! # The scales of the negative size of a forcing

The formula for `𝗊(U;g)` in AZ 13:300-303: the scales at most `k + 1` are bounded by the norm of
`g`, and each larger scale by the mean square of the averages of `g` over its subcubes.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- Subtracting the mean does not increase the sum of the squares. -/
private theorem oneShell_sum_sq_sub_mean_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, f j) ^ 2 ≤ ∑ i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set c := (s.card : ℝ)⁻¹ * ∑ j ∈ s, f j with hc
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum : ∑ j ∈ s, f j = s.card * c := by rw [hc, mul_inv_cancel_left₀ hN.ne']
  have h : ∑ i ∈ s, (f i - c) ^ 2 = (∑ i ∈ s, f i ^ 2) - s.card * c ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [h]
  exact sub_le_self _ (mul_nonneg hN.le (sq_nonneg _))

/-- Removing the mean of the parent does not increase a depth average. -/
private theorem oneShell_depthAverage_sub_le (Q : TriadicCube d) (n : ℕ) {F : Vec d → Vec d}
    (hF : ∀ i, IntegrableOn (fun x ↦ F x i) (cubeSet Q)) :
    cubeBesovNegativeVectorDepthAverage Q (fun x ↦ F x - cubeAverageVec Q F) n ≤
      cubeBesovNegativeVectorDepthAverage Q F n := by
  unfold cubeBesovNegativeVectorDepthAverage descendantsAverage
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have hsub : ∀ R ∈ descendantsAtDepth Q n, ∀ i,
      cubeAverageVec R (fun x ↦ F x - cubeAverageVec Q F) i =
        cubeAverageVec R F i - cubeAverageVec Q F i := fun R hR i ↦ by
    have hRQ := cubeSet_subset_of_mem_descendantsAtDepth hR
    have hfin : IsFiniteMeasure (volume.restrict (cubeSet R)) :=
      isFiniteMeasure_restrict.2 (by
        rw [← lt_top_iff_ne_top]
        exact (isBounded_cubeSet R).measure_lt_top)
    have hvol : cubeVolume R ≠ 0 := (cubeVolume_pos R).ne'
    simp only [cubeAverageVec, cubeAverage, Pi.sub_apply]
    rw [integral_sub ((hF i).mono_set hRQ) (integrable_const _), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_sub, measureReal_def,
      volume_cubeSet_toReal, inv_mul_cancel_left₀ hvol]
  simp only [vecNormSq, vecDot, ← sq]
  rw [Finset.sum_comm, Finset.sum_comm (s := descendantsAtDepth Q n)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmean : cubeAverageVec Q F i = ((descendantsAtDepth Q n).card : ℝ)⁻¹ *
      ∑ R ∈ descendantsAtDepth Q n, cubeAverageVec R F i :=
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n _ (hF i)
  rw [Finset.sum_congr rfl fun R hR ↦ by rw [hsub R hR i], hmean]
  exact oneShell_sum_sq_sub_mean_le _ fun R ↦ cubeAverageVec R F i

/-- The two ranges of scales of a Besov series whose terms are bounded by `V`, and at the depth
`n` also by `D n`. -/
private theorem oneShell_tsum_split {t k : ℤ} {V : ℝ} (hV : 0 ≤ V) {D E : ℕ → ℝ}
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n, 0 ≤ D n) (hEV : ∀ n, E n ≤ V) (hED : ∀ n, E n ≤ D n) :
    ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2) * E n) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (3 : ℝ) ^ (-max ((t : ℝ) - k) 0 / 2) * V +
        ∑ l ∈ Finset.Ioc (k + 1) t, (3 : ℝ) ^ (-((t : ℝ) - l) / 2) * D (t - l).toNat) := by
  set w : ℕ → ℝ := fun n ↦ (3 : ℝ) ^ (-(n : ℝ) / 2) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ Real.rpow_nonneg zero_le_three _
  have hwsum : Summable w := by
    have h : w = fun n ↦ ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := funext fun n ↦ by
      rw [hw, ← Real.rpow_mul_natCast zero_le_three]
      ring_nf
    rw [h]
    exact summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_three _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  set a : ℕ → ℝ := fun n ↦ if t - (n : ℤ) ≤ k + 1 then w n else 0 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by
    rw [ha]
    dsimp only
    split
    exacts [hw0 n, le_rfl]
  have hasum : Summable a := Summable.of_nonneg_of_le ha0 (fun n ↦ by
    rw [ha]
    dsimp only
    split
    exacts [le_rfl, hw0 n]) hwsum
  set N := (t - (k + 1)).toNat with hN
  set b : ℕ → ℝ := fun n ↦ if n ∈ Finset.range N then w n * D n else 0 with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ by
    rw [hb]
    dsimp only
    split
    exacts [mul_nonneg (hw0 n) (hD n), le_rfl]
  have hbsum : Summable b :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ite_eq_right hn
  have hterm : ∀ n, w n * E n ≤ a n * V + b n := fun n ↦ by
    by_cases h : t - (n : ℤ) ≤ k + 1
    · have hn : n ∉ Finset.range N := by
        rw [Finset.mem_range]
        lia
      simp only [ha, hb, ite_eq_left h, ite_eq_right hn, add_zero]
      exact mul_le_mul_of_nonneg_left (hEV n) (hw0 n)
    · have hn : n ∈ Finset.range N := by
        rw [Finset.mem_range]
        lia
      simp only [ha, hb, ite_eq_right h, ite_eq_left hn, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (hED n) (hw0 n)
  have hsum : Summable fun n ↦ a n * V + b n := (hasum.mul_right V).add hbsum
  have hsum' : Summable fun n ↦ w n * E n :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw0 n) (hE n)) hterm hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw0 n) (hE n)) hsum']
  refine ENNReal.ofReal_le_ofReal ((hsum'.tsum_le_tsum hterm hsum).trans ?_)
  rw [(hasum.mul_right V).tsum_add hbsum, tsum_mul_right]
  refine add_le_add (mul_le_mul_of_nonneg_right (oneShell_small_scale_sum_le t k) hV)
    (le_of_eq ?_)
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ ite_eq_right hn]
  refine Finset.sum_bij' (fun n _ ↦ t - (n : ℤ)) (fun l _ ↦ (t - l).toNat)
    (fun n hn ↦ ?_) (fun l hl ↦ ?_) (fun n _ ↦ by lia) (fun l hl ↦ ?_) fun n hn ↦ ?_
  · rw [Finset.mem_range] at hn
    rw [Finset.mem_Ioc]
    lia
  · rw [Finset.mem_Ioc] at hl
    rw [Finset.mem_range]
    lia
  · rw [Finset.mem_Ioc] at hl
    lia
  · rw [ite_eq_left hn, show (t - (t - (n : ℤ))).toNat = n by lia, hw]
    dsimp only
    congr 2
    push_cast
    ring

/-- **AZ 13:300-303**: `𝗊(U;g)²` split at the scale `k + 1`. -/
theorem oneShell_negForcing_sq_le [NeZero d] (σ : ℝ) (y : Vec d) (t k : ℤ)
    {g : Vec d → Vec d} (hg : MemVectorL2 (cube y t) g) :
    foNegForcing σ y t g ^ 2 ≤ σ⁻¹ ^ 2 *
      ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (3 : ℝ) ^ (-max ((t : ℝ) - k) 0 / 2) *
          normalizedL2On (cube y t) (fun x ↦ vecNorm (g x)) ^ 2 +
        ∑ l ∈ Finset.Ioc (k + 1) t, (3 : ℝ) ^ (-((t : ℝ) - l) / 2) *
          ((∑ᶠ z ∈ cellIndex d l t,
              vecNormSq (volumeAverageVec (cube (y + latticePt l z) l) g)) /
            (cellIndex d l t).ncard)) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hfin : IsFiniteMeasure (volume.restrict (cube y t)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top y t).ne
  set Q := originCube d t with hQ
  set g0 : Vec d → Vec d := rigidPullVec 1 y g with hg0
  set c := volumeAverageVec (cube y t) g with hc
  have hmat : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
  have htr : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hpull : ∀ F : Vec d → Vec d, rigidPullVec 1 y F = fun x ↦ F (x + y) := fun F ↦
    funext fun x ↦ by simp only [rigidPullVec, htr, hmat]
  have hgR : MemVectorL2 (rotCube (1 : Mat d) y t) g := by rwa [compare_rotCube_one]
  have hg0m : MemVectorL2 (openCubeSet Q) g0 := memVectorL2_rigidPullVec h1 hgR
  have hmem : MemLp g0 2 (normalizedCubeMeasure Q) :=
    memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
      unfold MemVectorL2 volumeMeasureOn at hg0m ⊢
      rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])
  -- the averages of the pull-back
  have htrans : ∀ (z : Vec d) (l : ℤ) (f : Vec d → ℝ),
      volumeAverage (cube z l) (fun x ↦ f (x + y)) = volumeAverage (cube (y + z) l) f :=
    fun z l f ↦ by
      have h := volumeAverage_comp_rigid h1 y (cube (y + z) l) f
      have hpre := preimage_rigid_rotCube h1 y z l
      rw [compare_rotCube_one] at hpre
      rw [hpre] at h
      simpa only [hmat] using h
  have havg : ∀ (z : Vec d) (l : ℤ),
      volumeAverageVec (cube z l) g0 = volumeAverageVec (cube (y + z) l) g := fun z l ↦ by
    funext i
    rw [hg0, hpull]
    exact htrans z l fun x ↦ g x i
  have hc0 : cubeAverageVec Q g0 = c := by
    rw [← volumeAverageVec_openCubeSet_eq_cubeAverageVec, hQ, ← cube_zero_eq, havg, add_zero]
  have hsqV : normalizedL2On (cube y t) (fun x ↦ vecNorm (g x)) ^ 2 =
      volumeAverage (cube y t) fun x ↦ vecNormSq (g x) := by
    rw [normalizedL2On_sq]
    simp only [vecNorm_sq_eq_vecNormSq]
  have hV0 : 0 ≤ volumeAverage (cube y t) fun x ↦ vecNormSq (g x) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hcubeAvg : cubeAverage Q (fun x ↦ vecNormSq (g0 x)) =
      volumeAverage (cube y t) fun x ↦ vecNormSq (g x) := by
    have h := htrans 0 t fun x ↦ vecNormSq (g x)
    rw [add_zero] at h
    rw [← h, cubeAverage, volumeAverage, hQ, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
      ← volume_openCubeSet_toReal, ← cube_zero_eq, hg0, hpull]
  -- the depth averages
  set D : ℕ → ℝ := fun n ↦ cubeBesovNegativeVectorDepthAverage Q g0 n with hDdef
  set E : ℕ → ℝ := fun n ↦ cubeBesovNegativeVectorDepthAverage Q (fun x ↦ g0 x - c) n with hEdef
  have hnn : ∀ (F : Vec d → Vec d) (n : ℕ), 0 ≤ cubeBesovNegativeVectorDepthAverage Q F n :=
    fun F n ↦ descendantsAverage_nonneg _ _ _ fun _ _ ↦ vecNormSq_nonneg _
  have hED : ∀ n, E n ≤ D n := fun n ↦ by
    have hint : ∀ i, IntegrableOn (fun x ↦ g0 x i) (cubeSet Q) := fun i ↦ by
      have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
        rw [hQ, ← cube_zero_eq]
        exact isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
      unfold IntegrableOn
      rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact (MemLp.eval hg0m i).integrable one_le_two
    have h := oneShell_depthAverage_sub_le Q n hint
    rwa [hc0] at h
  have hEV : ∀ n, E n ≤ volumeAverage (cube y t) fun x ↦ vecNormSq (g x) := fun n ↦
    (hED n).trans
      ((cubeBesovNegativeVectorDepthAverage_le_cubeAverage_vecNormSq_of_memLp Q g0 n hmem).trans_eq
        hcubeAvg)
  have hD : ∀ l ∈ Finset.Ioc (k + 1) t, D (t - l).toNat =
      (∑ᶠ z ∈ cellIndex d l t, vecNormSq (volumeAverageVec (cube (y + latticePt l z) l) g)) /
        (cellIndex d l t).ncard := fun l hl ↦ by
    have hlt : l ≤ t := (Finset.mem_Ioc.1 hl).2
    have hdesc : descendantsAtDepth Q (t - l).toNat = descendantsAtScale Q l := by
      rw [descendantsAtScale_eq_descendantsAtDepth Q (by exact hlt)]
      rfl
    rw [hDdef]
    dsimp only
    rw [cubeBesovNegativeVectorDepthAverage, descendantsAverage]
    rw [hdesc, hQ, sum_descendantsAtScale_originCube hlt, ncard_cellIndex_eq hlt,
      inv_mul_eq_div]
    refine congrArg (· / _) (finsum_mem_congr rfl fun z hz ↦ ?_)
    have hlat : (3 : ℝ) ^ l • (fun i ↦ (z i : ℝ)) = latticePt l z := rfl
    rw [← volumeAverageVec_openCubeSet_eq_cubeAverageVec, openCubeSet_eq_cube]
    dsimp only
    rw [hlat]
    rw [havg]
  -- the series
  have hbes : besovNegSeminorm (1 / 4) 1 y t (fun x ↦ g x - c) ^ 2 =
      ENNReal.ofReal ((3 : ℝ) ^ ((t : ℝ) / 2)) *
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 2) * E n) := by
    have hFm : MemVectorL2 (rotCube (1 : Mat d) y t) fun x ↦ g x - c := by
      rw [compare_rotCube_one]
      exact MemLp.sub hg (memLp_const _)
    have hF0 : rigidPullVec 1 y (fun x ↦ g x - c) = fun x ↦ g0 x - c := by
      rw [hg0, hpull, hpull]
    rw [← besovNegSeminorm_rigidPullVec h1 _ y t hFm, hF0,
      besovNegSeminorm_sq_eq_tsum_depthAverage, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← mul_assoc,
      ← Real.rpow_add three_pos]
    refine congrArg (fun e : ℝ ↦ ENNReal.ofReal ((3 : ℝ) ^ e * E n)) ?_
    push_cast
    ring
  set R : ℝ := (3 : ℝ) ^ (1 / 2 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          (3 : ℝ) ^ (-max ((t : ℝ) - k) 0 / 2) *
          normalizedL2On (cube y t) (fun x ↦ vecNorm (g x)) ^ 2 +
        ∑ l ∈ Finset.Ioc (k + 1) t, (3 : ℝ) ^ (-((t : ℝ) - l) / 2) *
          ((∑ᶠ z ∈ cellIndex d l t,
              vecNormSq (volumeAverageVec (cube (y + latticePt l z) l) g)) /
            (cellIndex d l t).ncard) with hR
  have hR0 : 0 ≤ R := by
    have hq : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_three _)
      (inv_nonneg.2 (sub_nonneg.2 hq.le))) (Real.rpow_nonneg zero_le_three _)) (sq_nonneg _))
      (Finset.sum_nonneg fun l hl ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ?_)
    rw [← hD l hl]
    exact hnn _ _
  have hsplit := oneShell_tsum_split (t := t) (k := k) hV0 (D := D) (E := E)
    (fun n ↦ hnn _ n) (fun n ↦ hnn _ n) hEV hED
  rw [← hsqV, Finset.sum_congr rfl fun l hl ↦ by rw [hD l hl], ← hR] at hsplit
  have hB : besovNegSeminorm (1 / 4) 1 y t (fun x ↦ g x - c) ^ 2 ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((t : ℝ) / 2) * R) := by
    rw [hbes, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    exact mul_le_mul' le_rfl hsplit
  have hBr := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) hR0) hB
  rw [ENNReal.toReal_pow] at hBr
  have h3 : ((3 : ℝ) ^ (-(t : ℝ) / 4)) ^ 2 * (3 : ℝ) ^ ((t : ℝ) / 2) = 1 := by
    rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos,
      show -(t : ℝ) / 4 * ((2 : ℕ) : ℝ) + (t : ℝ) / 2 = 0 by push_cast; ring, Real.rpow_zero]
  rw [foNegForcing, ← hc, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hBr (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc, h3, one_mul]

end AnomalousScaling.FirstOrder
