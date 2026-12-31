module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Deterministic.WeakNormInterfaces.Localization
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Homogenization.Sobolev.Fractional.OverlapCount

/-!
# `𝔥_t(u)` is controlled by a negative Besov seminorm of `∇u`

AZ uses ABK26 Lemma C.2, (C.17), the embedding `B^σ_{2,∞} ⊆ B^t_{2,2}` on a cube and (C.3) only
in the combination `𝔥_t(u;Q) ≤ C 3^{(σ-t)l} [∇u]_{B^{σ-1}_{2,2}(Q)}` for `t < σ`
(`12-local-stability.tex:212`, `13-first-order.tex:83`), proved here on rotated cubes. The top
term `M(Q;u)` of those two places is `exists_cubeOscillation_le_besovNegSeminorm`.

The proof applies the whole-cube estimate on every overlapping cube of side `3^n`, and each
triadic cube lies in at most `3^d` of these.

The scalar seminorm `𝔥_t(u;Q)` is `fracSeminorm` of the field `u e₀`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section4.Support (normalizedL2On)
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- The terms of `[F]_{B^{-s}_{2,2}(□_l)}` are CoarseGraining's depth averages. -/
theorem besovNegSeminorm_sq_eq_tsum_depthAverage (s : ℝ) (l : ℤ) (F : Vec d → Vec d) :
    besovNegSeminorm s 1 0 l F ^ 2 =
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ))) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d l) F n) := by
  rw [besovNegSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  refine tsum_congr fun n ↦ congrArg _ ?_
  have hk : l - n ≤ l := by lia
  have hD : descendantsAtDepth (originCube d l) n =
      descendantsAtScale (originCube d l) (l - n) := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) (by exact hk)]
    exact congrArg _ (show n = (l - (l - n)).toNat by lia)
  have hone : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
  have hterm : ∀ z : Fin d → ℤ,
      volumeAverageVec (rotCube 1 (0 + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n)) F =
        cubeAverageVec ⟨l - n, z⟩ F := fun z ↦ by
    rw [rotCube, hone, Set.image_id, zero_add,
      ← volumeAverageVec_openCubeSet_eq_cubeAverageVec, openCubeSet_eq_cube]
  have hcard : 0 < (descendantsAtScale (originCube d l) (l - n)).card := by
    rw [← hD]
    exact Finset.card_pos.2 (descendantsAtDepth_nonempty _ _)
  simp only [hterm]
  rw [← sum_descendantsAtScale_originCube hk
      (fun Q ↦ ENNReal.ofReal (vecNormSq (cubeAverageVec Q F))),
    ncard_cellIndex_eq hk, cubeBesovNegativeVectorDepthAverage, descendantsAverage, hD,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hcard), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun Q _ ↦ vecNormSq_nonneg _), ENNReal.div_eq_inv_mul]

/-- The overlapping cube of `S` is the translate of `□_{S.scale+1}` to the centre of `S`. -/
private theorem scalarOverlap_openCubeSet_eq_cube (S : TriadicCube d) :
    ScalarOverlap.openCubeSet S =
      cube ((3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ)) (S.scale + 1) := by
  ext y
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  have h3 : (3 : ℝ) ^ (S.scale + 1) = 3 ^ S.scale * 3 := by
    rw [zpow_add_one₀ (by norm_num)]
  have hS : cubeScaleFactor S = (3 : ℝ) ^ S.scale := rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h3, hS]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

/-- The average over the overlapping cubes of depth `j` of the depth-`m` averages inside them is
at most `3^d` times the depth-`(j+m)` average of the parent. -/
private theorem centersAverage_depthAverage_le [NeZero d] (l : ℤ) (j m : ℕ) (hm : 1 ≤ m)
    (G : Vec d → Vec d)
    (hG : MemVectorL2 (openCubeSet (originCube d l)) G) :
    ScalarOverlap.centersAverage (originCube d l) j (fun S ↦
        cubeBesovNegativeVectorDepthAverage (originCube d (l - j))
          (rigidPullVec 1 ((3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ)) G) m) ≤
      (3 : ℝ) ^ d * cubeBesovNegativeVectorDepthAverage (originCube d l) G (j + m) := by
  classical
  set Q := originCube d l
  set a : TriadicCube d → ℝ := fun T ↦ vecNormSq (cubeAverageVec T G) with ha
  set C := ScalarOverlap.centersAtDepth Q j with hC
  set D := descendantsAtDepth Q (j + m) with hD
  set k : ℤ := l - j - m with hk
  set W : TriadicCube d → Set (Vec d) := fun S ↦ ScalarOverlap.openCubeSet S with hW
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone : ∀ (w : Vec d) (n : ℤ), rotCube 1 w n = cube w n := fun w n ↦ by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id]
  have hcount : ∀ n : ℕ, (descendantsAtDepth (originCube d (l - j)) n).card = (3 ^ d) ^ n :=
    fun n ↦ descendantsAtDepth_card _ n
  have hS : ∀ S ∈ C,
      cubeBesovNegativeVectorDepthAverage (originCube d (l - j))
          (rigidPullVec 1 ((3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ)) G) m ≤
        (((3 : ℝ) ^ d) ^ m)⁻¹ * ∑ T ∈ D.filter (fun T ↦ openCubeSet T ⊆ W S), a T := by
    intro S hSC
    set c : Vec d := (3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ) with hc
    have hSs : S.scale = l - j - 1 := by
      have h := scale_eq_sub_of_mem_descendantsAtDepth
        (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hSC)
      have hQs : Q.scale = l := rfl
      rw [h, hQs]
      push_cast
      ring
    have hWS : W S = cube c (l - j) := by
      rw [hW]
      change ScalarOverlap.openCubeSet S = _
      rw [scalarOverlap_openCubeSet_eq_cube, hc]
      congr 1
      lia
    have hWQ : W S ⊆ openCubeSet Q :=
      ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hSC
    set f : TriadicCube d → TriadicCube d := fun T ↦
      ⟨T.scale, T.index + (3 : ℤ) ^ (m - 1) • S.index⟩ with hf
    have hT : ∀ T ∈ descendantsAtDepth (originCube d (l - j)) m,
        T.scale = k ∧ T.index ∈ cellIndex d k (l - j) := by
      intro T hT
      have hkn : k ≤ l - j := by lia
      have hscale : descendantsAtScale (originCube d (l - j)) k =
          descendantsAtDepth (originCube d (l - j)) m := by
        rw [descendantsAtScale_eq_descendantsAtDepth (originCube d (l - j)) (by exact hkn)]
        exact congrArg _ (show (l - j - k).toNat = m by lia)
      rw [← hscale] at hT
      exact (mem_descendantsAtScale_originCube_iff hkn T).1 hT
    have hcentre : ∀ T : TriadicCube d, T.scale = k →
        (3 : ℝ) ^ (f T).scale • (fun i ↦ ((f T).index i : ℝ)) =
          c + (3 : ℝ) ^ k • fun i ↦ (T.index i : ℝ) := by
      intro T hTk
      have hexp : (3 : ℝ) ^ k * (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ S.scale := by
        rw [← zpow_natCast (3 : ℝ) (m - 1), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        lia
      funext i
      simp only [hf, hTk, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hexp]
      ring
    have hopen : ∀ T : TriadicCube d, T.scale = k →
        openCubeSet (f T) = cube (c + (3 : ℝ) ^ k • fun i ↦ (T.index i : ℝ)) k := by
      intro T hTk
      rw [openCubeSet_eq_cube, hcentre T hTk]
      exact congrArg _ hTk
    have hmaps : ∀ T ∈ descendantsAtDepth (originCube d (l - j)) m,
        f T ∈ D.filter (fun T ↦ openCubeSet T ⊆ W S) := by
      intro T hTm
      obtain ⟨hTk, hTi⟩ := hT T hTm
      have hsub : openCubeSet (f T) ⊆ W S := by
        have hn : l - j - (m : ℤ) = k := by lia
        have h := rotCube_subcube_subset (1 : Mat d) c (l := l - j) (n := m) (z := T.index)
          (by rw [hn]; exact hTi)
        rw [hn, hone, hone] at h
        rw [hopen T hTk, hWS]
        exact h
      refine Finset.mem_filter.2 ⟨?_, hsub⟩
      have hkl : k ≤ l := by lia
      have hscale : descendantsAtScale Q k = D := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q (by exact hkl), hD]
        exact congrArg _ (show (l - k).toNat = j + m by lia)
      rw [← hscale]
      refine (mem_descendantsAtScale_originCube_iff hkl _).2 ⟨hTk, ?_⟩
      have hmem : (3 : ℝ) ^ (f T).scale • (fun i ↦ ((f T).index i : ℝ)) ∈ openCubeSet (f T) := by
        rw [openCubeSet_eq_cube, cube]
        refine ⟨0, ?_, add_zero _⟩
        rw [mem_openCubeSet_originCube_iff]
        intro i
        have := zpow_pos (three_pos (α := ℝ)) (f T).scale
        simp only [Pi.zero_apply]
        constructor <;> linarith
      have h := hWQ (hsub hmem)
      have hsc : (f T).scale = k := hTk
      rwa [hsc] at h
    have havg : ∀ T ∈ descendantsAtDepth (originCube d (l - j)) m,
        vecNormSq (cubeAverageVec T (rigidPullVec 1 c G)) = a (f T) := by
      intro T hTm
      obtain ⟨hTk, -⟩ := hT T hTm
      have hmem : MemVectorL2 (rotCube 1 (c + (3 : ℝ) ^ k • fun i ↦ (T.index i : ℝ)) k) G := by
        rw [hone, ← hopen T hTk]
        exact hG.mono_measure (Measure.restrict_mono
          ((Finset.mem_filter.1 (hmaps T hTm)).2.trans hWQ) le_rfl)
      have h := volumeAverageVec_rigidPullVec h1 c ((3 : ℝ) ^ k • fun i ↦ (T.index i : ℝ)) k hmem
      have hTc : cube ((3 : ℝ) ^ k • fun i ↦ (T.index i : ℝ)) k = openCubeSet T := by
        rw [openCubeSet_eq_cube, hTk]
      have ht1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      have hmv : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
      rw [hTc, ht1, hmv, hone, ← hopen T hTk, volumeAverageVec_openCubeSet_eq_cubeAverageVec,
        volumeAverageVec_openCubeSet_eq_cubeAverageVec] at h
      rw [h]
    have hinj : Set.InjOn f (descendantsAtDepth (originCube d (l - j)) m) := by
      rintro ⟨s, z⟩ _ ⟨s', z'⟩ _ h
      have h1 := congrArg TriadicCube.scale h
      have h2 := congrArg TriadicCube.index h
      simp only [hf] at h1 h2
      rw [h1, add_right_cancel h2]
    rw [cubeBesovNegativeVectorDepthAverage, descendantsAverage, hcount]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_congr rfl havg, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
      fun T _ _ ↦ vecNormSq_nonneg _
  have hmult : ∀ T ∈ D, (C.filter fun S ↦ openCubeSet T ⊆ W S).card ≤ 3 ^ d := by
    intro T _
    obtain ⟨y, hy⟩ : (openCubeSet T).Nonempty := by
      refine ⟨(3 : ℝ) ^ T.scale • fun i ↦ (T.index i : ℝ), ?_⟩
      rw [openCubeSet_eq_cube, cube]
      refine ⟨0, ?_, add_zero _⟩
      rw [mem_openCubeSet_originCube_iff]
      intro i
      have := zpow_pos (three_pos (α := ℝ)) T.scale
      simp only [Pi.zero_apply]
      constructor <;> linarith
    refine le_trans (Finset.card_le_card fun S hS ↦ ?_)
      (Gagliardo.card_centersAtDepth_filter_mem_le Q j y)
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, fun i ↦ ⟨((hS.2 hy) i).1.le, ((hS.2 hy) i).2⟩⟩
  have hsum : ∑ S ∈ C, ∑ T ∈ D.filter (fun T ↦ openCubeSet T ⊆ W S), a T ≤
      (3 : ℝ) ^ d * ∑ T ∈ D, a T := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult T hT) (vecNormSq_nonneg _)
  have hDc : (D.card : ℝ) = ((3 : ℝ) ^ d) ^ j * ((3 : ℝ) ^ d) ^ m := by
    rw [hD, descendantsAtDepth_card, ← pow_add]
    push_cast
    rfl
  have hCc : ((3 : ℝ) ^ d) ^ j ≤ (C.card : ℝ) := by
    have h := ScalarOverlap.descendantsAtDepth_card_le_centersAtDepth_card Q j
    rw [descendantsAtDepth_card] at h
    exact_mod_cast h
  have hCpos : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hCc
  have hA : 0 ≤ cubeBesovNegativeVectorDepthAverage Q G (j + m) :=
    descendantsAverage_nonneg _ _ _ fun _ _ ↦ vecNormSq_nonneg _
  have hAsum : ∑ T ∈ D, a T = (D.card : ℝ) * cubeBesovNegativeVectorDepthAverage Q G (j + m) := by
    rw [cubeBesovNegativeVectorDepthAverage, descendantsAverage, ← hD, mul_inv_cancel_left₀]
    rw [hDc]
    positivity
  rw [ScalarOverlap.centersAverage, ← hC]
  change (C.card : ℝ)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ hCpos]
  refine (Finset.sum_le_sum hS).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [hAsum, hDc]
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ d) ^ m := by positivity
  rw [inv_mul_le_iff₀ hpos]
  calc (3 : ℝ) ^ d * (((3 : ℝ) ^ d) ^ j * ((3 : ℝ) ^ d) ^ m *
        cubeBesovNegativeVectorDepthAverage Q G (j + m))
      = ((3 : ℝ) ^ d) ^ m * (((3 : ℝ) ^ d) ^ j *
          ((3 : ℝ) ^ d * cubeBesovNegativeVectorDepthAverage Q G (j + m))) := by ring
    _ ≤ ((3 : ℝ) ^ d) ^ m * ((C.card : ℝ) *
          ((3 : ℝ) ^ d * cubeBesovNegativeVectorDepthAverage Q G (j + m))) := by gcongr

/-- The Euclidean seminorm of the scalar `v` is at most the sup-distance Gagliardo seminorm. -/
private theorem fracSeminorm_single_le_cubeGagliardo [NeZero d] (Q : TriadicCube d) {t : ℝ}
    (ht : 0 ≤ t) {v : Vec d → ℝ} (hv : Measurable v) :
    fracSeminorm t (openCubeSet Q) (fun y ↦ Pi.single 0 (v y)) ≤
      Gagliardo.cubeGagliardoESeminorm Q t 2 v := by
  have hrestr : volume.restrict (cubeSet Q) = volume.restrict (openCubeSet Q) :=
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  have hk : Measurable (Gagliardo.gagliardoKernel t 2 v) :=
    (measurable_dist.pow_const _).smul
      ((hv.comp measurable_fst).sub (hv.comp measurable_snd))
  have hvol : volume (openCubeSet Q) = ENNReal.ofReal (cubeVolume Q) := by
    rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal]
  have hnorm : normalizedCubeMeasure Q =
      (volume (openCubeSet Q))⁻¹ • volume.restrict (openCubeSet Q) := by
    rw [normalizedCubeMeasure, cubeMeasure, hrestr, hvol,
      ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]
  rw [Gagliardo.Internal.cubeGagliardoESeminorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hk.aestronglyMeasurable,
    ENNReal.toReal_ofNat, fracSeminorm]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have : IsFiniteMeasure (cubeMeasure Q) :=
    ⟨lt_top_iff_ne_top.2 (cubeMeasure_apply_univ_ne_top Q)⟩
  rw [Gagliardo.gagliardoCubeMeasure, lintegral_prod _ (hk.enorm.pow_const _).aemeasurable,
    hnorm, lintegral_smul_measure, cubeMeasure, hrestr, smul_eq_mul]
  refine mul_le_mul_right (lintegral_mono fun y ↦ lintegral_mono fun z ↦ ?_) _
  have hsq : vecNormSq ((Pi.single 0 (v y) : Vec d) - Pi.single 0 (v z)) = (v y - v z) ^ 2 := by
    rw [← Pi.single_sub, vecNormSq, vecDot, Finset.sum_eq_single 0
      (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp), Pi.single_eq_same, sq]
  rcases eq_or_ne y z with rfl | hyz
  · simp [vecNormSq, vecDot]
  have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
  have hle : ‖y - z‖ ≤ vecNorm (y - z) := by
    refine (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (vecNorm_nonneg _)
    rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, sq]
    exact Finset.single_le_sum (f := fun j ↦ (y - z) j * (y - z) j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  set e : ℝ := (d : ℝ) + 2 * t with he
  have he0 : 0 ≤ e := by positivity
  have hker : ‖Gagliardo.gagliardoKernel t 2 v (y, z)‖ ^ 2 =
      (v y - v z) ^ 2 * ‖y - z‖ ^ (-e) := by
    rw [Gagliardo.gagliardoKernel_apply, dist_eq_norm, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_pow,
      ← Real.rpow_mul_natCast (norm_nonneg _), Real.norm_eq_abs, sq_abs, mul_comm]
    congr 2
    simp only [Gagliardo.kernelExponent, ENNReal.toReal_ofNat, he]
    push_cast
    ring
  have hpow : ENNReal.ofReal (vecNorm (y - z)) ^ (-e) ≤ ENNReal.ofReal (‖y - z‖ ^ (-e)) := by
    rw [ENNReal.ofReal_rpow_of_pos (hn.trans_le hle)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hn hle (neg_nonpos.2 he0))
  rw [hsq]
  refine (mul_le_mul_right hpow _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← hker, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-- The estimate on the centred cube `□_l`. -/
private theorem exists_fracSeminorm_le_besovNegSeminorm_origin (d : ℕ) [NeZero d] {t σ : ℝ}
    (ht : 0 < t) (htσ : t < σ) (hσ : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (u : H1Function (openCubeSet (originCube d l))),
      fracSeminorm t (openCubeSet (originCube d l)) (fun y ↦ Pi.single 0 (u.toFun y)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((σ - t) * l)) *
          besovNegSeminorm (1 - σ) 1 0 l u.grad := by
  obtain ⟨C₀, hC₀, H⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  have hσ0 : 0 < σ := ht.trans htσ
  set q : ℝ := (3 : ℝ) ^ (-(2 * (σ - t))) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set M : ℝ := (C₀ * σ⁻¹) ^ 2 * 10 * (3 : ℝ) ^ d with hM
  have hM0 : 0 < M := by positivity
  set Kd : ℝ≥0∞ := Gagliardo.gagliardoBesovLowerConstant d with hKd
  have hKdt : Kd ≠ ∞ := by
    rw [hKd, Gagliardo.gagliardoBesovLowerConstant]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top (by simp))
  set L : ℝ := Real.sqrt (M * (1 - q)⁻¹) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 (mul_pos hM0 (inv_pos.2 (by linarith)))
  refine ⟨(Kd.toReal + 1) * L, mul_pos (by positivity) hL0, fun l ↦ ?_⟩
  set Q := originCube d l with hQ
  intro u
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone : ∀ (w : Vec d) (n : ℤ), rotCube 1 w n = cube w n := fun w n ↦ by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id]
  -- a measurable representative
  obtain ⟨v, hvm, huv⟩ := u.memL2.aestronglyMeasurable
  have hv : Measurable v := hvm.measurable
  have hfr : fracSeminorm t (openCubeSet Q) (fun y ↦ Pi.single 0 (u.toFun y)) =
      fracSeminorm t (openCubeSet Q) (fun y ↦ Pi.single 0 (v y)) := by
    unfold fracSeminorm
    refine congrArg (fun r ↦ (_ * r) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
    filter_upwards [huv] with y hy
    refine lintegral_congr_ae ?_
    filter_upwards [huv] with z hz
    rw [hy, hz]
  have hvL2 : MemLp v 2 (normalizedCubeMeasure Q) := by
    have h : MemLp v 2 (volume.restrict (openCubeSet Q)) := (memLp_congr_ae huv).1 u.memL2
    rw [normalizedCubeMeasure, cubeMeasure,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact h.smul_measure ENNReal.ofReal_ne_top
  set E := besovNegSeminorm (1 - σ) 1 0 l u.grad ^ 2 with hE
  set A : ℕ → ℝ := fun k ↦ cubeBesovNegativeVectorDepthAverage Q u.grad k with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k ↦
    descendantsAverage_nonneg _ _ _ fun _ _ ↦ vecNormSq_nonneg _
  set w : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (2 * (1 - σ) * ((l - k : ℤ) : ℝ)) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg three_pos.le _
  have hEsum : E = ∑' k, ENNReal.ofReal (w k) * ENNReal.ofReal (A k) :=
    besovNegSeminorm_sq_eq_tsum_depthAverage _ _ _
  -- the depth `j` of the overlapping seminorm
  have hdepth : ∀ j : ℕ, ENNReal.ofReal
      (cubeBesovOverlapDepthSeminorm Q t 2 v j ^ (2 : ℝ)) ≤
        ENNReal.ofReal (M * (3 : ℝ) ^ (2 * (σ - t) * l) * q ^ j) * E := by
    intro j
    set n : ℤ := l - j with hn
    set c : TriadicCube d → Vec d := fun S ↦
      (3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ) with hc
    set H' : TriadicCube d → Vec d → Vec d := fun S ↦ rigidPullVec 1 (c S) u.grad with hH'
    set B : TriadicCube d → ℕ → ℝ := fun S m ↦
      cubeBesovNegativeVectorDepthAverage (originCube d n) (H' S) m with hB
    have hB0 : ∀ S m, 0 ≤ B S m := fun S m ↦
      descendantsAverage_nonneg _ _ _ fun _ _ ↦ vecNormSq_nonneg _
    set w' : ℕ → ℝ := fun m ↦ (3 : ℝ) ^ (2 * (1 - σ) * ((n - m : ℤ) : ℝ)) with hw'
    have hw'0 : ∀ m, 0 ≤ w' m := fun m ↦ Real.rpow_nonneg three_pos.le _
    set K1 : ℝ := (C₀ * σ⁻¹ * (3 : ℝ) ^ (σ * n)) ^ 2 with hK1
    have hS : ∀ S ∈ ScalarOverlap.centersAtDepth Q j,
        ENNReal.ofReal (cubeBesovOverlapOscillation S 2 v ^ (2 : ℝ)) ≤
          ENNReal.ofReal (K1 * 10) *
            ∑' m, ENNReal.ofReal (w' (m + 1)) * ENNReal.ofReal (B S (m + 1)) := by
      intro S hSC
      have hSs : S.scale + 1 = n := by
        have h := scale_eq_sub_of_mem_descendantsAtDepth
          (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hSC)
        have hQs : Q.scale = l := rfl
        rw [h, hQs, hn]
        push_cast
        ring
      have hWS : ScalarOverlap.openCubeSet S = rotCube 1 (c S) n := by
        rw [scalarOverlap_openCubeSet_eq_cube, hone, hSs]
      have hopen : IsOpen (rotCube 1 (c S) n) := (rotCube_isDomain h1 (c S) n).1
      have hsub : rotCube 1 (c S) n ⊆ openCubeSet Q :=
        hWS ▸ ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hSC
      have hae : ∀ᵐ y ∂volume.restrict (rotCube 1 (c S) n), u.toFun y = v y :=
        ae_restrict_of_ae_restrict_of_subset hsub huv
      have haeS : volume.restrict (ScalarOverlap.cubeSet S) =
          volume.restrict (rotCube 1 (c S) n) := by
        rw [← hWS]
        exact (ScalarOverlap.volume_restrict_cubeSet_eq_volume_restrict_openCubeSet S)
      have hvol : (volume (rotCube 1 (c S) n)).toReal = ScalarOverlap.cubeVolume S := by
        rw [← ScalarOverlap.volume_cubeSet_toReal, ← Measure.restrict_apply_univ, ← haeS,
          Measure.restrict_apply_univ]
      have havg : ScalarOverlap.cubeAverage S v =
          volumeAverage (rotCube 1 (c S) n) u.toFun := by
        rw [ScalarOverlap.cubeAverage, volumeAverage, hvol, haeS]
        exact congrArg _ (integral_congr_ae (hae.mono fun y hy ↦ hy.symm))
      have hosc : cubeBesovOverlapOscillation S 2 v =
          (3 : ℝ) ^ n * cubeOscillation (rotCube 1 (c S) n) n u.toFun := by
        rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
          add_neg_cancel, zpow_zero, one_mul, cubeBesovOverlapOscillation, havg]
        set m0 := volumeAverage (rotCube 1 (c S) n) u.toFun
        have hmeas : volume.restrict (rotCube 1 (c S) n) =
            volume.restrict (ScalarOverlap.cubeSet S) := haeS.symm
        have hmem : MemLp (fun y ↦ u.toFun y - m0) 2 (volume.restrict (rotCube 1 (c S) n)) := by
          have : IsFiniteMeasure (volume.restrict (rotCube 1 (c S) n)) :=
            isFiniteMeasure_restrict.2
              (rotCube_isDomain h1 (c S) n).2.1.measure_lt_top.ne
          exact (u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const _)
        have hnm : ScalarOverlap.normalizedCubeMeasure S =
            ENNReal.ofReal (ScalarOverlap.cubeVolume S)⁻¹ •
              volume.restrict (rotCube 1 (c S) n) := by
          rw [hmeas]
          rfl
        have hae' : (fun y ↦ v y - m0) =ᵐ[volume.restrict (rotCube 1 (c S) n)]
            fun y ↦ u.toFun y - m0 := hae.mono fun y hy ↦ by simp only [hy]
        have hmem' : MemLp (fun y ↦ u.toFun y - m0) 2 (ScalarOverlap.normalizedCubeMeasure S) := by
          rw [hnm]
          exact hmem.smul_measure ENNReal.ofReal_ne_top
        have hcongr : eLpNorm (fun y ↦ v y - m0) 2 (ScalarOverlap.normalizedCubeMeasure S) =
            eLpNorm (fun y ↦ u.toFun y - m0) 2 (ScalarOverlap.normalizedCubeMeasure S) := by
          refine eLpNorm_congr_ae ?_
          rw [hnm]
          exact Measure.ae_smul_measure hae' _
        rw [ScalarOverlap.cubeLpNorm, hcongr,
          hmem'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity), normalizedL2On, volumeAverage, hvol,
          Real.sqrt_eq_rpow, hnm, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.2 (ScalarOverlap.cubeVolume_nonneg S))]
        norm_num
      have hmain := H 1 h1 (c S) n σ hσ0 hσ (u.restrict hopen hsub)
      have hbes : besovNegSeminorm (1 - σ) 1 (c S) n u.grad =
          besovNegSeminorm (1 - σ) 1 0 n (H' S) :=
        (besovNegSeminorm_rigidPullVec h1 (1 - σ) (c S) n
          (u.restrict hopen hsub).grad_memVectorL2).symm
      change ENNReal.ofReal (cubeOscillation (rotCube 1 (c S) n) n u.toFun) ≤
        ENNReal.ofReal (C₀ * σ⁻¹ * (3 : ℝ) ^ ((σ - 1) * n)) *
          besovNegSeminorm (1 - σ) 1 (c S) n u.grad at hmain
      rw [hbes] at hmain
      have hosc' : ENNReal.ofReal (cubeBesovOverlapOscillation S 2 v) ≤
          ENNReal.ofReal (C₀ * σ⁻¹ * (3 : ℝ) ^ (σ * n)) *
            besovNegSeminorm (1 - σ) 1 0 n (H' S) := by
        have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ n := zpow_nonneg zero_le_three _
        have hpow : (3 : ℝ) ^ n * (C₀ * σ⁻¹ * (3 : ℝ) ^ ((σ - 1) * n)) =
            C₀ * σ⁻¹ * (3 : ℝ) ^ (σ * n) := by
          rw [mul_left_comm, ← Real.rpow_intCast, ← Real.rpow_add three_pos]
          congr 2
          ring
        rw [hosc, ENNReal.ofReal_mul h3n, ← hpow, ENNReal.ofReal_mul h3n, mul_assoc]
        exact mul_le_mul_right hmain _
      have hsq : ENNReal.ofReal (cubeBesovOverlapOscillation S 2 v ^ (2 : ℝ)) ≤
          ENNReal.ofReal K1 * besovNegSeminorm (1 - σ) 1 0 n (H' S) ^ 2 := by
        rw [Real.rpow_two, ENNReal.ofReal_pow (cubeBesovOverlapOscillation_nonneg _ _ _), hK1,
          ENNReal.ofReal_pow (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ zero_le hosc' 2
      refine hsq.trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [besovNegSeminorm_sq_eq_tsum_depthAverage]
      change (∑' m, ENNReal.ofReal (w' m) * ENNReal.ofReal (B S m)) ≤ _
      rw [tsum_eq_zero_add' ENNReal.summable]
      set T := ∑' m, ENNReal.ofReal (w' (m + 1)) * ENNReal.ofReal (B S (m + 1)) with hT
      have h0 : ENNReal.ofReal (w' 0) * ENNReal.ofReal (B S 0) ≤ 9 * T := by
        have hjensen : B S 0 ≤ B S 1 := by
          have hmemS : MemVectorL2 (openCubeSet (originCube d n)) (H' S) :=
            memVectorL2_rigidPullVec h1 (u.restrict hopen hsub).grad_memVectorL2
          have h :=
            vecNormSq_cubeAverageVec_le_descendantsAverage_vecNormSq_cubeAverageVec_one_of_memLp
            (originCube d n) (H' S) (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
              unfold MemVectorL2 volumeMeasureOn at hmemS ⊢
              rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]))
          have h0' : B S 0 = vecNormSq (cubeAverageVec (originCube d n) (H' S)) := by
            simp [hB, cubeBesovNegativeVectorDepthAverage, descendantsAverage]
          rw [h0']
          exact h
        have hww : w' 0 ≤ 9 * w' 1 := by
          have h : w' 0 = (3 : ℝ) ^ (2 * (1 - σ)) * w' 1 := by
            simp only [hw']
            rw [← Real.rpow_add three_pos]
            congr 1
            push_cast
            ring
          rw [h]
          refine mul_le_mul_of_nonneg_right ?_ (hw'0 1)
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
            (show 2 * (1 - σ) ≤ ((2 : ℕ) : ℝ) by push_cast; linarith)).trans_eq ?_
          rw [Real.rpow_natCast]
          norm_num
        have h9 : (9 : ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
        calc ENNReal.ofReal (w' 0) * ENNReal.ofReal (B S 0)
            ≤ ENNReal.ofReal (9 * w' 1) * ENNReal.ofReal (B S 1) := by gcongr
          _ = 9 * (ENNReal.ofReal (w' 1) * ENNReal.ofReal (B S 1)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ← h9, mul_assoc]
          _ ≤ 9 * T := mul_le_mul_right (ENNReal.le_tsum
              (f := fun m ↦ ENNReal.ofReal (w' (m + 1)) * ENNReal.ofReal (B S (m + 1))) 0) _
      calc ENNReal.ofReal (w' 0) * ENNReal.ofReal (B S 0) + T ≤ 9 * T + T :=
            add_le_add h0 le_rfl
        _ = ENNReal.ofReal 10 * T := by
            rw [show ENNReal.ofReal 10 = 9 + 1 by norm_num, add_mul, one_mul]
    -- average over the centres
    set C := ScalarOverlap.centersAtDepth Q j with hC
    have hCne : C.card ≠ 0 := ScalarOverlap.centersAtDepth_card_ne_zero Q j
    have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hCne)
    have hcav : ∀ F : TriadicCube d → ℝ, (∀ S, 0 ≤ F S) →
        ENNReal.ofReal (ScalarOverlap.centersAverage Q j F) =
          ENNReal.ofReal (C.card : ℝ)⁻¹ * ∑ S ∈ C, ENNReal.ofReal (F S) := fun F hF ↦ by
      rw [ScalarOverlap.centersAverage, ← hC]
      change ENNReal.ofReal ((C.card : ℝ)⁻¹ * ∑ S ∈ C, F S) = _
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hCpos.le),
        ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hF S]
    have hG : MemVectorL2 (openCubeSet Q) u.grad := u.grad_memVectorL2
    have hmean : ∀ m : ℕ, ENNReal.ofReal (C.card : ℝ)⁻¹ *
        ∑ S ∈ C, ENNReal.ofReal (B S (m + 1)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal (A (j + (m + 1))) := by
      intro m
      rw [← hcav (fun S ↦ B S (m + 1)) (fun S ↦ hB0 S _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (centersAverage_depthAverage_le l j (m + 1) (by lia) u.grad hG)
    have havg : ENNReal.ofReal (cubeBesovOverlapDepthAverage Q 2 v j) ≤
        ENNReal.ofReal (K1 * 10 * (3 : ℝ) ^ d) *
          ∑' m, ENNReal.ofReal (w' (m + 1)) * ENNReal.ofReal (A (j + (m + 1))) := by
      rw [cubeBesovOverlapDepthAverage, ENNReal.toReal_ofNat,
        hcav _ (fun S ↦ Real.rpow_nonneg (cubeBesovOverlapOscillation_nonneg _ _ _) _)]
      refine (mul_le_mul_right (Finset.sum_le_sum hS) _).trans ?_
      rw [← Finset.mul_sum, mul_left_comm, ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable,
        ← ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := K1 * 10) (by positivity), mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
      refine (mul_le_mul_right (hmean m) _).trans_eq ?_
      ring
    have hshift : (∑' m, ENNReal.ofReal (w' (m + 1)) * ENNReal.ofReal (A (j + (m + 1)))) ≤ E := by
      have h : ∀ m, w' (m + 1) = w (j + (m + 1)) := fun m ↦ by
        simp only [hw', hw, hn]
        congr 2
        push_cast
        ring
      simp only [h]
      rw [hEsum]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun m : ℕ ↦ j + (m + 1)) (fun a b hab ↦ by simpa using hab)
        (fun k ↦ ENNReal.ofReal (w k) * ENNReal.ofReal (A k))
    have hweight : cubeBesovOverlapDepthSeminorm Q t 2 v j ^ (2 : ℝ) =
        (3 : ℝ) ^ (-(2 * t) * (n : ℝ)) * cubeBesovOverlapDepthAverage Q 2 v j := by
      have hnn : 0 ≤ cubeBesovOverlapDepthAverage Q 2 v j :=
        cubeBesovOverlapDepthAverage_nonneg _ _ _ _
      have hscale : cubeScaleFactor Q / (3 : ℝ) ^ j = (3 : ℝ) ^ n := by
        rw [hn, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
        rfl
      rw [cubeBesovOverlapDepthSeminorm, cubeBesovOverlapDepthWeight, cubeBesovDepthWeight, hscale,
        ENNReal.toReal_ofNat, Real.mul_rpow (Real.rpow_nonneg (zpow_nonneg zero_le_three _) _)
          (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        ← Real.rpow_mul (zpow_nonneg zero_le_three _), ← Real.rpow_intCast,
        ← Real.rpow_mul three_pos.le]
      norm_num
      left
      congr 1
      ring
    rw [hweight, ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _)]
    refine (mul_le_mul_right (havg.trans (mul_le_mul_right hshift _)) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _)]
    congr 2
    have hqj : q ^ j = (3 : ℝ) ^ (-(2 * (σ - t)) * j) := by
      rw [hq, ← Real.rpow_mul_natCast three_pos.le]
    have hsq : ((3 : ℝ) ^ (σ * n)) ^ 2 = (3 : ℝ) ^ (2 * σ * n) := by
      rw [← Real.rpow_mul_natCast three_pos.le]
      congr 1
      push_cast
      ring
    have hcomb : (3 : ℝ) ^ (-(2 * t) * (n : ℝ)) * (3 : ℝ) ^ (2 * σ * n) =
        (3 : ℝ) ^ (2 * (σ - t) * l) * (3 : ℝ) ^ (-(2 * (σ - t)) * j) := by
      rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      rw [hn]
      push_cast
      ring
    rw [hM, hK1, hqj, mul_pow, hsq]
    linear_combination ((C₀ * σ⁻¹) ^ 2 * 10 * (3 : ℝ) ^ d) * hcomb
  -- sum over the depths
  have hpartial : ∀ N : ℕ, ENNReal.ofReal
      (cubeBesovOverlapPartialSeminorm Q t 2 2 N v ^ (2 : ℝ)) ≤
        ENNReal.ofReal (L ^ 2 * (3 : ℝ) ^ (2 * (σ - t) * l)) * E := by
    intro N
    have hnn : ∀ j, 0 ≤ cubeBesovOverlapDepthSeminorm Q t 2 v j ^ (2 : ℝ) := fun j ↦ by
      rw [Real.rpow_two]
      exact sq_nonneg _
    have hroot : cubeBesovOverlapPartialSeminorm Q t 2 2 N v ^ (2 : ℝ) =
        ∑ j ∈ Finset.range (N + 1), cubeBesovOverlapDepthSeminorm Q t 2 v j ^ (2 : ℝ) := by
      rw [cubeBesovOverlapPartialSeminorm]
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ hnn j)]
      norm_num
    rw [hroot, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j]
    refine (Finset.sum_le_sum fun j _ ↦ hdepth j).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have h3 : 0 ≤ M * (3 : ℝ) ^ (2 * (σ - t) * l) :=
      mul_nonneg hM0.le (Real.rpow_nonneg three_pos.le _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg h3 (pow_nonneg hq0.le _),
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom : ∑ j ∈ Finset.range (N + 1), q ^ j ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _
        fun j _ ↦ pow_nonneg hq0.le _
    have hL2 : L ^ 2 = M * (1 - q)⁻¹ :=
      Real.sq_sqrt (mul_nonneg hM0.le (inv_nonneg.2 (by linarith)))
    refine (mul_le_mul_of_nonneg_left hgeom h3).trans_eq ?_
    rw [hL2]
    ring
  have hgag := Gagliardo.gagliardo_rpow_le_iSup_partialSeminorm Q ht.le (htσ.trans hσ).le
    (p := 2) one_le_two ENNReal.ofNat_ne_top hv hvL2
  rw [ENNReal.toReal_ofNat, ← hKd] at hgag
  have hfinal : Gagliardo.cubeGagliardoESeminorm Q t 2 v ^ 2 ≤
      (Kd * ENNReal.ofReal (L * (3 : ℝ) ^ ((σ - t) * l)) *
        besovNegSeminorm (1 - σ) 1 0 l u.grad) ^ 2 := by
    have h := hgag.trans (mul_le_mul_right (iSup_le hpartial) _)
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
    have hsq : (L * (3 : ℝ) ^ ((σ - t) * l)) ^ 2 = L ^ 2 * (3 : ℝ) ^ (2 * (σ - t) * l) := by
      rw [mul_pow, ← Real.rpow_mul_natCast three_pos.le]
      congr 2
      push_cast
      ring
    rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (by positivity), hsq, ← hE, mul_assoc]
    exact h
  have hgag' := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hfinal
  rw [hfr]
  refine (fracSeminorm_single_le_cubeGagliardo Q ht.le hv).trans (hgag'.trans ?_)
  refine mul_le_mul_left ?_ _
  rw [show (Kd.toReal + 1) * L * (3 : ℝ) ^ ((σ - t) * l) =
      (Kd.toReal + 1) * (L * (3 : ℝ) ^ ((σ - t) * l)) by ring,
    ENNReal.ofReal_mul (p := Kd.toReal + 1) (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hKdt]
  exact le_self_add

/-- `𝔥_t(u;Q) ≤ C 3^{(σ-t)l} [∇u]_{B^{σ-1}_{2,2}(Q)}` on `Q = R(x + □_l)`, for `0 < t < σ < 1`
(ABK26 Lemma C.2 and (C.3), in the form AZ uses at `12:212` and `13:83`). -/
theorem exists_fracSeminorm_le_besovNegSeminorm_grad (d : ℕ) [NeZero d] {t σ : ℝ}
    (ht : 0 < t) (htσ : t < σ) (hσ : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (u : H1Function (rotCube R x l)),
        fracSeminorm t (rotCube R x l) (fun y ↦ Pi.single 0 (u.toFun y)) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((σ - t) * l)) *
            besovNegSeminorm (1 - σ) R x l u.grad := by
  obtain ⟨C, hC, H⟩ := exists_fracSeminorm_le_besovNegSeminorm_origin d ht htσ hσ
  refine ⟨C, hC, fun R hR x l u ↦ ?_⟩
  have h := H l (H1Function.rigidPull hR x l u)
  have hgrad : (H1Function.rigidPull hR x l u).grad = rigidPullVec R x u.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  rw [hgrad, besovNegSeminorm_rigidPullVec hR (1 - σ) x l u.grad_memVectorL2] at h
  refine le_trans (le_of_eq ?_) h
  -- rotate the field `u e₀` so that its pull-back is `u^{R,x} e₀`
  set g : Vec d → Vec d := fun z ↦ matVecMul R (Pi.single 0 (u.toFun z)) with hg
  have hpull : rigidPullVec R x g =
      fun y ↦ Pi.single 0 ((H1Function.rigidPull hR x l u).toFun y) := by
    funext y
    rw [H1Function.rigidPull_toFun]
    exact matVecMul_transpose_matVecMul hR _
  have hrot : fracSeminorm t (rotCube R x l) (fun y ↦ Pi.single 0 (u.toFun y)) =
      fracSeminorm t (rotCube R x l) g := by
    have hsq : ∀ y z, vecNormSq (g y - g z) =
        vecNormSq ((Pi.single 0 (u.toFun y) : Vec d) - Pi.single 0 (u.toFun z)) := fun y z ↦ by
      have h : g y - g z =
          matVecMul R ((Pi.single 0 (u.toFun y) : Vec d) - Pi.single 0 (u.toFun z)) :=
        (R.mulVec_sub _ _).symm
      rw [h]
      exact vecDot_matVecMul_orthogonal hR _ _
    simp only [fracSeminorm, hsq]
  have h0 := fracSeminorm_rigidPullVec hR t x 0 l g
  rw [add_zero, cube_zero_eq, hpull] at h0
  rw [hrot, h0]

end AnomalousScaling
