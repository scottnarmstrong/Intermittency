module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import Homogenization.Besov.Localization
import Homogenization.Besov.Poincare.Projection
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Deterministic.WeakNormInterfaces.Localization
import Homogenization.Deterministic.WeakNormInterfacesComponentwise
import Homogenization.Deterministic.WeakNormInterfacesQTwo

/-!
# Averages and negative seminorms over the triadic subcubes

The facts on `𝒬_k(V)` used in the proof of AZ Lemma `l.fo.propagation`(b)
(`sections/13-first-order.tex:154-164`): the average over `V` is the mean of the averages over the
cubes of `𝒬_k(V)`, and `[F]_{B^{-s}_{2,2}(V)}` is bounded by the seminorms on those cubes, by
Jensen's inequality at the scales above `k`. Also the finiteness of the seminorm of a square
integrable field.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem foProp_average_shift (x w : Vec d) (l : ℤ) (f : Vec d → ℝ) :
    volumeAverage (cube w l) (fun y ↦ f (y + x)) = volumeAverage (cube (x + w) l) f := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have he : ∀ y : Vec d, matVecMul (1 : Mat d) (y + x) = y + x := fun y ↦ Matrix.one_mulVec _
  have h := volumeAverage_comp_rigid h1 x (cube (x + w) l) f
  have hpre := preimage_rigid_rotCube h1 x w l
  rw [compare_rotCube_one] at hpre
  rw [hpre] at h
  simpa only [he] using h

/-- The average over `V = x + □_m` is the mean of the averages over the cubes of `𝒬_k(V)`. -/
theorem foProp_average_cells {x : Vec d} {k m : ℤ} (hk : k ≤ m) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube x m)) :
    volumeAverage (cube x m) f =
      (∑ᶠ z ∈ cellIndex d k m, volumeAverage (cube (x + latticePt k z) k) f) /
        (cellIndex d k m).ncard := by
  set Q := originCube d m with hQ
  have hcube : ∀ R : TriadicCube d, ∀ g : Vec d → ℝ,
      cubeAverage R g = volumeAverage (openCubeSet R) g := fun R g ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hQ0 : openCubeSet Q = cube (0 : Vec d) m := (cube_zero_eq _).symm
  have hint : IntegrableOn (fun y ↦ f (y + x)) (cubeSet Q) := by
    have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have hpre := preimage_rigid_rotCube h1 x 0 m
    rw [add_zero, compare_rotCube_one] at hpre
    have hfun : (fun y : Vec d ↦ matVecMul (1 : Mat d) (y + x)) = fun y ↦ y + x :=
      funext fun y ↦ Matrix.one_mulVec _
    rw [hfun] at hpre
    have h := ((measurePreserving_add_right volume x).integrableOn_comp_preimage
      (MeasurableEquiv.addRight x).measurableEmbedding).2 hf
    rw [hpre, ← hQ0] at h
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact h
  have hD : descendantsAtDepth Q (m - k).toNat = descendantsAtScale Q k := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by exact hk)]
    rfl
  have hsplit :=
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q (m - k).toNat _ hint
  rw [hcube, hQ0, foProp_average_shift, add_zero] at hsplit
  rw [hsplit, descendantsAverage, hD, sum_descendantsAtScale_originCube hk,
    ncard_cellIndex_eq hk, inv_mul_eq_div]
  refine congrArg (· / _) (finsum_mem_congr rfl fun z _ ↦ ?_)
  rw [hcube, openCubeSet_eq_cube, foProp_average_shift]
  rfl

/-- The depth averages of a subcube are those of the centred cube at the translated field. -/
private theorem foProp_depthAverage_translate (k : ℤ) (w : Fin d → ℤ) (G : Vec d → Vec d)
    (j : ℕ) : cubeBesovNegativeVectorDepthAverage ⟨k, w⟩ G j =
      cubeBesovNegativeVectorDepthAverage (originCube d k) (fun y ↦ G (y + latticePt k w)) j := by
  have hR : (⟨k, w⟩ : TriadicCube d) = translateCube w (originCube d k) := by
    refine congrArg (TriadicCube.mk k) (funext fun i ↦ ?_)
    exact (zero_add _).symm
  have hinj : Set.InjOn (translateCube (descendantTranslationShift j w))
      (descendantsAtDepth (originCube d k) j : Set (TriadicCube d)) := by
    intro a _ b _ h
    rw [translateCube, translateCube, TriadicCube.mk.injEq] at h
    have hi : a.index = b.index := funext fun i ↦ add_right_cancel (congrFun h.2 i)
    cases a
    cases b
    exact congrArg₂ TriadicCube.mk h.1 hi
  rw [cubeBesovNegativeVectorDepthAverage, cubeBesovNegativeVectorDepthAverage,
    descendantsAverage, descendantsAverage, hR, descendantsAtDepth_translateCube,
    Finset.card_image_of_injOn hinj, Finset.sum_image hinj]
  refine congrArg _ (Finset.sum_congr rfl fun S hS ↦ congrArg vecNormSq ?_)
  have hscale : S.scale = k - j := scale_eq_sub_of_mem_descendantsAtDepth hS
  have hcentre : ((3 : ℝ) ^ S.scale • fun i ↦
        (((translateCube (descendantTranslationShift j w) S).index i : ℤ) : ℝ)) =
      latticePt k w + (3 : ℝ) ^ S.scale • fun i ↦ (S.index i : ℝ) := by
    funext i
    have h3 : (3 : ℝ) ^ S.scale * (3 : ℝ) ^ j = (3 : ℝ) ^ k := by
      rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ), hscale, sub_add_cancel]
    simp only [translateCube, descendantTranslationShift, latticePt, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linear_combination (w i : ℝ) * h3
  rw [← volumeAverageVec_openCubeSet_eq_cubeAverageVec,
    ← volumeAverageVec_openCubeSet_eq_cubeAverageVec, openCubeSet_eq_cube, openCubeSet_eq_cube,
    show (translateCube (descendantTranslationShift j w) S).scale = S.scale from rfl, hcentre]
  funext i
  exact (foProp_average_shift (latticePt k w) _ S.scale fun y ↦ G y i).symm

private theorem foProp_memLp_pull {x : Vec d} {l : ℤ} {F : Vec d → Vec d}
    (hF : MemVectorL2 (cube x l) F) :
    MemLp (rigidPullVec 1 x F) 2 (normalizedCubeMeasure (originCube d l)) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have h := memVectorL2_rigidPullVec (x := x) (l := l) h1 (g := F) (by rwa [compare_rotCube_one])
  refine memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ ?_
  unfold MemVectorL2 volumeMeasureOn at h ⊢
  rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

private theorem foProp_pull_eq (x : Vec d) (F : Vec d → Vec d) :
    rigidPullVec 1 x F = fun y ↦ F (y + x) := funext fun y ↦ by
  have h : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
  have ht : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  simp only [rigidPullVec, ht, h]

/-- The negative seminorm of a square integrable field is finite. -/
theorem foProp_besovNegSeminorm_ne_top {s : ℝ} (hs : 0 < s) {x : Vec d} {l : ℤ}
    {F : Vec d → Vec d} (hF : MemVectorL2 (cube x l) F) : besovNegSeminorm s 1 x l F ≠ ∞ := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  rw [← besovNegSeminorm_rigidPullVec h1 s x l (by rwa [compare_rotCube_one])]
  have hbdd := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp (originCube d l) hs _
    (foProp_memLp_pull hF)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (besovNegSeminorm_le_of_partial_le s l _ fun N ↦ le_csSup hbdd (Set.mem_range_self N))

/-- **`13:160-164`**: if `[F]_{B^{-s}_{2,2}(Q)} ≤ 3^{sk} β_Q` on the cubes `Q ∈ 𝒬_k(V)`, and the
quadratic mean of the `β_Q` is at most `A`, then
`[F]_{B^{-s}_{2,2}(V)} ≤ (1 - 3^{-2s})^{-1/2} 3^{sm} A`. -/
theorem foProp_besovNegSeminorm_le_of_cells {s : ℝ} (hs : 0 < s) {x : Vec d} {k m : ℤ}
    (hk : k ≤ m) {F : Vec d → Vec d} (hF : MemVectorL2 (cube x m) F)
    (hFc : ∀ z ∈ cellIndex d k m, MemVectorL2 (cube (x + latticePt k z) k) F)
    {β : (Fin d → ℤ) → ℝ} (hβ0 : ∀ z, 0 ≤ β z)
    (hβ : ∀ z ∈ cellIndex d k m,
      besovNegSeminorm s 1 (x + latticePt k z) k F ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * k) * β z))
    {A : ℝ} (hA : 0 ≤ A)
    (hmean : (∑ᶠ z ∈ cellIndex d k m, β z ^ 2) / (cellIndex d k m).ncard ≤ A ^ 2) :
    besovNegSeminorm s 1 x m F ≤ ENNReal.ofReal
      ((3 : ℝ) ^ (s * m) * (Real.sqrt (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ * A)) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  rw [← besovNegSeminorm_rigidPullVec h1 s x m (by rwa [compare_rotCube_one])]
  refine besovNegSeminorm_le_of_partial_le s m _ fun M ↦ ?_
  set G := rigidPullVec 1 x F with hG
  set Q := originCube d m with hQ
  set N := (m - k).toNat with hN
  set q : ℝ := (3 : ℝ) ^ (-(2 * s)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  set D : ℕ → ℝ := fun j ↦ cubeBesovNegativeVectorDepthAverage Q G j with hDdef
  have hterm : ∀ (R : TriadicCube d) (H : Vec d → Vec d) (j : ℕ),
      cubeBesovNegativeVectorDepthSeminorm R s H j ^ 2 =
        q ^ j * cubeBesovNegativeVectorDepthAverage R H j := fun R H j ↦ by
    rw [sq_cubeBesovNegativeVectorDepthSeminorm, Real.rpow_eq_pow, hq,
      ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul_natCast zero_le_three]
    congr 2
    push_cast
    ring
  -- Jensen: the depth averages increase with the depth
  have hmono : Monotone D := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have htower := descendantsAverage_add_eq_descendantsAverage_descendantsAverage Q n 1
      fun R ↦ vecNormSq (cubeAverageVec R G)
    change descendantsAverage Q n _ ≤ descendantsAverage Q (n + 1) _
    rw [htower]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR ↦ ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    refine vecNormSq_cubeAverageVec_le_descendantsAverage_vecNormSq_cubeAverageVec_one_of_memLp
      R G ?_
    exact memLp_on_descendant_of_memLp_generic hR (foProp_memLp_pull hF)
  -- the depth averages below the scale `k` are means over the cubes of `𝒬_k`
  have hD : descendantsAtDepth Q N = descendantsAtScale Q k := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by exact hk)]
    rfl
  set Z := (finite_cellIndex_of_le (d := d) hk).toFinset with hZ
  set n : ℝ := ((cellIndex d k m).ncard : ℝ) with hn
  set E : (Fin d → ℤ) → ℕ → ℝ := fun z j ↦ cubeBesovNegativeVectorDepthAverage (originCube d k)
    (rigidPullVec 1 (x + latticePt k z) F) j with hE
  have htail : ∀ j, D (N + j) = n⁻¹ * ∑ z ∈ Z, E z j := fun j ↦ by
    change descendantsAverage Q (N + j) _ = _
    rw [descendantsAverage_add_eq_descendantsAverage_descendantsAverage, descendantsAverage, hD,
      sum_descendantsAtScale_originCube hk, ← ncard_cellIndex_eq hk,
      finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le (d := d) hk)]
    refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
    change cubeBesovNegativeVectorDepthAverage ⟨k, z⟩ G j = _
    rw [foProp_depthAverage_translate]
    refine congrArg (fun H ↦ cubeBesovNegativeVectorDepthAverage (originCube d k) H j) ?_
    rw [hG, foProp_pull_eq, foProp_pull_eq]
    funext y
    change F (y + latticePt k z + x) = F (y + (x + latticePt k z))
    rw [add_assoc, add_comm (latticePt k z)]
  have hcell : ∀ z ∈ Z, ∑ j ∈ Finset.range (M + 1), q ^ j * E z j ≤ β z ^ 2 := by
    intro z hz
    have hz' : z ∈ cellIndex d k m := (Set.Finite.mem_toFinset _).1 hz
    have h := ofReal_partial_le_besovNegSeminorm s k (rigidPullVec 1 (x + latticePt k z) F) M
    rw [besovNegSeminorm_rigidPullVec h1 s _ k (by rw [compare_rotCube_one]; exact hFc z hz')] at h
    have h' := h.trans (hβ z hz')
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (s * k) := Real.rpow_pos_of_pos three_pos _
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg h3.le (hβ0 z))] at h'
    have h'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_mul_le_mul_left h' h3) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h''
    simpa only [hterm] using h''
  have hn0 : 0 ≤ n⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hβA : n⁻¹ * ∑ z ∈ Z, β z ^ 2 ≤ A ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le (d := d) hk), ← hZ,
      div_eq_inv_mul] at hmean
    exact hmean
  have hEnonneg : ∀ z j, 0 ≤ q ^ j * E z j := fun z j ↦
    mul_nonneg (pow_nonneg hq0.le _) (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _)
  have hDN : D N ≤ A ^ 2 := by
    rw [← add_zero N, htail]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦ ?_) hn0).trans hβA
    have h := Finset.single_le_sum (fun j _ ↦ hEnonneg z j)
      (Finset.mem_range.2 (Nat.succ_pos M))
    rw [pow_zero, one_mul] at h
    exact h.trans (hcell z hz)
  have hlow : ∑ j ∈ Finset.range N, q ^ j * D j ≤ (∑ j ∈ Finset.range N, q ^ j) * A ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      ((hmono (Finset.mem_range.1 hj).le).trans hDN) (pow_nonneg hq0.le _)
  have hhigh : ∑ j ∈ Finset.range (M + 1), q ^ (N + j) * D (N + j) ≤ q ^ N * A ^ 2 := by
    have e : ∑ j ∈ Finset.range (M + 1), q ^ (N + j) * D (N + j) =
        q ^ N * (n⁻¹ * ∑ z ∈ Z, ∑ j ∈ Finset.range (M + 1), q ^ j * E z j) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [htail, pow_add, ← Finset.mul_sum]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) hn0).trans hβA) (pow_nonneg hq0.le _)
  have hgeom : ∑ j ∈ Finset.range (N + 1), q ^ j ≤ (1 - q)⁻¹ :=
    geom_sum_range_le_of_lt_one hq0.le hq1
  have hK : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hq1.le)
  have hsum : ∑ j ∈ Finset.range (M + 1), q ^ j * D j ≤ (1 - q)⁻¹ * A ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_left (M + 1) N)) fun j _ _ ↦
      mul_nonneg (pow_nonneg hq0.le _) (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _)).trans ?_
    rw [Finset.sum_range_add]
    refine (add_le_add hlow hhigh).trans ?_
    rw [← add_mul, ← Finset.sum_range_succ]
    exact mul_le_mul_of_nonneg_right hgeom (sq_nonneg A)
  rw [cubeBesovNegativeVectorPartialSeminormTwo,
    Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hA), mul_pow, Real.sq_sqrt hK]
  simpa only [hterm] using hsum

end AnomalousScaling.FirstOrder
