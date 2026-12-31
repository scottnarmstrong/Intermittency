module

public import AnomalousScaling.Prelim.CountGeo.Family
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.HomogDet.Besov
import Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverDepth
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometry

/-!
# The Whitney bound `(e.pre.whitney)`

AZ, proof of Lemma `l.pre.count`, Step 1 (`sections/05-preliminaries.tex:243-249`): a triadic
subcube `Q₀` of `U_l(x)` is subdivided until the cubes are far from `x` relative to their size, and
`𝔍(Q₀)` is bounded by the weighted maxima of `𝔍` over the stopped cubes, which lie in the families
`𝒲_{ι,l'}`, `ι ≤ l`. The rotated statement is proved directly, for every field uniformly elliptic
on `R U_l(x)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02 Filter
open Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverInternal
  (normalizedBlockResponseMax_le_descendantsAverage)
open scoped Pointwise ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

/-! ### The stopping-time subdivision -/

/-- The cubes at depth `n` below `P` none of whose strict ancestors is stopped. -/
noncomputable def countGeoCand (far : TriadicCube d → Prop) [DecidablePred far]
    (P : TriadicCube d) : ℕ → Finset (TriadicCube d)
  | 0 => {P}
  | n + 1 => ((countGeoCand far P n).filter fun Q ↦ ¬far Q).biUnion childCubes

theorem countGeoCand_subset (far : TriadicCube d → Prop) [DecidablePred far]
    (P : TriadicCube d) : ∀ n, countGeoCand far P n ⊆ descendantsAtDepth P n
  | 0 => subset_rfl
  | n + 1 => Finset.biUnion_subset_biUnion_of_subset_left _
      ((Finset.filter_subset _ _).trans (countGeoCand_subset far P n))

theorem le_sum_countGeoCand (far : TriadicCube d → Prop) [DecidablePred far]
    (P : TriadicCube d) (f : TriadicCube d → ℝ)
    (hf : ∀ Q, f Q ≤ ((3 : ℝ) ^ d)⁻¹ * ∑ Q' ∈ childCubes Q, f Q') (n : ℕ) :
    f P ≤ (∑ m ∈ Finset.range (n + 1),
        (((3 : ℝ) ^ d)⁻¹) ^ m * ∑ Q ∈ (countGeoCand far P m).filter far, f Q) +
      (((3 : ℝ) ^ d)⁻¹) ^ n * ∑ Q ∈ (countGeoCand far P n).filter (fun Q ↦ ¬far Q), f Q := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, one_mul, Finset.sum_filter_add_sum_filter_not]
    simp [countGeoCand]
  | succ n ih =>
    refine ih.trans ?_
    rw [Finset.sum_range_succ _ (n + 1), add_assoc, ← mul_add,
      Finset.sum_filter_add_sum_filter_not]
    refine add_le_add le_rfl ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun Q _ ↦ hf Q).trans_eq ?_
    rw [← Finset.mul_sum, countGeoCand, Finset.sum_biUnion]
    exact fun Q _ Q' _ h ↦ disjoint_childCubes_of_ne h

/-! ### Cubes in the frame of `U_l(x)` -/

theorem cube_add_eq_vadd_openCubeSet (x₀ : Vec d) (P : TriadicCube d) :
    cube (x₀ + (3 : ℝ) ^ P.scale • fun i ↦ (P.index i : ℝ)) P.scale = x₀ +ᵥ openCubeSet P := by
  rw [openCubeSet_eq_cube, cube, cube, vadd_vadd]

/-- The cubes `w + 3^k z + □_k`, `z ∈ 3^k ℤ^d ∩ □_l`, of `𝒬_k` lie in `w + □_l`. -/
theorem cube_add_cell_subset (w : Vec d) {k l : ℤ} (hk : k ≤ l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k l) :
    cube (w + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ⊆ cube w l :=
  (cube_cellPartition hk w).2.1 z hz

theorem countGeo_coarseJ_cell [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x₀ : Vec d} {l : ℤ} {b : CoeffField d}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F l (rigidPull R x₀ b)) {P : TriadicCube d}
    {k : ℤ} (hk : k ≤ l) (hP : P ∈ descendantsAtScale (originCube d l) k) {σ : ℝ} (hσ : 0 < σ) :
    coarseJ (rotCube R (x₀ + (3 : ℝ) ^ P.scale • fun i ↦ (P.index i : ℝ)) P.scale) b σ =
      Ch02.normalizedBlockResponseMax P F (σ • (1 : Mat d)) := by
  rw [rotCube, cube_add_eq_vadd_openCubeSet, coarseJ_image_rigid hR,
    normalizedBlockResponseMax_eq_coarseJ F _ hσ, coarseJ_congr_ae (hF.coeffOn_aeeq hk hP)]

/-! ### The bound -/

/-- **`(e.pre.whitney)`** (`05:246`): for a triadic subcube `Q₀ = R(w + □_r)` of `R U_l(x)`,
`𝔍(Q₀;b,σ) ≤ C ∑_{l' ≤ r} 3^{-d(r-l')} max {𝔍(Q;b,σ) : Q ⊆ Q₀, Q ∈ ⋃_{ι ≤ l} 𝒲_{ι,l'}}`
(here `l' = r - n`). -/
theorem pre_whitney (d : ℕ) [NeZero d] (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Finset ℤ) (x : Vec d) (l r : ℤ), r ≤ l → ∀ z ∈ cellIndex d r l,
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ b : CoeffField d,
        IsUniformlyElliptic (rotCube R (pathCentre T l x) l) b → ∀ σ : ℝ, 0 < σ →
          let w := pathCentre T l x + (3 : ℝ) ^ r • fun i ↦ (z i : ℝ)
          ENNReal.ofReal (coarseJ (rotCube R w r) b σ) ≤
            ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * n))) *
              ⨆ (y : Vec d) (_ : cube y (r - n) ⊆ cube w r)
                (_ : ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι (r - n)),
                ENNReal.ofReal (coarseJ (rotCube R y (r - n)) b σ) := by
  have hCd0 : 0 < Cd := lt_of_lt_of_le (by norm_num) hCd
  set N : ℕ := ⌈Cd + 1 / 2⌉₊ with hN
  set B : ℕ := (2 * N + 1) ^ d with hB
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨((3 ^ d * B : ℕ) : ℝ), ?_, fun T x l r hr z hz R hR b hb σ hσ ↦ ?_⟩
  · exact_mod_cast Nat.mul_pos (Nat.pow_pos three_pos) hB1
  classical
  intro w
  set x₀ := pathCentre T l x with hx₀
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR hb)
  set F := cubeFamily l (rigidPull R x₀ b) with hFdef
  set f : TriadicCube d → ℝ := fun Q ↦ Ch02.normalizedBlockResponseMax Q F (σ • (1 : Mat d))
    with hfdef
  set P₀ : TriadicCube d := ⟨r, z⟩ with hP₀def
  set a : ℕ := (l - r).toNat with ha
  have har : (a : ℤ) = l - r := Int.toNat_of_nonneg (sub_nonneg.2 hr)
  have hP₀s : P₀ ∈ descendantsAtScale (originCube d l) r :=
    mem_descendantsAtScale_of_cellIndex hr hz
  have hP₀ : P₀ ∈ descendantsAtDepth (originCube d l) a := by
    rwa [descendantsAtScale_eq_descendantsAtDepth (originCube d l) hr] at hP₀s
  -- a cube at depth `m` below `P₀`
  have hdesc : ∀ (m : ℕ), ∀ c ∈ descendantsAtDepth P₀ m,
      c ∈ descendantsAtScale (originCube d l) (r - m) ∧ c.scale = r - m := by
    intro m c hc
    have hm : r - (m : ℤ) ≤ l := by lia
    have h : c ∈ descendantsAtScale (originCube d l) (r - m) := by
      rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) hm,
        show ((originCube d l).scale - (r - m)).toNat = a + m by
          change (l - (r - m)).toNat = a + m
          lia]
      exact mem_descendantsAtDepth_add_local hP₀ hc
    exact ⟨h, Algsuperdiff.Section4.Provider.Annular.scale_eq_of_mem_descendantsAtScale_originCube
      hm h⟩
  set far : TriadicCube d → Prop := fun c ↦
    ∀ v ∈ cube (x₀ + (3 : ℝ) ^ c.scale • fun i ↦ (c.index i : ℝ)) c.scale,
      Cd * (3 : ℝ) ^ c.scale ≤ ‖v - x‖ with hfar
  have hsubadd : ∀ Q, f Q ≤ ((3 : ℝ) ^ d)⁻¹ * ∑ Q' ∈ childCubes Q, f Q' := fun Q ↦ by
    have h := normalizedBlockResponseMax_le_descendantsAverage Q 1 F (σ • (1 : Mat d))
    simpa only [descendantsAverage, descendantsAtDepth_one, childCubes_card, Nat.cast_pow,
      Nat.cast_ofNat] using h
  have hf0 : ∀ Q, 0 ≤ f Q := fun Q ↦ by
    simp only [hfdef, normalizedBlockResponseMax_eq_coarseJ F Q hσ, coarseJ_nonneg]
  -- boundedly many cubes of each scale are not stopped
  have hlive : ∀ m : ℕ, ((countGeoCand far P₀ m).filter fun c ↦ ¬far c).card ≤ B := by
    intro m
    obtain ⟨s, hs, hsm⟩ := exists_finset_lattice_near x₀ x
      (zpow_pos (three_pos (α := ℝ)) (r - m)) N
    rw [hB, ← hs]
    refine Finset.card_le_card_of_injOn TriadicCube.index (fun c hc ↦ ?_) (fun c hc c' hc' h ↦ ?_)
    · obtain ⟨hc, hnf⟩ := Finset.mem_filter.1 hc
      have hcs := (hdesc m c (countGeoCand_subset far P₀ m hc)).2
      simp only [hfar, not_forall, not_le] at hnf
      obtain ⟨v, hv, hlt⟩ := hnf
      rw [mem_cube_iff_norm_sub_lt] at hv
      rw [hcs] at hv hlt
      refine hsm _ ?_
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        (x₀ + (3 : ℝ) ^ (r - m) • fun i ↦ (c.index i : ℝ)) v x
      rw [norm_sub_rev _ v] at h1
      have h2 : (3 : ℝ) ^ (r - m) * (Cd + 1 / 2) ≤ (3 : ℝ) ^ (r - m) * N :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (zpow_nonneg (by norm_num) _)
      linarith only [h1, h2, hv, hlt]
    · have h1 := (hdesc m c (countGeoCand_subset far P₀ m (Finset.mem_filter.1 hc).1)).2
      have h2 := (hdesc m c' (countGeoCand_subset far P₀ m (Finset.mem_filter.1 hc').1)).2
      cases c
      cases c'
      simp_all
  have hstop : ∀ m : ℕ, ((countGeoCand far P₀ m).filter far).card ≤ 3 ^ d * B := by
    intro m
    refine (Finset.card_filter_le _ _).trans ?_
    cases m with
    | zero => exact Nat.mul_pos (Nat.pow_pos three_pos) hB1
    | succ m =>
      refine Finset.card_biUnion_le.trans ?_
      simp only [childCubes_card, Finset.sum_const, smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hlive m)
  set S : ℕ → ℝ≥0∞ := fun n ↦ ⨆ (y : Vec d) (_ : cube y (r - n) ⊆ cube w r)
    (_ : ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι (r - n)),
    ENNReal.ofReal (coarseJ (rotCube R y (r - n)) b σ) with hSdef
  -- the stopped cubes belong to the Whitney families
  have hS : ∀ m : ℕ, ∀ c ∈ (countGeoCand far P₀ m).filter far, ENNReal.ofReal (f c) ≤ S m := by
    intro m c hc
    obtain ⟨hc, hcfar⟩ := Finset.mem_filter.1 hc
    have hcP := countGeoCand_subset far P₀ m hc
    obtain ⟨hcd, hcs⟩ := hdesc m c hcP
    have hm : r - (m : ℤ) ≤ l := by lia
    set y := x₀ + (3 : ℝ) ^ c.scale • fun i ↦ (c.index i : ℝ) with hy
    have hycube : cube y (r - m) = x₀ +ᵥ openCubeSet c := by
      rw [← hcs, hy, cube_add_eq_vadd_openCubeSet]
    have h1 : cube y (r - m) ⊆ cube w r := by
      rw [hycube, show cube w r = x₀ +ᵥ openCubeSet P₀ from cube_add_eq_vadd_openCubeSet x₀ P₀]
      exact Set.vadd_set_mono (openCubeSet_subset_of_mem_descendantsAtDepth hcP)
    have h2 : ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι (r - m) := by
      refine exists_mem_whitneyCentres hCd0 ?_ ?_ ?_
      · rw [hy, hcs]
        exact pathCentre_add_mem_pathLattice T x hm _
      · rw [hycube]
        refine Set.vadd_set_mono (openCubeSet_subset_of_mem_descendantsAtDepth
          (n := a + m) (mem_descendantsAtDepth_add_local hP₀ hcP))
      · rw [← hcs]
        exact hcfar
    refine le_iSup_of_le y (le_iSup_of_le h1 (le_iSup_of_le h2 (le_of_eq ?_)))
    rw [← hcs, countGeo_coarseJ_cell hR hF hm hcd hσ]
  have hmain : ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1),
          ENNReal.ofReal ((((3 : ℝ) ^ d)⁻¹) ^ m * ∑ c ∈ (countGeoCand far P₀ m).filter far, f c) ≤
        ENNReal.ofReal ((3 ^ d * B : ℕ) : ℝ) *
          ∑' m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * m))) * S m := by
    intro n
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (ENNReal.sum_le_tsum _)
    have h3 : (((3 : ℝ) ^ d)⁻¹) ^ m = (3 : ℝ) ^ (-((d : ℤ) * m)) := by
      rw [zpow_neg, zpow_mul, zpow_natCast, zpow_natCast, inv_pow]
    rw [h3, ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _),
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hf0 c, mul_left_comm]
    refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ _ (hS m)).trans ?_) _
    rw [nsmul_eq_mul, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast hstop m) _
  -- the contribution of the cubes which are not yet stopped tends to zero
  set g : ℕ → ℝ := fun n ↦
    sSup ((fun Q ↦ coarseJ Q b σ) '' triadicSubcubes R x₀ l (l - n)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦
    Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..)
  have hq : (0 : ℝ) < 1 - (3 : ℝ) ^ (-(2 * (1 / 4) : ℝ)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hgt : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (-(2 * (1 / 4)) * (n : ℝ)) * g n) atTop (𝓝 0) := by
    have h := (hasSum_homogErrorS_sq hR hb (s := 1 / 4) (by norm_num) hσ).summable
    have h' := h.tendsto_atTop_zero.const_mul (1 - (3 : ℝ) ^ (-(2 * (1 / 4) : ℝ)))⁻¹
    rw [mul_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [hg, mul_assoc, inv_mul_cancel_left₀ hq.ne']
  set rem : ℕ → ℝ := fun n ↦
    (((3 : ℝ) ^ d)⁻¹) ^ n * ∑ c ∈ (countGeoCand far P₀ n).filter (fun c ↦ ¬far c), f c with hrem
  have hrem0 : Tendsto rem atTop (𝓝 0) := by
    have hlim := (((tendsto_add_atTop_iff_nat a).2 hgt).const_mul
      ((B : ℝ) * (3 : ℝ) ^ (2 * (1 / 4) * (a : ℝ))))
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ ↦ hf0 c)) (fun n ↦ ?_) hlim
    have hn : l - ((n + a : ℕ) : ℤ) = r - n := by push_cast; lia
    have hfg : ∀ c ∈ (countGeoCand far P₀ n).filter (fun c ↦ ¬far c), f c ≤ g (n + a) := by
      intro c hc
      have hcd := (hdesc n c (countGeoCand_subset far P₀ n (Finset.mem_filter.1 hc).1)).1
      have hle : l - ((n + a : ℕ) : ℤ) ≤ l := by lia
      rw [← hn] at hcd
      simp only [hg, sSup_coarseJ_triadicSubcubes hR hF hle hσ]
      exact normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale F _ hcd
    have hsum : ∑ c ∈ (countGeoCand far P₀ n).filter (fun c ↦ ¬far c), f c ≤ B * g (n + a) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hfg).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlive n) (hg0 _)
    have hpow : (((3 : ℝ) ^ d)⁻¹) ^ n ≤ (3 : ℝ) ^ (2 * (1 / 4) * (a : ℝ)) *
        (3 : ℝ) ^ (-(2 * (1 / 4)) * ((n + a : ℕ) : ℝ)) := by
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
      rw [← Real.rpow_add three_pos, inv_pow, ← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have : (n : ℝ) ≤ d * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hd
      linarith only [this, Nat.cast_nonneg (α := ℝ) n]
    refine (mul_le_mul hpow hsum (Finset.sum_nonneg fun c _ ↦ hf0 c) (by positivity)).trans_eq ?_
    ring
  have hP₀J : coarseJ (rotCube R w r) b σ = f P₀ :=
    countGeo_coarseJ_cell hR hF hr hP₀s hσ
  rw [hP₀J]
  have hlim := (ENNReal.tendsto_ofReal hrem0).const_add
    (ENNReal.ofReal ((3 ^ d * B : ℕ) : ℝ) *
      ∑' m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * m))) * S m)
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (le_sum_countGeoCand far P₀ f hsubadd n)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ hf0 c)]
  exact hmain n

end AnomalousScaling
