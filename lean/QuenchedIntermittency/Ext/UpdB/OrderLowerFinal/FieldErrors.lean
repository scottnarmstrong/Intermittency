module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Canonical
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.FarEvent
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.CubeSplit
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.ScaleComparison
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockErrors
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.CutoffShift

/-! # The errors of the copy on `U_*`

Section 11, Step 6h(1) (`12-order.tex:392`), centred at `0`, `U_* = □_{l+j_d+4}`. If the canonical error of the root
window `□_l` is small and no cube of the far family has a large error, then the field `a_l` has small errors on all
triadic cubes of scale `l` of `U_*`, and `a_0 - (k_0 - k_{i_*})_{U_*}` has a small error on `U_*` for `σ̄_{i_*}`,
`i_* = l + j_d + 4`. The parity of `j_d` is chosen so that the subdivision proceeds by two scales at a time.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open QuenchedIntermittency.OrderLowerCopy QuenchedIntermittency.OrderTiltEvent
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ} [NeZero d]

/-- The error of a cube of scale `l + 2m` is at most `(2 · 9^d)^{m/2}` times the largest error of its
triadic subcubes of scale `l`. -/
theorem homogErrorS_le_of_grid {l : ℤ} {a : CoeffField d} {s σ e : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (he : 0 ≤ e) {U : Set (Vec d)} (ha : IsUniformlyElliptic U a)
    (h : ∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l ⊆ U →
      homogErrorS s 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l a σ ≤ e) (m : ℕ) :
    ∀ z : Fin d → ℤ, cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) (l + 2 * m) ⊆ U →
      homogErrorS s 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) (l + 2 * m) a σ ≤
        Real.sqrt (2 * 3 ^ (d * 2)) ^ m * e := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro z hz
    set x : Vec d := (3 : ℝ) ^ l • fun i ↦ (z i : ℝ) with hx
    set k : ℤ := l + 2 * (m + 1 : ℕ) with hk
    have hk2 : k - 2 = l + 2 * m := by rw [hk]; push_cast; ring
    have hell : IsUniformlyElliptic (rotCube 1 x k) a := by
      rw [compare_rotCube_one]
      exact compare_isUniformlyElliptic_mono ha hz
    set E := Real.sqrt (2 * 3 ^ (d * 2)) ^ m * e with hE
    have hE0 : 0 ≤ E := by positivity
    have hchild : ∀ w ∈ cellIndex d (k - 2) k,
        homogErrorS s 1 (x + (3 : ℝ) ^ (k - 2) • fun i ↦ (w i : ℝ)) (k - 2) a σ ^ 2 ≤ E ^ 2 := by
      intro w hw
      have hsub := perturb_subcube_subset (1 : Mat d) x (show k - 2 ≤ k by lia) hw
      rw [compare_rotCube_one, compare_rotCube_one] at hsub
      have hpt : x + (3 : ℝ) ^ (k - 2) • (fun i ↦ (w i : ℝ)) =
          (3 : ℝ) ^ l • fun i ↦ ((z i + 3 ^ (2 * m) * w i : ℤ) : ℝ) := by
        rw [hx, hk2]
        ext i
        have e1 : (3 : ℝ) ^ (l + 2 * (m : ℤ)) = 3 ^ l * 3 ^ (2 * m) := by
          rw [zpow_add₀ three_ne_zero]
          exact_mod_cast rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1]
        push_cast
        ring
      rw [hpt, hk2] at hsub ⊢
      exact pow_le_pow_left₀ (homogErrorS_nonneg hs ..) (ih _ (hsub.trans hz)) 2
    have h1 := pre_count_cube_error_sq_le_two_generations hR hell hs hσ
    have hfin := finite_cellIndex_of_le (d := d) (show k - 2 ≤ k by lia)
    have hcard : hfin.toFinset.card = 3 ^ (d * 2) := by
      rw [← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by lia)]
      congr 2
      lia
    have hsh (w : Fin d → ℤ) : triadicCubeShift (⟨k - 2, w⟩ : TriadicCube d) =
        (3 : ℝ) ^ (k - 2) • fun i ↦ (w i : ℝ) := funext fun i ↦ by
      simp [triadicCubeShift, cubeScaleFactor, mul_comm]
    have h2 : homogErrorS s 1 x k a σ ^ 2 ≤ 2 * (3 ^ (d * 2) * E ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [sum_descendantsAtScale_originCube (show k - 2 ≤ k by lia),
        finsum_mem_eq_finite_toFinset_sum _ hfin]
      simp only [hsh]
      refine (Finset.sum_le_card_nsmul _ _ _ fun w hw ↦ hchild w (hfin.mem_toFinset.1 hw)).trans_eq ?_
      rw [hcard, nsmul_eq_mul]
      push_cast
      ring
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h2.trans_eq ?_)
    rw [pow_succ (Real.sqrt _), mul_right_comm, ← hE, mul_pow E, Real.sq_sqrt (by positivity)]
    ring

/-- The errors of the near cubes of scale `l`, by the canonical error of the root window at the
radius `r ≥ 0` (`K = 0`). -/
theorem exists_near_error_le (d : ℕ) [NeZero d] {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) (hst : s ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ν γ : ℝ) (σbar : ℤ → ℝ) (l : ℤ), 0 < ν → 0 < σbar l →
      ∀ (r : ℝ), 0 ≤ r → ∀ (ω : ℤ → ShellField d) (e : ℝ), 0 ≤ e →
      canonicalError ν γ σbar (baseWindow d l) l .plus s r ω ≤ ENNReal.ofReal e →
      ∀ x ∈ (baseWindow d l).family .plus l,
        homogErrorS t 1 x l (coeffField ν l ω) (σbar l) ≤ C * e := by
  set D := (1 - (3 : ℝ) ^ (-(2 * t))) / (1 - (3 : ℝ) ^ (-(2 * s))) with hD
  refine ⟨max 1 (Real.sqrt D), le_max_left _ _, ?_⟩
  intro ν γ σbar l hν hσ r hr ω e he hE x hx
  let V := baseWindow d l
  have hfield : canonicalField ν V l .plus ω = coeffField ν l ω := by
    have h0 : (fun y ↦ coeffField ν l ω y - coeffField ν l ω y) = fun _ ↦ (0 : Mat d) :=
      funext fun _ ↦ sub_self _
    have h1 : volumeAverageMat V.bigCube (fun _ ↦ 0 : Vec d → Mat d) = 0 := by
      ext i j
      change volumeAverage V.bigCube (fun _ ↦ (0 : ℝ)) = 0
      simp [volumeAverage]
    funext z
    change coeffField ν l ω z - volumeAverageMat V.bigCube
      (fun y ↦ coeffField ν l ω y - coeffField ν l ω y) = _
    rw [h0, h1, sub_zero]
  have hV : V.error .plus s (coeffField ν l ω) (σbar l) ≤ e := by
    have h1 := (canonicalError_mono_radius ν γ σbar V l .plus s hr ω).trans hE
    rw [canonicalError_zero_radius hν γ V hσ l .plus hs hs' ω, hfield] at h1
    exact (ENNReal.ofReal_le_ofReal_iff he).1 h1
  have hsub : ∀ k, ∀ Q ∈ V.cubeFamily .plus k, Q ⊆ V.nbhd (rhoC d + 3) := by
    rintro k _ ⟨y, hy, rfl⟩
    exact (V.rotCube_family_subset hy).trans (V.nbhd_mono (by unfold rhoC; linarith only))
  have hell := coeffField_isUniformlyElliptic hν l ω (rootNear_isBounded_nbhd V (rhoC d + 3))
  have hsum := (V.ofReal_error .plus hs hs' hell hsub hσ).1
  have hmem : rotCube (1 : Mat d) x l ∈ V.cubeFamily .plus l := ⟨x, hx, rfl⟩
  have h := homogErrorS_sq_le_familyError_sq (V.isWeightedFamily .plus hs hs')
    (V.isSubdivisionClosed (F := .plus) (by decide)) (show l ≤ V.scale + 2 from by
      change l ≤ l + 2; lia) (one_mem _) hmem
    (coeffField_isUniformlyElliptic hν l ω (rotCube_isDomain (one_mem _) x l).2.1) hσ hs hst
    (fun k hk ↦ ite_eq_left (show k ≤ Flavor.plus.top V.scale from hk)) hsum
  have hz : ((V.scale - l : ℤ) : ℝ) = 0 := by
    change ((l - l : ℤ) : ℝ) = 0
    simp
  rw [hz, mul_zero, Real.rpow_zero, mul_one] at h
  have hdisc {t : ℝ} (ht : 0 < t) : 0 < 1 - (3 : ℝ) ^ (-(2 * t)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hD0 : 0 < D := div_pos (hdisc (hs.trans_le hst)) (hdisc hs)
  have hV0 : 0 ≤ V.error .plus s (coeffField ν l ω) (σbar l) := Real.sqrt_nonneg _
  have h2 : homogErrorS t 1 x l (coeffField ν l ω) (σbar l) ≤ Real.sqrt D * e := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans ?_)
    rw [mul_pow, Real.sq_sqrt hD0.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 hV 2) hD0.le
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

/-- The bound of a shell `k > l` on the cube of scale `r = l + N`. -/
theorem qibZetaBound_le (T : ℝ) {l r k : ℤ} {N : ℕ} (hr : r = l + N) (hk : l < k) :
    qibZetaBound T r k ≤ Real.sqrt T * 3 ^ N := by
  unfold qibZetaBound
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hN : (r : ℝ) - k ≤ N := by
    have : r - k ≤ (N : ℤ) := by lia
    exact_mod_cast this
  have h2 : max ((r : ℝ) - k) 0 ≤ N := max_le hN (Nat.cast_nonneg _)
  have h3 : (0 : ℝ) ≤ max ((r : ℝ) - k) 0 := le_max_right _ _
  unfold qibS
  linarith only [h2, h3]

omit [NeZero d] in
/-- The same bound in the normalization of the root windows. -/
private theorem shellSize_le_of_zetaBound {γ T : ℝ} {l r k : ℤ} {N : ℕ} (hr : r = l + N) (hk : l < k)
    {j : ShellField d} (h : countShellSup γ k (cube 0 r) j ≤ ENNReal.ofReal (qibZetaBound T r k)) :
    shellSize γ k (cube 0 r) j ≤ ENNReal.ofReal (Real.sqrt T * 3 ^ N) := by
  have h1 : shellSize γ k (cube 0 r) j = countShellSup γ k (cube 0 r) j := by
    unfold countShellSup shellSize
    simp only [ENNReal.mul_iSup]
    refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [h1]
  exact h.trans (ENNReal.ofReal_le_ofReal (qibZetaBound_le T hr hk))

/-- **The errors of the copy** (`12-order.tex:392`): for a threshold `e₁` depending on `e₀`, `j_d`, `T`, and
small `γ`, the bounds of the shells on `U_*`, the canonical error of the root at most `e₁` and the errors of
the far cubes at most `e₁` give errors at most `e₀` for `a_l` on `□_l` and for `a_0 - (k_0 - k_{i_*})_{U_*}` on
`U_* = □_{i_*}`, `i_* = l + j_d + 4`. -/
theorem exists_copy_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 128) {jd N : ℕ} (hN : jd + 4 = 2 * N) {T e₀ : ℝ} (hT : 1 ≤ T)
    (he₀ : 0 < e₀) :
    ∃ e₁ γ₀ : ℝ, 0 < e₁ ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ l : ℤ, l + jd + 4 ≤ 0 → ∀ (r : ℝ), 0 ≤ r → ∀ ω : ℤ → ShellField d,
      (∀ k, l < k → k ≤ 0 → countShellSup M.gamma k (cube 0 (l + jd + 4)) (ω k) ≤
        ENNReal.ofReal (qibZetaBound T (l + jd + 4) k)) →
      canonicalError M.nu M.gamma (sigmaBar M) (baseWindow d l) l .plus s r ω ≤ ENNReal.ofReal e₁ →
      ω ∉ farEvent M jd l e₁ →
      homogErrorS (1 / 128) 1 0 l (coeffField M.nu l ω) (sigmaBar M l) ≤ e₀ ∧
        homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω 0 (l + jd + 4))
          (sigmaBar M (l + jd + 4)) ≤ e₀ := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_near_error_le d hs (hs'.trans (by norm_num)) hs'
  obtain ⟨C₂, γ₂, hC₂, hγ₂, hcut⟩ := ShellGoodErrors.exists_error_cutoff_le d hd hcstar
    (s := 1 / 128) (by norm_num) (by norm_num)
  obtain ⟨C₃, γ₃, hC₃, hγ₃, htil⟩ := ShellGoodErrors.exists_error_tilde_le d hd hcstar
    (s := 1 / 128) (by norm_num) (by norm_num)
  set G : ℝ := Real.sqrt (2 * 3 ^ (d * 2)) ^ N with hG
  have hG1 : 1 ≤ G := by
    refine one_le_pow₀ (Real.one_le_sqrt.2 ?_)
    have : (1 : ℝ) ≤ 3 ^ (d * 2) := one_le_pow₀ (by norm_num)
    linarith only [this]
  set H : ℝ := Real.sqrt T * 3 ^ (jd + 4) with hH
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hT) (one_le_pow₀ (by norm_num))
  set L : ℝ := ((jd + 4 : ℕ) : ℝ) with hL
  have hL1 : 1 ≤ L := by rw [hL]; exact_mod_cast (show 1 ≤ jd + 4 by lia)
  set P : ℝ := C₃ * (G * C₂) with hP
  have hGC : 1 ≤ G * C₂ := one_le_mul_of_one_le_of_one_le hG1 hC₂
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hC₃ hGC
  have hC₃0 : 0 < C₃ := by linarith only [hC₃]
  have hP0 : 0 < P := by linarith only [hP1]
  have hC₁0 : 0 < C₁ := by linarith only [hC₁]
  set e : ℝ := min e₀ 1 with he
  have he0 : 0 < e := lt_min he₀ one_pos
  have hκ : 0 < e / (4 * P) := by positivity
  obtain ⟨γ₄, hγ₄, h4⟩ := OrderLowerBlock.exists_mul_sqrt_le (7 * L * H) hκ
  refine ⟨e / (4 * P * C₁), min (min γ₂ γ₃) γ₄, by positivity, by positivity, ?_⟩
  intro M γ hM hγ l hl r hr ω hsh hE hfar
  obtain ⟨hγ', hg4⟩ := le_min_iff.1 hγ
  obtain ⟨hg2, hg3⟩ := le_min_iff.1 hγ'
  have hg : M.gamma = γ := hM.1
  rw [hg] at hsh hE
  set S := Real.sqrt γ with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsmall : 7 * L * H * S ≤ e / (4 * P) := h4 γ hg4
  have heP : P * (e / (4 * P)) = e / 4 := by field_simp
  have heP' : e / (4 * P) ≤ e / 4 := by
    have := mul_le_mul_of_nonneg_right hP1 hκ.le
    linarith only [this, heP]
  have he1 : e ≤ 1 := min_le_right _ _
  have hLH : L * H * S ≤ e / (4 * P) := by
    have : 0 ≤ L * H * S := by positivity
    linarith only [this, hsmall]
  have hHS : H * S ≤ L * H * S := by
    have := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ H * S by positivity)
    linarith only [this]
  have hLS : 7 * L * S ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hH1 (show 0 ≤ 7 * L * S by positivity)
    linarith only [this, hsmall, heP', he1]
  have hC₂P : C₂ ≤ P := by
    calc C₂ ≤ G * C₂ := le_mul_of_one_le_left (by linarith only [hC₂]) hG1
      _ ≤ P := le_mul_of_one_le_left (by linarith only [hGC]) hC₃
  have hC₃P : C₃ ≤ P := le_mul_of_one_le_right hC₃0.le hGC
  set i : ℤ := l + jd + 4 with hi
  have hiN : i = l + (jd + 4 : ℕ) := by push_cast; lia
  have hshell (k : ℤ) (h1 : l < k) (h2 : k ≤ 0) :
      shellSize γ k (cube 0 i) (ω k) ≤ ENNReal.ofReal H :=
    shellSize_le_of_zetaBound hiN h1 (hsh k h1 h2)
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hell := coeffField_isUniformlyElliptic M.nu_pos i ω (cube_isDomain (0 : Vec d) i).2.1
  -- the cubes of scale `l`
  have hcell (z : Fin d → ℤ) (hz : cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l ⊆ cube 0 i) :
      homogErrorS (1 / 128) 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l (coeffField M.nu l ω)
        (sigmaBar M l) ≤ e / (4 * P) := by
    have hthr : e / (4 * P * C₁) ≤ e / (4 * P) :=
      div_le_div_of_nonneg_left he0.le (by positivity) (le_mul_of_one_le_right (by positivity) hC₁)
    by_cases hx : ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) ∈ (baseWindow d l).family .plus l
    · refine (hnear M.nu γ (sigmaBar M) l M.nu_pos (hσ l) r hr ω _ (by positivity) hE _ hx).trans_eq ?_
      field_simp
    · have hzc : z ∈ cellIndex d l (l + jd + 4) := by
        have h1 := mem_cube_iff_norm_sub_lt.1
          (hz (show ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) ∈ cube _ l from
            mem_cube_iff_norm_sub_lt.2 (by
              rw [sub_self, norm_zero]
              positivity)))
        rw [sub_zero] at h1
        rw [cellIndex, Set.mem_ofPred, mem_openCubeSet_originCube_iff]
        intro j
        have h2 := (norm_le_pi_norm _ j).trans_lt h1
        rw [Real.norm_eq_abs, abs_lt] at h2
        exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
      exact (not_lt.1 fun h ↦ hfar ⟨_, ⟨⟨z, hzc, rfl⟩, hx⟩, h⟩).trans hthr
  have hcell' (z : Fin d → ℤ) (hz : cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l ⊆ cube 0 i) :
      homogErrorS (1 / 128) 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l (coeffField M.nu i ω)
        (sigmaBar M i) ≤ C₂ * (2 * (e / (4 * P))) := by
    have h1 := hcell z hz
    refine ((hcut M γ hM hg2 (jd + 4) (by lia) hLS H hH1 ?_ ω _ l i i (by lia) (by lia) hz
      fun k h1 h2 ↦ hshell k h1 (h2.trans hl)).1 (h1.trans (by linarith only [heP', he1]))).trans ?_
    · have := mul_le_mul hC₂P hLH (by positivity) hP0.le
      linarith only [this, heP, he1, he0]
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC₂])
      linarith only [h1, hLH]
  -- the cube `U_*`
  have h0 : ((3 : ℝ) ^ l • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
    ext j; simp
  have hsub0 : cube ((3 : ℝ) ^ l • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) l ⊆ cube 0 i := by
    rw [h0]; exact compare_cube_mono _ (by lia)
  have hU : homogErrorS (1 / 128) 1 0 i (coeffField M.nu i ω) (sigmaBar M i) ≤
      G * (C₂ * (2 * (e / (4 * P)))) := by
    have hi2 : l + 2 * (N : ℤ) = i := by lia
    have := homogErrorS_le_of_grid (s := 1 / 128) (by norm_num) (hσ i) (by positivity) hell hcell' N 0
      (by rw [h0, hi2])
    rwa [h0, hi2] at this
  have hU1 : C₃ * (G * (C₂ * (2 * (e / (4 * P))))) = e / 2 := by
    calc _ = 2 * (P * (e / (4 * P))) := by rw [hP]; ring
      _ = _ := by rw [heP]; ring
  have hU2 : G * (C₂ * (2 * (e / (4 * P)))) ≤ 1 := by
    have := le_mul_of_one_le_left (show 0 ≤ G * (C₂ * (2 * (e / (4 * P)))) by positivity) hC₃
    linarith only [this, hU1, he1]
  have hC₃H : C₃ * (H * S) ≤ e / 4 := by
    have := mul_le_mul hC₃P (hHS.trans hLH) (by positivity) hP0.le
    linarith only [this, heP]
  constructor
  · have := hcell 0 hsub0
    rw [h0] at this
    exact this.trans (by linarith only [heP', min_le_left e₀ 1, he0, he])
  · refine (htil M γ hM hg3 H (by linarith only [hH1]) (by linarith only [hC₃H, he1]) ω i 0 hl
      (fun k h1 h2 ↦ hshell k (by lia) h2) (hU.trans hU2)).trans ?_
    have := mul_le_mul_of_nonneg_left hU hC₃0.le
    linarith only [this, hU1, hC₃H, min_le_left e₀ 1, he0, he]

end QuenchedIntermittency.OrderLowerFinal
