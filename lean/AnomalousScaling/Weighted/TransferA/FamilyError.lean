module

public import AnomalousScaling.Weighted.TransferA.Subdivision
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Weighted.Defs.Window

/-!
# The error of the family of a canonical error

AZ `sections/08-weighted.tex:417`: `E_∘ = ℰ^{◇,s}_w(a,σ)` is bounded by the errors `ℰ_s` of at most
`C(d)` rotated cubes of the scale of the window.
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- A sum over the triadic subcubes of scale `j` of a cube of scale `k`, with terms at most `M`, is at
most `3 ^ (d (k - j)) M`. -/
theorem finsum_subcubes_le (R : Mat d) (x : Vec d) {j k : ℤ} (hj : j ≤ k) {M : ℝ}
    (hM : 0 ≤ M) {f : Set (Vec d) → ℝ} (h : ∀ Q ∈ triadicSubcubes R x k j, f Q ≤ M) :
    ∑ᶠ Q ∈ triadicSubcubes R x k j, f Q ≤ 3 ^ (d * (k - j).toNat) * M := by
  classical
  set n := (k - j).toNat with hn
  set S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(((3 : ℤ) ^ n - 1) / 2)) (((3 : ℤ) ^ n - 1) / 2)
  have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  have hcard : S.card = 3 ^ (d * n) := by
    have h1 : (((3 : ℤ) ^ n - 1) / 2 + 1 - -(((3 : ℤ) ^ n - 1) / 2)).toNat = 3 ^ n := by
      have h2 : ((3 : ℤ) ^ n - 1) / 2 + 1 - -(((3 : ℤ) ^ n - 1) / 2) = ((3 ^ n : ℕ) : ℤ) := by
        push_cast
        lia
      rw [h2, Int.toNat_natCast]
    simp only [S, Fintype.card_piFinset, Int.card_Icc, h1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm n d]
  set φ : (Fin d → ℤ) → Set (Vec d) :=
    fun z ↦ rotCube R (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) j
  have hsub : triadicSubcubes R x k j ⊆ ↑(S.image φ) := by
    rintro _ ⟨z, hz, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, Fintype.mem_piFinset.2 fun i ↦ ?_, rfl⟩)
    have h3j : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos three_pos _
    have h1 : |((3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) i| < (3 : ℝ) ^ k / 2 := by
      have h := mem_openCubeSet_originCube_iff.1 hz i
      rw [abs_lt]
      constructor <;> linarith only [h.1, h.2]
    have e : (3 : ℝ) ^ k = (3 : ℝ) ^ j * 3 ^ n := by
      rw [← zpow_natCast (3 : ℝ) n, ← zpow_add₀ three_ne_zero, hn,
        Int.toNat_of_nonneg (sub_nonneg.2 hj), add_sub_cancel]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h3j, e, mul_div_assoc] at h1
    have h2 := abs_lt.1 (lt_of_mul_lt_mul_left h1 h3j.le)
    have h3 : -(3 : ℤ) ^ n < 2 * z i := by
      have : -(3 : ℝ) ^ n < 2 * (z i : ℝ) := by linarith only [h2.1]
      exact_mod_cast this
    have h4 : 2 * z i < (3 : ℤ) ^ n := by
      have : 2 * (z i : ℝ) < (3 : ℝ) ^ n := by linarith only [h2.2]
      exact_mod_cast this
    rw [Finset.mem_Icc]
    constructor <;> lia
  have hfin : (triadicSubcubes R x k j).Finite := (Finset.finite_toSet _).subset hsub
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hle : hfin.toFinset.card ≤ 3 ^ (d * n) := by
    refine le_trans (Finset.card_le_card (t := S.image φ) fun Q hQ ↦ ?_)
      (Finset.card_image_le.trans hcard.le)
    exact hsub (hfin.mem_toFinset.1 hQ)
  refine (Finset.sum_le_card_nsmul _ _ M fun Q hQ ↦ h Q (hfin.mem_toFinset.1 hQ)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact_mod_cast hle

/-! ### The error of the family -/

/-- `E_∘ ≤ √2 Σ_Q ℰ_s(Q;a,σ)` over the cubes `Q` of `exists_base_cubes`; the form of `08:417` used
here, with the sum of the errors in place of the sum of their squares. -/
theorem windowError_le_sum_homogErrorS [NeZero d] (w : Window d) (F : Flavor) {s σ : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) (hσ : 0 < σ) {a : CoeffField d}
    (ha : IsUniformlyElliptic (w.nbhd (rhoC d + 3)) a) {T : Finset (Vec d)}
    (hTsub : ∀ y ∈ T, rotCube (w.rot : Mat d) y w.scale ⊆ w.nbhd (rhoC d + 3))
    (hTlow : ∀ k ≤ w.scale, ∀ x ∈ w.family F k, ∃ y ∈ T,
      rotCube (w.rot : Mat d) x k ∈ triadicSubcubes (w.rot : Mat d) y w.scale k)
    (hTup : ∀ k, w.scale < k → ∀ x ∈ w.family F k, ∀ z ∈ cellIndex d w.scale k,
      x + (3 : ℝ) ^ w.scale • (fun i ↦ (z i : ℝ)) ∈ T) :
    w.error F s a σ ≤
      Real.sqrt 2 * ∑ y ∈ T, homogErrorS s (w.rot : Mat d) y w.scale a σ := by
  set R : Mat d := (w.rot : Mat d) with hRdef
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := w.rot.2
  set c := w.scale with hc
  set J : Set (Vec d) → ℝ := fun Q ↦ coarseJ Q a σ with hJ
  set e : Vec d → ℝ := fun y ↦ homogErrorS s R y c a σ with he
  have hA := w.isWeightedFamily F hs hs'
  have hwt := hA.2.2.2.1
  have hell : ∀ y ∈ T, IsUniformlyElliptic (rotCube R y c) a := fun y hy ↦
    perturb_elliptic_restrict ha (hTsub y hy)
  have hJ0 : ∀ Q, 0 ≤ J Q := fun Q ↦ coarseJ_nonneg Q a σ
  have he0 : ∀ y, 0 ≤ e y := fun y ↦ homogErrorS_nonneg hs ..
  set S2 := ∑ y ∈ T, e y ^ 2 with hS2
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun y _ ↦ sq_nonneg _
  -- the weighted maxima of one base cube, which sum to `ℰ_s²`
  set g : Vec d → ℤ → ℝ := fun y k ↦
    scaleWeight s c k * sSup (J '' subcubeFamily R y c k) with hg
  have hg0 : ∀ y k, 0 ≤ g y k := fun y k ↦ by
    refine mul_nonneg ?_ (Real.sSup_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ hJ0 Q)
    unfold scaleWeight
    split_ifs
    exacts [mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith only [hs]))) (Real.rpow_nonneg zero_le_three _), le_rfl]
  have hgsum : ∀ y ∈ T, HasSum (g y) (e y ^ 2) := fun y hy ↦ by
    have hinj : Function.Injective fun n : ℕ ↦ c - (n : ℤ) := fun m n h ↦ by
      simp only at h
      lia
    refine (hinj.hasSum_iff fun k hk ↦ ?_).1
      ((hasSum_homogErrorS_sq hR (hell y hy) hs hσ).congr_fun fun n ↦ ?_)
    · have hkl : ¬k ≤ c := fun hkl ↦ hk ⟨(c - k).toNat, by
        simp only [Int.toNat_of_nonneg (sub_nonneg.2 hkl)]
        lia⟩
      simp only [hg, scaleWeight, ite_eq_right hkl, zero_mul]
    · have hn : c - (n : ℤ) ≤ c := by lia
      simp only [Function.comp, hg, hJ, scaleWeight, subcubeFamily, ite_eq_left hn,
        sub_sub_cancel, Int.cast_natCast]
  have hfinsub : ∀ y k, (J '' subcubeFamily R y c k).Finite := fun y k ↦ by
    refine Set.Finite.image _ ?_
    unfold subcubeFamily
    split_ifs with hk
    · refine ((finite_cellIndex_window (d := d) hk).image
        fun z ↦ rotCube R (y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k).subset ?_
      rintro Q ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · exact Set.finite_empty
  -- the weights above the scale of the window
  set h : ℤ → ℝ := fun k ↦ if c < k then w.errorWeight F s k else 0 with hh
  have hsupp : ∀ k ∉ ({c + 1, c + 2} : Finset ℤ), h k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [hh]
    split_ifs with h1
    · exact ite_eq_right (not_le.2 ((w.top_le F).trans_lt (by lia)))
    · rfl
  have hhsum : Summable h := summable_of_ne_finset_zero hsupp
  have hh1 : ∑' k, h k ≤ 1 := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by lia)]
    set q : ℝ := (3 : ℝ) ^ (2 * s) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) (by linarith only [hs])
    have hq2 : q ^ 2 ≤ 2 := by
      rw [hq, ← Real.rpow_mul_natCast zero_le_three]
      refine (Real.rpow_le_rpow_of_exponent_le (y := 2 * s * (2 : ℕ)) (z := 1 / 2) (by norm_num)
        (by push_cast; linarith only [hs'])).trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      norm_num
    have hle : ∀ n : ℕ, h (c + n) ≤ (1 - q⁻¹) * q ^ n := fun n ↦ by
      have h0 : 0 ≤ (1 - q⁻¹) * q ^ n :=
        mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hq1)) (pow_nonneg (by positivity) _)
      have e1 : (3 : ℝ) ^ (-(2 * s)) = q⁻¹ := Real.rpow_neg zero_le_three _
      have e2 : (3 : ℝ) ^ (-(2 * s) * ((w.scale - (c + n) : ℤ) : ℝ)) = q ^ n := by
        rw [show -(2 * s) * ((w.scale - (c + n) : ℤ) : ℝ) = 2 * s * (n : ℝ) by
          rw [← hc]; push_cast; ring, Real.rpow_mul_natCast zero_le_three]
      simp only [hh, Window.errorWeight, e1, e2]
      split_ifs
      exacts [le_rfl, h0, h0]
    have h1 := hle 1
    have h2 := hle 2
    rw [Nat.cast_one] at h1
    rw [Nat.cast_ofNat] at h2
    refine (add_le_add h1 h2).trans ?_
    have hq0 : q ≠ 0 := (one_pos.trans_le hq1).ne'
    have : (1 - q⁻¹) * q ^ 1 + (1 - q⁻¹) * q ^ 2 = q ^ 2 - 1 := by
      field_simp
      ring
    linarith only [this, hq2]
  set f : ℤ → ℝ := fun k ↦ w.errorWeight F s k * sSup (J '' w.cubeFamily F k) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦
    mul_nonneg (hwt k) (Real.sSup_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ hJ0 Q)
  have hbound : ∀ k, f k ≤ ∑ y ∈ T, g y k + h k * S2 := by
    intro k
    have hgn : 0 ≤ ∑ y ∈ T, g y k := Finset.sum_nonneg fun y _ ↦ hg0 y k
    have hhn : 0 ≤ h k := by
      simp only [hh]
      split_ifs
      exacts [hwt k, le_rfl]
    have hsup : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ w.family F k, J (rotCube R x k) ≤ M) →
        sSup (J '' w.cubeFamily F k) ≤ M := fun M hM H ↦ by
      refine Real.sSup_le ?_ hM
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact H x hx
    rcases le_or_gt k c with hk | hk
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hhn hS20)
      by_cases htop : k ≤ F.top w.scale
      swap
      · simp only [hf, Window.errorWeight, ite_eq_right htop, zero_mul]
        exact hgn
      have hwk : w.errorWeight F s k = scaleWeight s c k :=
        (ite_eq_left htop).trans (ite_eq_left hk).symm
      have h1 : sSup (J '' w.cubeFamily F k) ≤ ∑ y ∈ T, sSup (J '' subcubeFamily R y c k) := by
        have hn : ∀ y ∈ T, 0 ≤ sSup (J '' subcubeFamily R y c k) := fun y _ ↦
          Real.sSup_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ hJ0 Q
        refine hsup _ (Finset.sum_nonneg hn) fun x hx ↦ ?_
        obtain ⟨y, hy, hQ⟩ := hTlow k hk x hx
        refine le_trans ?_ (Finset.single_le_sum hn hy)
        refine le_csSup (hfinsub y k).bddAbove (Set.mem_image_of_mem J ?_)
        rwa [subcubeFamily, ite_eq_left hk]
      refine (mul_le_mul_of_nonneg_left h1 (hwt k)).trans_eq ?_
      rw [Finset.mul_sum, hwk]
    · refine le_add_of_nonneg_of_le hgn ?_
      have hhk : h k = w.errorWeight F s k := ite_eq_left hk
      rw [hhk]
      refine mul_le_mul_of_nonneg_left (hsup S2 hS20 fun x hx ↦ ?_) (hwt k)
      obtain ⟨n, hn⟩ := Int.le.dest hk.le
      have hQsub : rotCube R x k ⊆ w.nbhd (rhoC d + 3) :=
        subset_closure.trans (w.closure_rotCube_family_subset hx)
      have h1 := coarseJ_rotCube_le_average hR (perturb_elliptic_restrict ha hQsub) hσ n
      rw [show k - (n : ℤ) = c by lia] at h1
      have h2 : ∀ Q ∈ triadicSubcubes R x k c, coarseJ Q a σ ≤ S2 := by
        rintro _ ⟨z, hz, rfl⟩
        have hy := hTup k hk x hx z hz
        refine (coarseJ_le_homogErrorS_sq hR (hell _ hy) hs hσ).trans ?_
        exact Finset.single_le_sum (f := fun y ↦ e y ^ 2) (fun y _ ↦ sq_nonneg _) hy
      have h3 := finsum_subcubes_le R x (show c ≤ k by lia) hS20 h2
      rw [show (k - c).toNat = n by lia] at h3
      refine h1.trans ?_
      rw [div_le_iff₀ (pow_pos three_pos _), mul_comm]
      exact h3
  have hRsum : Summable fun k ↦ ∑ y ∈ T, g y k + h k * S2 :=
    (summable_sum fun y hy ↦ (hgsum y hy).summable).add (hhsum.mul_right _)
  have hfsum : Summable f := Summable.of_nonneg_of_le hf0 hbound hRsum
  have htot : ∑' k, f k ≤ 2 * S2 := by
    refine (hfsum.tsum_le_tsum hbound hRsum).trans ?_
    rw [(summable_sum fun y hy ↦ (hgsum y hy).summable).tsum_add (hhsum.mul_right _),
      Summable.tsum_finsetSum fun y hy ↦ (hgsum y hy).summable, tsum_mul_right,
      Finset.sum_congr rfl fun y hy ↦ (hgsum y hy).tsum_eq, ← hS2, two_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left hS20 hh1)
  have hsq : S2 ≤ (∑ y ∈ T, e y) ^ 2 := by
    rw [sq (∑ y ∈ T, e y), Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun y _ ↦ he0 y) hy) (he0 y)
  change Real.sqrt (∑' k, f k) ≤ _
  refine (Real.sqrt_le_sqrt (htot.trans (mul_le_mul_of_nonneg_left hsq zero_le_two))).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (Finset.sum_nonneg fun y _ ↦ he0 y)]

end AnomalousScaling.Weighted
