module

public import AnomalousScaling.Weighted.TransferA.Subdivision
import AnomalousScaling.Weighted.Defs.Window

/-!
# The cubes of the scale of the window

AZ `sections/08-weighted.tex:417`: each cube of the family of a canonical error lies in, or is a
union of, at most `C(d)` rotated cubes of the scale of the window.
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-! ### The cubes of the scale of the window -/

/-- `B(d)`: the centres of the cubes of `𝒜^+_w` lie within `B(d) 3^c` of that of `w`. -/
private noncomputable def transferReach (d : ℕ) : ℝ := (rho2 d + 9) * Real.sqrt d + 1

private theorem transferPlus_index [NeZero d] (w : Window d) (k : ℤ) :
    ∃ S : Finset (Fin d → ℤ),
      S.card ≤ (2 * ⌈transferReach d * (3 : ℝ) ^ w.scale / (3 : ℝ) ^ k⌉₊ + 2) ^ d ∧
      w.family .plus k ⊆ (fun n : Fin d → ℤ ↦ (3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) '' S := by
  set N := ⌈transferReach d * (3 : ℝ) ^ w.scale / (3 : ℝ) ^ k⌉₊ with hN
  refine ⟨Fintype.piFinset fun i ↦ Finset.Icc (⌊w.centre i / (3 : ℝ) ^ k⌋ - N)
    (⌊w.centre i / (3 : ℝ) ^ k⌋ + N + 1), le_of_eq ?_, fun x hx ↦ ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ ↦ show _ = 2 * N + 2 by
      rw [Int.card_Icc]
      lia, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub := w.rotCube_family_subset hx
  obtain ⟨-, ⟨n, rfl⟩, -⟩ := hx
  refine ⟨n, Fintype.mem_piFinset.2 fun i ↦ ?_, rfl⟩
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have h3c : (0 : ℝ) < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
  have hclose : |(3 : ℝ) ^ k * n i - w.centre i| ≤ transferReach d * (3 : ℝ) ^ w.scale := by
    have h0 : matVecMul (w.rot : Mat d) ((3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) ∈
        rotCube (w.rot : Mat d) ((3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) k :=
      Set.mem_image_of_mem _ (rootNear_mem_cube_iff.2 fun i ↦ by simpa using h3k)
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hsub h0
    rw [show ∀ a b, matVecMul (w.rot : Mat d) a - matVecMul (w.rot : Mat d) b =
        matVecMul (w.rot : Mat d) (a - b) from fun a b ↦ (Matrix.mulVec_sub _ a b).symm,
      vecNorm_matVecMul_orthogonal w.rot.2] at hxy
    have h1 : |(3 : ℝ) ^ k * n i - y i| ≤ (rho2 d + 9) * Real.sqrt d * (3 : ℝ) ^ w.scale :=
      ((norm_le_pi_norm _ i).trans
        (Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _)).trans hxy.le
    have h2 := rootNear_mem_cube_iff.1 hy i
    have h3 := abs_sub_le ((3 : ℝ) ^ k * n i) (y i) (w.centre i)
    unfold transferReach
    linarith only [h1, h2, h3, h3c]
  have h1 : |(n i : ℝ) - w.centre i / (3 : ℝ) ^ k| ≤ N := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show (n i : ℝ) - w.centre i / (3 : ℝ) ^ k =
        ((3 : ℝ) ^ k * n i - w.centre i) / (3 : ℝ) ^ k by field_simp,
      abs_div, abs_of_pos h3k]
    exact div_le_div_of_nonneg_right hclose h3k.le
  have h2 := abs_le.1 h1
  have h3 := Int.floor_le (w.centre i / (3 : ℝ) ^ k)
  have h4 := Int.lt_floor_add_one (w.centre i / (3 : ℝ) ^ k)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊w.centre i / (3 : ℝ) ^ k⌋ - N : ℤ) : ℝ) ≤ (n i : ℝ) := by
      push_cast
      linarith only [h2.1, h3]
    exact_mod_cast this
  · have : (n i : ℝ) ≤ ((⌊w.centre i / (3 : ℝ) ^ k⌋ + N + 1 : ℤ) : ℝ) := by
      push_cast
      linarith only [h2.2, h4]
    exact_mod_cast this

/-- At most `C(d)` rotated cubes of the scale of `w` carry all the cubes of `𝒜^◇_w`. -/
theorem exists_base_cubes (d : ℕ) [NeZero d] :
    ∃ N : ℕ, ∀ (w : Window d) (F : Flavor), ∃ T : Finset (Vec d), T.card ≤ N ∧
      (∀ y ∈ T, rotCube (w.rot : Mat d) y w.scale ⊆ w.nbhd (rhoC d + 3)) ∧
      (∀ k ≤ w.scale, ∀ x ∈ w.family F k, ∃ y ∈ T,
        rotCube (w.rot : Mat d) x k ∈ triadicSubcubes (w.rot : Mat d) y w.scale k) ∧
      ∀ k, w.scale < k → ∀ x ∈ w.family F k, ∀ z ∈ cellIndex d w.scale k,
        x + (3 : ℝ) ^ w.scale • (fun i ↦ (z i : ℝ)) ∈ T := by
  classical
  set B := ⌈transferReach d⌉₊ with hB
  refine ⟨(2 * B + 2) ^ d, fun w F ↦ ?_⟩
  have h3c : (0 : ℝ) < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
  have hsubs : ∀ (G : Flavor) (y : Vec d), y ∈ w.family G w.scale →
      rotCube (w.rot : Mat d) y w.scale ⊆ w.nbhd (rhoC d + 3) := fun G y hy ↦
    subset_closure.trans (w.closure_rotCube_family_subset hy)
  have hplus : F ≠ .cor → ∃ T : Finset (Vec d), T.card ≤ (2 * B + 2) ^ d ∧
      (∀ y ∈ T, rotCube (w.rot : Mat d) y w.scale ⊆ w.nbhd (rhoC d + 3)) ∧
      (∀ k ≤ w.scale, ∀ x ∈ w.family F k, ∃ y ∈ T,
        rotCube (w.rot : Mat d) x k ∈ triadicSubcubes (w.rot : Mat d) y w.scale k) ∧
      ∀ k, w.scale < k → ∀ x ∈ w.family F k, ∀ z ∈ cellIndex d w.scale k,
        x + (3 : ℝ) ^ w.scale • (fun i ↦ (z i : ℝ)) ∈ T := fun hF ↦ by
    have hle : ∀ k, w.family F k ⊆ w.family .plus k := fun k ↦ by
      cases F
      exacts [w.family_pl_subset_plus k, subset_rfl, absurd rfl hF]
    have hfin := w.finite_family .plus w.scale
    refine ⟨hfin.toFinset, ?_, fun y hy ↦ hsubs _ y (hfin.mem_toFinset.1 hy), fun k hk x hx ↦ ?_,
      fun k hk x hx z hz ↦ hfin.mem_toFinset.2 (family_subcube (hle k hx) hk.le hz)⟩
    · obtain ⟨S, hS, hSsub⟩ := transferPlus_index w w.scale
      rw [mul_div_assoc, div_self h3c.ne', mul_one, ← hB] at hS
      refine le_trans ?_ ((Finset.card_image_le (s := S)
        (f := fun n : Fin d → ℤ ↦ (3 : ℝ) ^ w.scale • fun i ↦ (n i : ℝ))).trans hS)
      exact Finset.card_le_card fun y hy ↦ by
        rw [← Finset.mem_coe, Finset.coe_image]
        exact hSsub (hfin.mem_toFinset.1 hy)
    obtain ⟨-, ⟨m, rfl⟩, t, hsub, hnear⟩ := hle k hx
    -- the triadic ancestor of scale `c`
    set M : ℤ := 3 ^ (w.scale - k).toNat with hM
    have hM0 : 0 < M := pow_pos (by norm_num) _
    have hModd : M % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
    set q : Fin d → ℤ := fun i ↦ (m i + M / 2) / M with hq
    set r : Fin d → ℤ := fun i ↦ m i - M * q i with hr
    have hr2 : ∀ i, -M < 2 * r i ∧ 2 * r i < M := fun i ↦ by
      have h1 := Int.mul_ediv_add_emod (m i + M / 2) M
      have h2 := Int.emod_nonneg (m i + M / 2) hM0.ne'
      have h3 := Int.emod_lt_of_pos (m i + M / 2) hM0
      simp only [hr, hq]
      constructor <;> lia
    have hscale : (3 : ℝ) ^ w.scale = (3 : ℝ) ^ k * (M : ℝ) := by
      rw [hM, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast (3 : ℝ) (w.scale - k).toNat,
        ← zpow_add₀ three_ne_zero, Int.toNat_of_nonneg (sub_nonneg.2 hk), add_sub_cancel]
    have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
    have hrcell : r ∈ cellIndex d k w.scale := by
      refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
      suffices h : |(3 : ℝ) ^ k * r i| < (3 : ℝ) ^ w.scale / 2 by
        rw [abs_lt] at h
        simp only [Pi.smul_apply, smul_eq_mul]
        constructor <;> linarith only [h.1, h.2]
      have h1 : |(r i : ℝ)| < (M : ℝ) / 2 := by
        have h2 : -(M : ℝ) < 2 * (r i : ℝ) := by exact_mod_cast (hr2 i).1
        have h3 : 2 * (r i : ℝ) < M := by exact_mod_cast (hr2 i).2
        rw [abs_lt]
        constructor <;> linarith only [h2, h3]
      rw [abs_mul, abs_of_pos h3k, hscale, mul_div_assoc]
      exact mul_lt_mul_of_pos_left h1 h3k
    set y : Vec d := (3 : ℝ) ^ w.scale • fun i ↦ (q i : ℝ) with hy
    have hxy : ((3 : ℝ) ^ k • fun i ↦ (m i : ℝ)) = y + (3 : ℝ) ^ k • fun i ↦ (r i : ℝ) := by
      funext i
      simp only [hy, hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hscale]
      push_cast
      ring
    refine ⟨y, hfin.mem_toFinset.2 ⟨le_add_of_nonneg_right (by norm_num), ⟨q, rfl⟩, t, ?_, hnear⟩,
      r, hrcell, by rw [hxy]⟩
    -- two triadic cubes which meet are nested
    have h81 : (3 : ℝ) ^ Flavor.plus.top w.scale = 9 * (3 : ℝ) ^ w.scale := by
      change (3 : ℝ) ^ (w.scale + 2) = _
      rw [zpow_add₀ three_ne_zero, mul_comm]
      norm_num
    have hmeet : (3 : ℝ) ^ k • (fun i ↦ (m i : ℝ)) ∈ cube y w.scale :=
      hxy ▸ Set.vadd_mem_vadd_set hrcell
    have htop : (3 : ℝ) ^ k • (fun i ↦ (m i : ℝ)) ∈
        cube ((3 : ℝ) ^ Flavor.plus.top w.scale • fun i ↦ (t i : ℝ)) (Flavor.plus.top w.scale) :=
      hsub (rootNear_mem_cube_iff.2 fun i ↦ by simpa using h3k)
    have hqt : ∀ i, |q i - 9 * t i| ≤ 4 := fun i ↦ by
      have h1 := rootNear_mem_cube_iff.1 hmeet i
      have h2 := rootNear_mem_cube_iff.1 htop i
      rw [h81] at h2
      have h3 : |y i - 9 * (3 : ℝ) ^ w.scale * (t i : ℝ)| < 5 * (3 : ℝ) ^ w.scale := by
        have h4 := abs_sub_le (y i) ((3 : ℝ) ^ k * m i) (9 * (3 : ℝ) ^ w.scale * (t i : ℝ))
        simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
        rw [abs_sub_comm] at h1
        linarith only [h1, h2, h4]
      have h5 : |(q i : ℝ) - 9 * (t i : ℝ)| < 5 := by
        have e : y i - 9 * (3 : ℝ) ^ w.scale * (t i : ℝ) =
            (3 : ℝ) ^ w.scale * ((q i : ℝ) - 9 * (t i : ℝ)) := by
          simp only [hy, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, abs_mul, abs_of_pos h3c, mul_comm 5] at h3
        exact lt_of_mul_lt_mul_left h3 h3c.le
      have h6 : |q i - 9 * t i| < 5 := by exact_mod_cast h5
      lia
    intro p hp
    refine rootNear_mem_cube_iff.2 fun i ↦ ?_
    have h1 := rootNear_mem_cube_iff.1 hp i
    have h2 : |y i - 9 * (3 : ℝ) ^ w.scale * (t i : ℝ)| ≤ 4 * (3 : ℝ) ^ w.scale := by
      have e : y i - 9 * (3 : ℝ) ^ w.scale * (t i : ℝ) =
          (3 : ℝ) ^ w.scale * ((q i - 9 * t i : ℤ) : ℝ) := by
        simp only [hy, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e, abs_mul, abs_of_pos h3c, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqt i) h3c.le
    have h4 := abs_sub_le (p i) (y i) (9 * (3 : ℝ) ^ w.scale * (t i : ℝ))
    rw [Pi.smul_apply, smul_eq_mul, h81]
    linarith only [h1, h2, h4]
  by_cases hF : F = .cor
  swap
  · exact hplus hF
  subst hF
  have h0 : w.centre ∈ w.family .cor w.scale :=
    ⟨le_rfl, 0, mem_openCubeSet_originCube_iff.2 fun i ↦ by simp [zpow_pos],
      funext fun i ↦ by simp⟩
  refine ⟨{w.centre}, ?_, fun y hy ↦ ?_, fun k hk x hx ↦ ?_, fun k hk x hx ↦ ?_⟩
  · rw [Finset.card_singleton]
    exact Nat.one_le_pow _ _ (by lia)
  · rw [Finset.mem_singleton.1 hy]
    exact hsubs _ _ h0
  · obtain ⟨-, z, hz, rfl⟩ := hx
    exact ⟨_, Finset.mem_singleton_self _, z, hz, rfl⟩
  · exact absurd hx.1 (not_le.2 hk)

end AnomalousScaling.Weighted
