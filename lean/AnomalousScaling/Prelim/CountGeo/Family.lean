module

public import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The Whitney families `𝒲_{ι,l'}` around a point

AZ, proof of Lemma `l.pre.count`, Step 1 (`sections/05-preliminaries.tex:239-243`). The cubes
`y + □_{l'}` of `𝒲_{ι,l'}` are identified with their centres `y`; the cubes of the rotated paths are
`R(y + □_{l'}) = rotCube R y l'`. The paper's `C_d ≥ 100√d` is used only through `C_d ≥ 100`.
-/

public section

open Homogenization

namespace AnomalousScaling

variable {d : ℕ}

/-- `(x_k + 3^k ℤ^d) ∪ 3^k ℤ^d`, which contains the centres of the cubes of `𝒬_k(U_l(x))` for all
`l ≥ k`. -/
@[expose] def pathLattice (T : Finset ℤ) (x : Vec d) (k : ℤ) : Set (Vec d) :=
  {y | ∃ n : Fin d → ℤ, y = pathCentre T k x + (3 : ℝ) ^ k • (fun i ↦ (n i : ℝ)) ∨
    y = (3 : ℝ) ^ k • fun i ↦ (n i : ℝ)}

/-- The centres of `𝒲_{ι,l'}`: `y` in `pathLattice T x l'` with `3^{ι-1} ≤ |y - x|_∞ < 3^ι` and
`|z - x|_∞ ≥ C_d 3^{l'}` for all `z ∈ y + □_{l'}`. -/
@[expose] def whitneyCentres (Cd : ℝ) (T : Finset ℤ) (x : Vec d) (ι l' : ℤ) : Set (Vec d) :=
  {y | y ∈ pathLattice T x l' ∧ (3 : ℝ) ^ (ι - 1) ≤ ‖y - x‖ ∧ ‖y - x‖ < (3 : ℝ) ^ ι ∧
    ∀ z ∈ cube y l', Cd * (3 : ℝ) ^ l' ≤ ‖z - x‖}

/-- The centres of the cubes of `𝒬_k(U_l(x))` lie in `pathLattice T x k`. -/
theorem pathCentre_add_mem_pathLattice (T : Finset ℤ) (x : Vec d) {k l : ℤ} (hk : k ≤ l)
    (n : Fin d → ℤ) :
    pathCentre T l x + (3 : ℝ) ^ k • (fun i ↦ (n i : ℝ)) ∈ pathLattice T x k := by
  rcases pathCentre_mem_lattice_or_eq T x hk with ⟨m, hm⟩ | h
  · refine ⟨m + n, Or.inr ?_⟩
    rw [hm, ← smul_add]
    exact congrArg _ (funext fun i ↦ by simp)
  · exact ⟨n, Or.inl (by rw [h])⟩

/-- The cubes of `𝒲_{ι,l'}` are much smaller than their distance to `x`: `l' + 5 ≤ ι`. -/
theorem add_five_le_of_mem_whitneyCentres {Cd : ℝ} (hCd : 100 ≤ Cd) {T : Finset ℤ} {x y : Vec d}
    {ι l' : ℤ} (hy : y ∈ whitneyCentres Cd T x ι l') : l' + 5 ≤ ι := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l' := zpow_pos three_pos _
  have h := hy.2.2.2 y (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  have h1 : (3 : ℝ) ^ (l' + 4) < (3 : ℝ) ^ ι := by
    refine lt_of_le_of_lt ?_ (h.trans_lt hy.2.2.1)
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm Cd]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hCd) h3.le
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  lia

/-- The points of a lattice `a + h ℤ^d` within `h N` of `x` for `|·|_∞` are at most
`(2N+1)^d`. -/
theorem exists_finset_lattice_near (a x : Vec d) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ∃ s : Finset (Fin d → ℤ), s.card = (2 * N + 1) ^ d ∧
      ∀ n : Fin d → ℤ, ‖a + h • (fun i ↦ (n i : ℝ)) - x‖ ≤ h * N → n ∈ s := by
  set c : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / h⌋ with hc
  refine ⟨Fintype.piFinset fun i ↦ Finset.Icc (c i - N) (c i + N), ?_, fun n hn ↦ ?_⟩
  · have hcard : ∀ m : ℤ, (Finset.Icc (m - N) (m + N)).card = 2 * N + 1 := fun m ↦ by
      rw [Int.card_Icc]
      lia
    simp only [Fintype.card_piFinset, hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
    have hi : |a i + h * n i - x i| ≤ h * N :=
      (norm_le_pi_norm (a + h • (fun i ↦ (n i : ℝ)) - x) i).trans hn
    have heq : a i + h * n i - x i = h * ((n i : ℝ) - (x i - a i) / h) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hh] at hi
    have h' := abs_le.1 (le_of_mul_le_mul_left hi hh)
    have h1 := Int.floor_le ((x i - a i) / h)
    have h2 := Int.lt_floor_add_one ((x i - a i) / h)
    constructor
    · have : ((c i - N : ℤ) : ℝ) ≤ (n i : ℝ) := by
        simp only [hc, Int.cast_sub, Int.cast_natCast]
        linarith only [h'.1, h1]
      exact_mod_cast this
    · have : (n i : ℝ) < ((c i + N + 1 : ℤ) : ℝ) := by
        simp only [hc, Int.cast_add, Int.cast_natCast, Int.cast_one]
        linarith only [h'.2, h2]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- **Step 1**: `#𝒲_{ι,l'} ≤ C 3^{d(ι-l')}`, with `C = 2 · 3^d`. -/
theorem ncard_whitneyCentres_le {Cd : ℝ} (hCd : 100 ≤ Cd) (T : Finset ℤ) (x : Vec d)
    (ι l' : ℤ) :
    (whitneyCentres Cd T x ι l').Finite ∧
      ((whitneyCentres Cd T x ι l').ncard : ℝ) ≤
        2 * 3 ^ d * (3 : ℝ) ^ ((d : ℤ) * (ι - l')) := by
  rcases (whitneyCentres Cd T x ι l').eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    positivity
  have h5 := add_five_le_of_mem_whitneyCentres hCd hy₀
  obtain ⟨k, hk⟩ := Int.le.dest (show l' ≤ ι by lia)
  set h : ℝ := (3 : ℝ) ^ l' with hh
  have h3 : 0 < h := zpow_pos three_pos _
  have hι : (3 : ℝ) ^ ι = h * (3 ^ k : ℕ) := by
    rw [← hk, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨s, hs, hsm⟩ := exists_finset_lattice_near (pathCentre T l' x) x h3 (3 ^ k)
  obtain ⟨t, ht, htm⟩ := exists_finset_lattice_near 0 x h3 (3 ^ k)
  classical
  set U : Finset (Vec d) :=
    s.image (fun n ↦ pathCentre T l' x + h • fun i ↦ (n i : ℝ)) ∪
      t.image (fun n ↦ h • fun i ↦ (n i : ℝ)) with hU
  have hsub : whitneyCentres Cd T x ι l' ⊆ ↑U := by
    rintro y ⟨⟨n, hn⟩, -, hlt, -⟩
    rw [hι] at hlt
    rw [hU, Finset.coe_union, Finset.coe_image, Finset.coe_image]
    rcases hn with rfl | rfl
    · exact Or.inl ⟨n, hsm n hlt.le, rfl⟩
    · exact Or.inr ⟨n, htm n (by rw [zero_add]; exact hlt.le), rfl⟩
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have hcard : (whitneyCentres Cd T x ι l').ncard ≤ 2 * (3 * 3 ^ k) ^ d := by
    refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      refine Finset.card_image_le.trans ?_
      simp only [hs, ht]
      refine Nat.pow_le_pow_left ?_ d
      have := Nat.one_le_pow k 3 (by norm_num)
      lia
  refine (Nat.cast_le.2 hcard).trans_eq ?_
  rw [← hk, add_sub_cancel_left, mul_comm (d : ℤ), zpow_mul, zpow_natCast, zpow_natCast]
  push_cast
  rw [mul_pow, mul_assoc]

/-- **Step 1**: the closure of every cube of `𝒲_{ι,l'}` lies in the shell
`ℛ_ι = {9/10 3^{ι-1} < |z - x|_∞ < 11/10 3^ι}`. -/
theorem closure_cube_subset_of_mem_whitneyCentres {Cd : ℝ} (hCd : 100 ≤ Cd) {T : Finset ℤ}
    {x y : Vec d} {ι l' : ℤ} (hy : y ∈ whitneyCentres Cd T x ι l') :
    closure (cube y l') ⊆
      {z | 9 / 10 * (3 : ℝ) ^ (ι - 1) < ‖z - x‖ ∧ ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ ι} := by
  intro z hz
  have hzy : ‖z - y‖ ≤ (3 : ℝ) ^ l' / 2 :=
    closure_minimal (t := {w : Vec d | ‖w - y‖ ≤ (3 : ℝ) ^ l' / 2})
      (fun w hw ↦ (mem_cube_iff_norm_sub_lt.1 hw).le)
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) hz
  have h5 := add_five_le_of_mem_whitneyCentres hCd hy
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (ι - 1) := zpow_pos three_pos _
  have hsmall : (3 : ℝ) ^ l' ≤ (3 : ℝ) ^ (ι - 1) / 81 := by
    refine (zpow_le_zpow_right₀ (by norm_num) (show l' ≤ ι - 1 - 4 by lia)).trans_eq ?_
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0) (ι - 1)]
    norm_num
  have hι : (3 : ℝ) ^ ι = 3 * (3 : ℝ) ^ (ι - 1) := by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  have h1 := norm_sub_le_norm_sub_add_norm_sub y z x
  have h2 := norm_sub_le_norm_sub_add_norm_sub z y x
  rw [norm_sub_rev y z] at h1
  refine ⟨?_, ?_⟩
  · linarith only [h1, hzy, hsmall, hy.2.1, h3]
  · have h4 := hy.2.2.1
    rw [hι] at h4 ⊢
    linarith only [h2, hzy, hsmall, h4, h3]

/-- A cube `y + □_k ⊆ U_l(x)` with `y` on the lattice, all of whose points are at distance at least
`C_d 3^k` of `x`, belongs to `𝒲_{ι,k}` for some `ι ≤ l`. -/
theorem exists_mem_whitneyCentres {Cd : ℝ} (hCd : 0 < Cd) {T : Finset ℤ} {x y : Vec d} {k l : ℤ}
    (hy : y ∈ pathLattice T x k) (hsub : cube y k ⊆ cube (pathCentre T l x) l)
    (hfar : ∀ z ∈ cube y k, Cd * (3 : ℝ) ^ k ≤ ‖z - x‖) :
    ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι k := by
  have hyy : y ∈ cube y k :=
    mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  have hpos : 0 < ‖y - x‖ :=
    (mul_pos hCd (zpow_pos three_pos _)).trans_le (hfar y hyy)
  have h1 : (3 : ℝ) ^ Int.log 3 ‖y - x‖ ≤ ‖y - x‖ := by
    exact_mod_cast Int.zpow_log_le_self (b := 3) (by norm_num) hpos
  have h2 : ‖y - x‖ < (3 : ℝ) ^ (Int.log 3 ‖y - x‖ + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self (b := 3) (by norm_num) ‖y - x‖
  refine ⟨Int.log 3 ‖y - x‖ + 1, ?_, hy, by rwa [add_sub_cancel_right], h2, hfar⟩
  have h4 := norm_sub_lt_of_mem_pathCube (hsub hyy)
  have h5 : (3 : ℝ) ^ Int.log 3 ‖y - x‖ < (3 : ℝ) ^ l := by
    have : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
    linarith only [h1, h4, this]
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h5
  lia

end AnomalousScaling
