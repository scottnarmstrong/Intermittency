module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Root.Near.Family

/-!
# The top cubes of a family, and the geometry of a child

AZ `sections/08-weighted.tex:409`: the family of a canonical error consists of the triadic
subcubes of at most `C` top cubes. `08:425`: the radius seen from a child `v` of `w` is at most
`q_h` times the radius seen from `w`, and `G_v ⊆ G_w`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem transferB_lattice {j k : ℤ} (hjk : j ≤ k) (n : Fin d → ℤ) :
    ((3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) =
      (3 : ℝ) ^ j • fun i ↦ ((3 ^ (k - j).toNat * n i : ℤ) : ℝ) := by
  funext i
  have h : (3 : ℝ) ^ k = (3 : ℝ) ^ j * (3 : ℝ) ^ (k - j).toNat := by
    rw [← zpow_natCast (3 : ℝ) (k - j).toNat, Int.toNat_of_nonneg (sub_nonneg.2 hjk),
      ← zpow_add₀ three_ne_zero, add_sub_cancel]
  simp only [Pi.smul_apply, smul_eq_mul, h]
  push_cast
  ring

/-- The centres of the top cubes lie in `3^{l-2}ℤ^d`. -/
private theorem transferB_top_lattice {w : Window d} {F : Flavor} {y : Vec d}
    (hy : y ∈ w.family F (F.top w.scale)) :
    ∃ n : Fin d → ℤ, y = w.centre + (3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n i : ℝ) := by
  have key : ∀ (k : ℤ), w.scale - 2 ≤ k → ∀ n : Fin d → ℤ,
      ∃ n' : Fin d → ℤ, ((3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) =
        (3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n' i : ℝ) := fun k hk n ↦
    ⟨_, transferB_lattice hk n⟩
  obtain ⟨z₀, hz₀⟩ := w.centre_mem
  have add : ∀ n : Fin d → ℤ, y = ((3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n i : ℝ)) →
      ∃ n' : Fin d → ℤ, y = w.centre + (3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n' i : ℝ) := by
    intro n hn
    refine ⟨fun i ↦ n i - z₀ i, funext fun i ↦ ?_⟩
    have h1 := congrFun hn i
    have h2 := congrFun hz₀ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast
    rw [h1, h2]
    ring
  cases F
  case cor =>
    obtain ⟨-, z, -, h⟩ := hy
    obtain ⟨n, hn⟩ := key (Flavor.cor.top w.scale) (by simp only [Flavor.top]; lia) z
    rw [hn] at h
    exact ⟨n, h⟩
  case pl =>
    obtain ⟨-, ⟨z, h⟩, -⟩ := hy
    obtain ⟨n, hn⟩ := key (Flavor.pl.top w.scale) (by simp only [Flavor.top]; lia) z
    exact add n (h.trans hn)
  case plus =>
    obtain ⟨-, ⟨z, h⟩, -⟩ := hy
    obtain ⟨n, hn⟩ := key (Flavor.plus.top w.scale) (by simp only [Flavor.top]; lia) z
    exact add n (h.trans hn)

private theorem transferB_cellIndex_iff {j k : ℤ} {z : Fin d → ℤ} :
    z ∈ cellIndex d j k ↔
      ((3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) ∈ cube (0 : Vec d) k := by
  rw [cube, zero_vadd]
  rfl

/-- Every cube of the family is a triadic subcube of a top cube. -/
private theorem transferB_cover_top {w : Window d} {F : Flavor} {k : ℤ} {x : Vec d}
    (hx : x ∈ w.family F k) :
    ∃ y ∈ w.family F (F.top w.scale), ∃ z ∈ cellIndex d k (F.top w.scale),
      x = y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := by
  have hk : k ≤ F.top w.scale := Window.le_top_of_mem_family hx
  have main : ∀ (u n₀ : Fin d → ℤ), x = ((3 : ℝ) ^ k • fun i ↦ (n₀ i : ℝ)) →
      cube x k ⊆ cube ((3 : ℝ) ^ F.top w.scale • fun i ↦ (u i : ℝ)) (F.top w.scale) →
      ∃ z ∈ cellIndex d k (F.top w.scale),
        x = ((3 : ℝ) ^ F.top w.scale • fun i ↦ (u i : ℝ)) +
          (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := by
    intro u n₀ hn₀ hsub
    set z : Fin d → ℤ := fun i ↦ n₀ i - 3 ^ (F.top w.scale - k).toNat * u i with hz
    have heq : x = ((3 : ℝ) ^ F.top w.scale • fun i ↦ (u i : ℝ)) +
        (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := by
      rw [transferB_lattice hk u, hn₀]
      funext i
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    refine ⟨z, transferB_cellIndex_iff.2 (rootNear_mem_cube_iff.2 fun i ↦ ?_), heq⟩
    have hxx : x ∈ cube x k := rootNear_mem_cube_iff.2 fun i ↦ by
      rw [sub_self, abs_zero]
      exact half_pos (zpow_pos three_pos _)
    have h := rootNear_mem_cube_iff.1 (hsub hxx) i
    have e := congrFun heq i
    simp only [Pi.add_apply] at e
    rw [Pi.zero_apply, sub_zero]
    rwa [e, add_sub_cancel_left] at h
  cases F
  case cor =>
    obtain ⟨-, z, hz, rfl⟩ := hx
    refine ⟨w.centre, ⟨le_rfl, 0, ?_, ?_⟩, z, hz, rfl⟩
    · refine transferB_cellIndex_iff.2 (rootNear_mem_cube_iff.2 fun i ↦ ?_)
      simpa using half_pos (zpow_pos (three_pos (α := ℝ)) _)
    · funext i
      simp
  case pl =>
    obtain ⟨-, ⟨n₀, hn₀⟩, u, hsub, hnear⟩ := hx
    obtain ⟨z, hz, he⟩ := main u n₀ hn₀ hsub
    exact ⟨_, ⟨le_rfl, ⟨u, rfl⟩, u, subset_rfl, hnear⟩, z, hz, he⟩
  case plus =>
    obtain ⟨-, ⟨n₀, hn₀⟩, u, hsub, hnear⟩ := hx
    obtain ⟨z, hz, he⟩ := main u n₀ hn₀ hsub
    exact ⟨_, ⟨le_rfl, ⟨u, rfl⟩, u, subset_rfl, hnear⟩, z, hz, he⟩

/-- **The top cubes** (`08:409`): at most `C(d)` cubes of scale `F.top l`, with centres in
`3^{l-2}ℤ^d`, whose triadic subcubes make up the family. -/
theorem exists_transfer_top_cubes (d : ℕ) [NeZero d] :
    ∃ N : ℕ, ∀ (w : Window d) (F : Flavor), ∃ T : Finset (Vec d), T.card ≤ N ∧
      (∀ y ∈ T, y ∈ w.family F (F.top w.scale)) ∧
      (∀ y ∈ T, ∃ n : Fin d → ℤ, y = (3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n i : ℝ)) ∧
      ∀ (k : ℤ), ∀ x ∈ w.family F k, ∃ y ∈ T, ∃ z ∈ cellIndex d k (F.top w.scale),
        x = y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := by
  classical
  set B : ℕ := ⌈(rho2 d + 10) * Real.sqrt d * 9⌉₊ with hB
  refine ⟨(Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) B).card, fun w F ↦ ?_⟩
  have hfin := w.finite_family F (F.top w.scale)
  refine ⟨hfin.toFinset, ?_, fun y hy ↦ hfin.mem_toFinset.1 hy, fun y hy ↦ ?_, fun k x hx ↦ ?_⟩
  swap
  · obtain ⟨n, hn⟩ := transferB_top_lattice (hfin.mem_toFinset.1 hy)
    obtain ⟨z₀, hz₀⟩ := w.centre_mem
    refine ⟨fun i ↦ z₀ i + n i, funext fun i ↦ ?_⟩
    have h1 := congrFun hn i
    have h2 := congrFun hz₀ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast
    rw [h1, h2]
    ring
  swap
  · obtain ⟨y, hy, z, hz, he⟩ := transferB_cover_top hx
    exact ⟨y, hfin.mem_toFinset.2 hy, z, hz, he⟩
  refine le_trans (Finset.card_le_card (t := (Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-(B : ℤ)) B).image fun n : Fin d → ℤ ↦
      w.centre + (3 : ℝ) ^ (w.scale - 2) • fun i ↦ (n i : ℝ)) fun y hy ↦ ?_) Finset.card_image_le
  have hy' := hfin.mem_toFinset.1 hy
  obtain ⟨n, hn⟩ := transferB_top_lattice hy'
  refine Finset.mem_image.2 ⟨n, Fintype.mem_piFinset.2 fun i ↦ ?_, hn.symm⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (w.scale - 2) := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ w.scale = (3 : ℝ) ^ (w.scale - 2) * 9 := by
    rw [zpow_sub₀ (three_ne_zero' ℝ) w.scale 2]
    norm_num
  have hyy : y ∈ cube y (F.top w.scale) := rootNear_mem_cube_iff.2 fun j ↦ by
    rw [sub_self, abs_zero]
    exact half_pos (zpow_pos three_pos _)
  obtain ⟨p, ⟨p', hp', rfl⟩, hlt⟩ := w.rotCube_family_subset hy' ⟨y, hyy, rfl⟩
  rw [show matVecMul (w.rot : Mat d) y - matVecMul (w.rot : Mat d) p' =
    matVecMul (w.rot : Mat d) (y - p') from (Matrix.mulVec_sub _ _ _).symm,
    vecNorm_matVecMul_orthogonal w.rot.2] at hlt
  have h1 : |y i - p' i| ≤ vecNorm (y - p') :=
    (norm_le_pi_norm (y - p') i).trans
      (Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _)
  have h2 : |p' i - w.centre i| ≤ Real.sqrt d * (3 : ℝ) ^ w.scale := by
    have hd1 : (1 : ℝ) ≤ Real.sqrt d :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_neZero d)
    have hc := rootNear_mem_cube_iff.1 hp' i
    have h0 : (0 : ℝ) < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
    exact (hc.le.trans (half_le_self h0.le)).trans (le_mul_of_one_le_left h0.le hd1)
  have h4 : |y i - w.centre i| ≤ (rho2 d + 10) * Real.sqrt d * (3 : ℝ) ^ w.scale := by
    have h5 := abs_sub_le (y i) (p' i) (w.centre i)
    linarith only [h1, h2, h5, hlt]
  have h6 : y i - w.centre i = (3 : ℝ) ^ (w.scale - 2) * (n i : ℝ) := by
    have := congrFun hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, add_sub_cancel_left]
  rw [h6, abs_mul, abs_of_pos h3, hl] at h4
  have h7 : |(n i : ℝ)| ≤ (rho2 d + 10) * Real.sqrt d * 9 := by
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) h3
    ring
  have h8 : |(n i : ℝ)| ≤ (B : ℝ) := h7.trans (Nat.le_ceil _)
  have h9 : |n i| ≤ (B : ℤ) := by exact_mod_cast h8
  exact Finset.mem_Icc.2 (abs_le.1 h9)

/-! ### The child -/

/-- `r_v(K) ≤ q_h r_w(K)` for a child `v` of `w` with `Ω_v ⊆ Ω_w` (`08:425`). -/
theorem radius_childWindow_le (γ : ℝ) (h : ℕ) (w : Window d) (z : Fin d → ℤ)
    (hΩ : (childWindow h w z).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3))
    (K : Vec d → Mat d) :
    (childWindow h w z).radius γ K ≤ ENNReal.ofReal (shellRatio γ h) * w.radius γ K := by
  have hq : 0 ≤ shellRatio γ h := Real.rpow_nonneg zero_le_three _
  have hs : (childWindow h w z).scale = w.scale - h := rfl
  have hcoef : ∀ (e : ℝ) (k : ℤ), (k : ℝ) = e → 1 ≤ e →
      (3 : ℝ) ^ (-γ * ((childWindow h w z).scale : ℝ)) *
          (3 : ℝ) ^ ((childWindow h w z).scale * k) ≤
        shellRatio γ h * ((3 : ℝ) ^ (-γ * (w.scale : ℝ)) * (3 : ℝ) ^ (w.scale * k)) := by
    intro e k hk he
    rw [shellRatio, hs, ← Real.rpow_intCast 3 ((w.scale - h) * k),
      ← Real.rpow_intCast 3 (w.scale * k), ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (0 : ℝ) ≤ (h : ℝ) * (e - 1) :=
      mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.2 he)
    push_cast
    rw [hk]
    linear_combination h1
  have hterm : ∀ (k : ℤ) (e : ℝ), (k : ℝ) = e → 1 ≤ e → ∀ S T : ℝ≥0∞, S ≤ T →
      ENNReal.ofReal ((3 : ℝ) ^ (-γ * ((childWindow h w z).scale : ℝ))) *
          (ENNReal.ofReal ((3 : ℝ) ^ ((childWindow h w z).scale * k)) * S) ≤
        ENNReal.ofReal (shellRatio γ h) * (ENNReal.ofReal ((3 : ℝ) ^ (-γ * (w.scale : ℝ))) *
          (ENNReal.ofReal ((3 : ℝ) ^ (w.scale * k)) * T)) := by
    intro k e hk he S T hST
    have h0 : ∀ x : ℝ, 0 ≤ (3 : ℝ) ^ x := fun x ↦ Real.rpow_nonneg zero_le_three x
    rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ (-γ * (w.scale : ℝ)))),
      ← mul_assoc (ENNReal.ofReal (shellRatio γ h)), ← ENNReal.ofReal_mul (h0 _),
      ← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul hq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hcoef e k hk he)) hST
  unfold Window.radius
  rw [mul_add, mul_add, mul_add]
  refine add_le_add ?_ ?_
  · have e1 : ∀ m : ℤ, (3 : ℝ) ^ m = (3 : ℝ) ^ (m * 1) := fun m ↦ by rw [mul_one]
    rw [e1 (childWindow h w z).scale, e1 w.scale]
    exact hterm 1 1 Int.cast_one le_rfl _ _ (biSup_mono hΩ)
  · have e2 : ∀ m : ℤ, (3 : ℝ) ^ (2 * m) = (3 : ℝ) ^ (m * 2) := fun m ↦ by rw [mul_comm]
    rw [e2 (childWindow h w z).scale, e2 w.scale]
    refine hterm 2 2 (by norm_num) one_le_two _ _ ?_
    exact (biSup_mono hΩ).trans (iSup₂_mono fun x _ ↦ biSup_mono hΩ)

/-- `G_v ⊆ G_w` for a child `v` of `w`. -/
theorem bigCube_childWindow_subset {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) : (childWindow h w z).bigCube ⊆ w.bigCube := by
  refine Set.image_mono fun u hu ↦ rootNear_mem_cube_iff.2 fun i ↦ ?_
  have h1 := rootNear_mem_cube_iff.1 hu i
  have hc : (childWindow h w z).centre ∈ cube w.centre (w.scale - 1) := by
    have hsub := rotCube_child_subset (w := w) hz (i := w.scale - h) (Or.inr rfl)
    refine rootNear_mem_cube_iff.2 fun j ↦ ?_
    have hz' := (transferB_cellIndex_iff.1 hz)
    have h2 := rootNear_mem_cube_iff.1 hz' j
    simp only [zpow_zero, one_smul, Pi.zero_apply, sub_zero] at h2
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (w.scale - h - 2) := zpow_pos three_pos _
    have h4 : (3 : ℝ) ^ (w.scale - h - 2) * (3 : ℝ) ^ (h : ℤ) = (3 : ℝ) ^ (w.scale - 1) / 3 := by
      rw [← zpow_add₀ three_ne_zero, show w.scale - h - 2 + h = w.scale - 1 - 1 by ring,
        zpow_sub_one₀ three_ne_zero, div_eq_mul_inv]
    have h5 : |(childWindow h w z).centre j - w.centre j| =
        (3 : ℝ) ^ (w.scale - h - 2) * |(z j : ℝ)| := by
      simp only [childWindow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
        abs_mul, abs_of_pos h3]
    have h6 := mul_lt_mul_of_pos_left h2 h3
    have h7 : (0 : ℝ) < (3 : ℝ) ^ (w.scale - 1) := zpow_pos three_pos _
    rw [h5]
    refine h6.trans ?_
    rw [← mul_div_assoc, h4]
    linarith only [h7]
  have h2 := rootNear_mem_cube_iff.1 hc i
  have hs : (childWindow h w z).scale = w.scale - h := rfl
  have h3 : (3 : ℝ) ^ ((childWindow h w z).scale + (cG d : ℤ)) ≤
      (3 : ℝ) ^ (w.scale + (cG d : ℤ)) / 3 ∨ h = 0 := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · exact Or.inr h0
    refine Or.inl ?_
    rw [div_eq_mul_inv, ← zpow_sub_one₀ three_ne_zero, hs]
    exact zpow_le_zpow_right₀ (by norm_num) (by lia)
  rcases h3 with h3 | h0
  · have h4 : (3 : ℝ) ^ (w.scale - 1) ≤ (3 : ℝ) ^ (w.scale + (cG d : ℤ)) / 3 := by
      rw [div_eq_mul_inv, ← zpow_sub_one₀ three_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h5 := abs_sub_le (u i) ((childWindow h w z).centre i) (w.centre i)
    have h6 : (0 : ℝ) < (3 : ℝ) ^ (w.scale + (cG d : ℤ)) := zpow_pos three_pos _
    linarith only [h1, h2, h3, h4, h5, h6]
  · subst h0
    have hz0 : (childWindow 0 w z).centre = w.centre := by
      funext j
      have h4 := rootNear_mem_cube_iff.1 (transferB_cellIndex_iff.1 hz) j
      simp only [zpow_zero, one_smul, Pi.zero_apply, sub_zero, Nat.cast_zero] at h4
      have h5 : |z j| < 1 := by
        have h6 : |(z j : ℝ)| < 1 := h4.trans (by norm_num)
        exact_mod_cast h6
      have h7 : z j = 0 := Int.abs_lt_one_iff.1 h5
      simp [childWindow, h7]
    rw [hz0] at h1
    simpa only [hs, Nat.cast_zero, sub_zero] using h1

end AnomalousScaling.Weighted
