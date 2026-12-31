module

public import IntermittentField.Corollaries.DissPair.Layer
public import IntermittentField.Corollaries.DissPair.Sandwich
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box

/-! # The boxes of `A^+(P)` are almost those of `A^-(P)` (`06:142`)

`|A^+(P) ∖ A^-(P)| ≤ C 3^{-N₀}|P|²` and `|A(P)| ≥ 9^{-2d}|P|²`, so that the numbers of boxes satisfy
`#A^+ ≤ (1 + C 3^{-N₀}) #A^-` (`dpair_card_high_le`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem volume_dpairBox_toReal (x : Vec d) (n' : ℤ) (a a' : Fin d → ℤ) :
    (volume (dpairQ x n' a ×ˢ dpairQ x n' a')).toReal = ((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  exact congr_arg₂ _ (TwoLevel.chain_volume_cube _ _) (TwoLevel.chain_volume_cube _ _)

/-- The volume of a shell of width `2s` about `t ∈ [r/4, 3r/4]`, `9 s ≤ r = 3^n`. -/
theorem volume_dpairShell_toReal_le (x : Vec d) (n : ℤ) {t s : ℝ} (hs : 0 < s)
    (hsr : 9 * s ≤ (3 : ℝ) ^ n) (ht1 : (1 / 4 : ℝ) * (3 : ℝ) ^ n ≤ t)
    (ht2 : t ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n) :
    (volume (dpairShell x n t s)).toReal ≤
      ((3 : ℝ) ^ n) ^ d * (8 * d * (2 * (3 : ℝ) ^ n) ^ (d - 1) * s) := by
  have hr : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have h1 := volume_dpairShell_le x n hs.le (t := t) (by linarith)
  have hfin : volume (cube x n) * ENNReal.ofReal ((2 * (t + 2 * s)) ^ d - (2 * (t - 2 * s)) ^ d) ≠ ⊤ :=
    ENNReal.mul_ne_top (volume_cube_lt_top x n).ne ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hfin h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal, TwoLevel.chain_volume_cube]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := abs_pow_sub_pow_le (a := 2 * (t + 2 * s)) (b := 2 * (t - 2 * s)) (n := d)
    refine (le_abs_self _).trans (this.trans ?_)
    have h2 : |2 * (t + 2 * s) - 2 * (t - 2 * s)| = 8 * s := by
      rw [show 2 * (t + 2 * s) - 2 * (t - 2 * s) = 8 * s by ring, abs_of_pos (by linarith)]
    have h3 : max |2 * (t + 2 * s)| |2 * (t - 2 * s)| ≤ 2 * (3 : ℝ) ^ n := by
      refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
    rw [h2]
    calc 8 * s * d * max |2 * (t + 2 * s)| |2 * (t - 2 * s)| ^ (d - 1)
        ≤ 8 * s * d * (2 * (3 : ℝ) ^ n) ^ (d - 1) := by gcongr
      _ = _ := by ring
  · refine sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem volume_dpairBox (x : Vec d) (n' : ℤ) (a a' : Fin d → ℤ) :
    volume (dpairQ x n' a ×ˢ dpairQ x n' a') =
      ENNReal.ofReal (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) := by
  rw [← volume_dpairBox_toReal, ENNReal.ofReal_toReal]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_cube_lt_top _ _).ne (volume_cube_lt_top _ _).ne

theorem dpairLow_subset_high (n n' : ℤ) : dpairLow d n n' ⊆ dpairHigh d n n' := by
  classical
  intro p hp
  have hs : (0 : ℝ) < (3 : ℝ) ^ n' := zpow_pos (by norm_num) _
  simp only [dpairLow, dpairHigh, Finset.mem_filter] at hp ⊢
  obtain ⟨hP, h1, h2⟩ := hp
  refine ⟨hP, ?_, ?_⟩ <;> nlinarith

/-- The numbers of boxes of `A^-` and `A^+` bound the volume of `A`. -/
theorem dpair_volume_bounds (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) :
    (dpairLow d n n').card * (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) ≤
        (volume (dpairA x n)).toReal ∧
      (volume (dpairA x n)).toReal ≤
        (dpairHigh d n n').card * (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) := by
  have h := dpair_sandwich x hn (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (integrableOn_const (volume_cube_lt_top x n).ne)
  have hQ : ∀ a, ∫ u in dpairQ x n' a, (1 : ℝ) = ((3 : ℝ) ^ n') ^ d := fun a ↦ by
    rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_one]; exact TwoLevel.chain_volume_cube _ _
  have hA : (volume (dpairA x n)).toReal = ∫ z in dpairA x n, (1 : ℝ) * 1 := by
    rw [mul_one, setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
  simp only [hQ, Finset.sum_const, nsmul_eq_mul] at h
  rw [hA]; exact h

/-- The boxes of `A^+ ∖ A^-` have total volume at most that of two shells. -/
theorem dpair_card_sdiff_le (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) (hs : 0 < (3 : ℝ) ^ n')
    (hsr : 9 * (3 : ℝ) ^ n' ≤ (3 : ℝ) ^ n) :
    ((dpairHigh d n n').card - (dpairLow d n n').card : ℝ) *
        (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) ≤
      2 * (((3 : ℝ) ^ n) ^ d * (8 * d * (2 * (3 : ℝ) ^ n) ^ (d - 1) * (3 : ℝ) ^ n')) := by
  classical
  set S := dpairHigh d n n' \ dpairLow d n n' with hS
  have hSsub : S ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' :=
    (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  have hcard : ((dpairHigh d n n').card - (dpairLow d n n').card : ℝ) = S.card := by
    rw [hS, Finset.card_sdiff_of_subset (dpairLow_subset_high n n')]
    rw [Nat.cast_sub (Finset.card_le_card (dpairLow_subset_high n n'))]
  have h1 : volume (⋃ p ∈ S, dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) ≤
      volume (dpairShell x n ((1 / 4 : ℝ) * (3 : ℝ) ^ n) ((3 : ℝ) ^ n')) +
        volume (dpairShell x n ((3 / 4 : ℝ) * (3 : ℝ) ^ n) ((3 : ℝ) ^ n')) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    refine Set.iUnion₂_subset fun p hp z hz ↦ ?_
    rw [hS, Finset.mem_sdiff] at hp
    exact dpair_box_subset_shell hn hp.1 hp.2 hz
  rw [measure_biUnion_finset ((dpair_boxes_disjoint x hn).subset (by exact_mod_cast hSsub))
    (fun p _ ↦ (measurableSet_dpairQ _ _ _).prod (measurableSet_dpairQ _ _ _))] at h1
  simp only [volume_dpairBox, Finset.sum_const, nsmul_eq_mul] at h1
  have hr : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hfin : ∀ t, (1 / 4 : ℝ) * (3 : ℝ) ^ n ≤ t → volume (dpairShell x n t ((3 : ℝ) ^ n')) ≠ ⊤ :=
    fun t ht ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top (volume_cube_lt_top x n).ne
      ENNReal.ofReal_ne_top) (volume_dpairShell_le x n hs.le (by linarith))
  have hf1 := hfin ((1 / 4 : ℝ) * (3 : ℝ) ^ n) le_rfl
  have hf2 := hfin ((3 / 4 : ℝ) * (3 : ℝ) ^ n) (by linarith)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) h1
  rw [ENNReal.toReal_add hf1 hf2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  simp only [ENNReal.toReal_natCast] at h2
  rw [hcard]
  have a1 := volume_dpairShell_toReal_le x n hs hsr (t := (1 / 4 : ℝ) * (3 : ℝ) ^ n) le_rfl (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 3) n])
  have a2 := volume_dpairShell_toReal_le x n hs hsr (t := (3 / 4 : ℝ) * (3 : ℝ) ^ n) (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 3) n]) le_rfl
  linarith

/-- At scale `n - 2` there is a box of `A^-(P)` (centres `-2` and `2` in every coordinate). -/
theorem dpair_mem_low (hd : 1 ≤ d) (n : ℤ) :
    ((fun _ ↦ -2 : Fin d → ℤ), (fun _ ↦ 2 : Fin d → ℤ)) ∈ dpairLow d n (n - 2) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h3 : (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ n / 9 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hidx : ∀ c : ℤ, |c| ≤ 2 → (fun _ ↦ c : Fin d → ℤ) ∈ dpairIdx d n (n - 2) := by
    intro c hc
    rw [mem_dpairIdx, cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff]
    intro i
    have : |(c : ℝ)| ≤ 2 := by exact_mod_cast hc
    rw [abs_le] at this
    simp only [Pi.smul_apply, smul_eq_mul, h3]
    constructor <;> nlinarith
  have hδ : dpairDist (fun _ ↦ -2 : Fin d → ℤ) (fun _ ↦ 2 : Fin d → ℤ) = 4 := by
    have : (fun i : Fin d ↦ (((fun _ ↦ -2 : Fin d → ℤ) i : ℝ) - (((fun _ ↦ 2 : Fin d → ℤ) i : ℤ) : ℝ))) =
        fun _ ↦ (-4 : ℝ) := by ext; norm_num
    rw [dpairDist, this, pi_norm_const]; norm_num
  simp only [dpairLow, Finset.mem_filter, Finset.mem_product, hδ, h3]
  exact ⟨⟨hidx _ (by norm_num), hidx _ (by norm_num)⟩, by linarith, by linarith⟩

theorem dpair_volume_ge (hd : 1 ≤ d) (x : Vec d) (n : ℤ) :
    ((3 : ℝ) ^ (n - 2)) ^ d * ((3 : ℝ) ^ (n - 2)) ^ d ≤ (volume (dpairA x n)).toReal := by
  have h := (dpair_volume_bounds x (n := n) (n' := n - 2) (by omega)).1
  have hc : 1 ≤ (dpairLow d n (n - 2)).card :=
    Finset.card_pos.2 ⟨_, dpair_mem_low hd n⟩
  have hw : 0 ≤ ((3 : ℝ) ^ (n - 2)) ^ d * ((3 : ℝ) ^ (n - 2)) ^ d := by positivity
  nlinarith [(Nat.one_le_cast (α := ℝ)).2 hc]

theorem dpair_ratio_alg {H L w V Sg : ℝ} (hw : 0 < w) (hV : 0 < V) (hS : 0 ≤ Sg)
    (h1 : V ≤ H * w) (h2 : (H - L) * w ≤ 2 * Sg) (h3 : 4 * Sg ≤ V) :
    0 < L ∧ H ≤ (1 + 4 * Sg / V) * L := by
  have hL : V / 2 ≤ L * w := by nlinarith
  have hL0 : 0 < L := by
    by_contra h; push Not at h; nlinarith
  refine ⟨hL0, ?_⟩
  refine le_of_mul_le_mul_right ?_ hw
  have : 2 * Sg ≤ 4 * Sg / V * (L * w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]; nlinarith
  nlinarith

theorem dpair_shell_const (e : ℕ) {r s K : ℝ} (hr : r = K * s) (hK : 0 < K) (hs : 0 < s) :
    r ^ (e + 1) * (8 * ((e + 1 : ℕ) : ℝ) * (2 * r) ^ e * s) =
      4 * ((e + 1 : ℕ) : ℝ) * 2 ^ (e + 1) / K * (r ^ (e + 1)) ^ 2 := by
  have h' : (r ^ (e + 1)) ^ 2 = r ^ (e + 1) * (r ^ e * r) := by ring
  rw [h', hr]
  field_simp
  ring

/-- **The box count**: `#A^+ ≤ (1 + C 3^{-N₀}) #A^-` for `N₀ ≥ 2` with `C 3^{-N₀} ≤ 1`. -/
theorem dpair_card_high_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (N₀ : ℕ) (n : ℤ), 2 ≤ N₀ →
    C ≤ (3 : ℝ) ^ N₀ → 0 < (dpairLow d n (n - N₀)).card ∧
      ((dpairHigh d n (n - N₀)).card : ℝ) ≤
        (1 + C / (3 : ℝ) ^ N₀) * (dpairLow d n (n - N₀)).card := by
  refine ⟨16 * d * 2 ^ d * 81 ^ d, by positivity, fun N₀ n hN hC ↦ ?_⟩
  set s : ℝ := (3 : ℝ) ^ (n - N₀) with hs
  set r : ℝ := (3 : ℝ) ^ n with hr
  set K : ℝ := (3 : ℝ) ^ N₀ with hK
  have hs0 : 0 < s := zpow_pos (by norm_num) _
  have hr0 : 0 < r := zpow_pos (by norm_num) _
  have hK9 : 9 ≤ K := by
    rw [hK]; calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ N₀ := pow_le_pow_right₀ (by norm_num) hN
  have hrs : r = K * s := by
    rw [hr, hs, hK, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hsr : 9 * s ≤ r := by rw [hrs]; nlinarith
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hn : n - N₀ ≤ n := by omega
  have hb := dpair_volume_bounds (0 : Vec d) hn
  have hsd := dpair_card_sdiff_le (0 : Vec d) hn hs0 hsr
  have hge := dpair_volume_ge hd (0 : Vec d) n
  have h2 : (3 : ℝ) ^ (n - 2) = r / 9 := by
    rw [hr, zpow_sub₀ (by norm_num)]; norm_num
  rw [h2] at hge
  have hsd' : ((dpairHigh d n (n - N₀)).card - (dpairLow d n (n - N₀)).card : ℝ) * (s ^ d * s ^ d) ≤
      2 * (4 * (d : ℝ) * 2 ^ d / K * (r ^ d) ^ 2) := by
    refine hsd.trans (le_of_eq ?_)
    rw [he] at *
    rw [Nat.add_sub_cancel, dpair_shell_const e hrs (by positivity) hs0]
  have hV : ((r / 9) ^ d) * ((r / 9) ^ d) = (r ^ d) ^ 2 / 81 ^ d := by
    have h81 : (81 : ℝ) ^ d = 9 ^ d * 9 ^ d := by rw [← mul_pow]; norm_num
    rw [h81, div_pow]; field_simp
  rw [hV] at hge
  have hw : 0 < s ^ d * s ^ d := by positivity
  have hV0 : 0 < (r ^ d) ^ 2 / 81 ^ d := by positivity
  have hSg : 0 ≤ 4 * (d : ℝ) * 2 ^ d / K * (r ^ d) ^ 2 := by positivity
  have h3 : 4 * (4 * (d : ℝ) * 2 ^ d / K * (r ^ d) ^ 2) ≤ (r ^ d) ^ 2 / 81 ^ d := by
    have : 16 * (d : ℝ) * 2 ^ d * 81 ^ d / K ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hC
    have h81 : (0 : ℝ) < 81 ^ d := by positivity
    rw [le_div_iff₀ h81]
    calc 4 * (4 * (d : ℝ) * 2 ^ d / K * (r ^ d) ^ 2) * 81 ^ d
        = (16 * (d : ℝ) * 2 ^ d * 81 ^ d / K) * (r ^ d) ^ 2 := by ring
      _ ≤ 1 * (r ^ d) ^ 2 := by gcongr
      _ = _ := one_mul _
  obtain ⟨hL, hH⟩ := dpair_ratio_alg hw hV0 hSg (hge.trans hb.2) hsd' h3
  refine ⟨by exact_mod_cast hL, ?_⟩
  convert hH using 3
  rw [show (4 * (4 * (d : ℝ) * 2 ^ d / K * (r ^ d) ^ 2)) / ((r ^ d) ^ 2 / 81 ^ d) =
    16 * d * 2 ^ d * 81 ^ d / K by field_simp; ring]

end

end IntermittentField
