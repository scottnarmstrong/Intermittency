module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.LocalStability.Defs.Quantities
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Root.Defs.Sigma

/-!
# The interpolated diffusivity on a Whitney cube

AZ `sections/12-local-stability.tex:120-124`. On `9Q`, `Q` a Whitney cube of scale `l`, the
local scale `𝔩` lies in `[l, l+3)` and is `3^{-l}`-Lipschitz, and `σ̄_𝔩` is within
`C γ |log γ|² σ_Q` of `σ_Q = σ̄_{l+2}`, with the corresponding Lipschitz bound: the first part
of the proof of `(e.loc.field)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal NNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `σ̄_t` is `D`-Lipschitz on `[l, l+3)` if the three increments of `σ̄` are at most `D`. -/
private theorem locEst_abs_interp_sub_le {σbar : ℤ → ℝ} {l : ℤ} {D : ℝ}
    (h0 : |σbar (l + 1) - σbar l| ≤ D) (h1 : |σbar (l + 2) - σbar (l + 1)| ≤ D)
    (h2 : |σbar (l + 3) - σbar (l + 2)| ≤ D) {s t : ℝ} (hs : s ∈ Set.Ico (l : ℝ) (l + 3))
    (ht : t ∈ Set.Ico (l : ℝ) (l + 3)) :
    |interpDiffusivity σbar s - interpDiffusivity σbar t| ≤ D * |s - t| := by
  set c : ℝ → ℝ := fun u ↦ min 1 (max u 0) with hc
  have hrep : ∀ u ∈ Set.Ico (l : ℝ) (l + 3), interpDiffusivity σbar u =
      σbar l + (σbar (l + 1) - σbar l) * c (u - l) +
        (σbar (l + 2) - σbar (l + 1)) * c (u - l - 1) +
        (σbar (l + 3) - σbar (l + 2)) * c (u - l - 2) ∧
      c (u - l) + c (u - l - 1) + c (u - l - 2) = u - l := by
    intro u hu
    have hlo : l ≤ ⌊u⌋ := Int.le_floor.2 hu.1
    have hhi : ⌊u⌋ < l + 3 := Int.floor_lt.2 (by exact_mod_cast hu.2)
    have hf0 := Int.floor_le u
    have hf1 := Int.lt_floor_add_one u
    have hone : ∀ v : ℝ, 1 ≤ v → c v = 1 := fun v hv ↦ by
      simp only [hc, max_eq_left (zero_le_one.trans hv), min_eq_left hv]
    have hzero : ∀ v : ℝ, v ≤ 0 → c v = 0 := fun v hv ↦ by
      simp only [hc, max_eq_right hv, min_eq_right zero_le_one]
    have hmid : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → c v = v := fun v hv hv' ↦ by
      simp only [hc, max_eq_left hv, min_eq_right hv']
    obtain h | h | h : ⌊u⌋ = l ∨ ⌊u⌋ = l + 1 ∨ ⌊u⌋ = l + 2 := by omega
    all_goals
      rw [h] at hf0 hf1
      push_cast at hf0 hf1
      unfold interpDiffusivity
      rw [h]
    · rw [hmid (u - l) (by linarith) (by linarith), hzero (u - l - 1) (by linarith),
        hzero (u - l - 2) (by linarith)]
      constructor <;> ring
    · rw [hone (u - l) (by linarith), hmid (u - l - 1) (by linarith) (by linarith),
        hzero (u - l - 2) (by linarith), show l + 1 + 1 = l + 2 by ring]
      push_cast
      constructor <;> ring
    · rw [hone (u - l) (by linarith), hone (u - l - 1) (by linarith),
        hmid (u - l - 2) (by linarith) (by linarith), show l + 2 + 1 = l + 3 by ring]
      push_cast
      constructor <;> ring
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this ht hs (le_of_not_ge hst)
  have hmono : ∀ a : ℝ, 0 ≤ c (s - l - a) - c (t - l - a) := fun a ↦
    sub_nonneg.2 (min_le_min le_rfl (max_le_max (by linarith) le_rfl))
  have hm0 := hmono 0
  simp only [sub_zero] at hm0
  have key : ∀ δ a : ℝ, |δ| ≤ D → 0 ≤ a → |δ * a| ≤ D * a := fun δ a hδ ha ↦ by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hδ ha
  rw [(hrep s hs).1, (hrep t ht).1, abs_of_nonneg (sub_nonneg.2 hst),
    show s - t = (c (s - l) - c (t - l)) + (c (s - l - 1) - c (t - l - 1)) +
      (c (s - l - 2) - c (t - l - 2)) by linarith only [(hrep s hs).2, (hrep t ht).2]]
  refine (le_of_eq (congrArg abs (show _ =
    (σbar (l + 1) - σbar l) * (c (s - l) - c (t - l)) +
      (σbar (l + 2) - σbar (l + 1)) * (c (s - l - 1) - c (t - l - 1)) +
      (σbar (l + 3) - σbar (l + 2)) * (c (s - l - 2) - c (t - l - 2)) by ring))).trans ?_
  rw [mul_add, mul_add]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (key _ _ h0 hm0)
    (key _ _ h1 (hmono 1))) (key _ _ h2 (hmono 2)))

/-- On `9Q` the radius is comparable to `3^l`: the local scale lies in `[l, l+3)` and is
`3^{-l}`-Lipschitz. -/
theorem locEst_localScale [NeZero d] {W' : Set (Vec d)} {L' : ℤ} {Q : TriadicCube d}
    (hQ : Q ∈ whitneyCubes W' L') :
    (∀ x ∈ cube (cubeCenter Q) (Q.scale + 2), x ∈ patch W' L' ∧
      localScale W' L' x ∈ Set.Ico (Q.scale : ℝ) (Q.scale + 3)) ∧
    ∀ x ∈ cube (cubeCenter Q) (Q.scale + 2), ∀ y ∈ cube (cubeCenter Q) (Q.scale + 2),
      |localScale W' L' x - localScale W' L' y| ≤ (3 : ℝ) ^ (-Q.scale) * dist x y := by
  have h9 : cube (cubeCenter Q) (Q.scale + 2) = dilatedCube 9 Q := by
    rw [← dilatedCube_zpow_eq_cube Q 2]
    norm_num
  have h3 : (0 : ℝ) < (3 : ℝ) ^ Q.scale := zpow_pos three_pos _
  have hb := whitney_partition_b hQ
  have hrad : ∀ x ∈ dilatedCube 9 Q, (5 / 2 : ℝ) * 3 ^ Q.scale ≤ patchRadius W' L' x ∧
      patchRadius W' L' x < 3 ^ (Q.scale + 3) := by
    intro x hx
    refine ⟨hb.2.1 x hx, (hb.2.2.1 x (dilatedCube_mono Q (by norm_num) hx)).2.trans ?_⟩
    rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
    exact mul_lt_mul_of_pos_left (by norm_num) h3
  have hpos : ∀ x ∈ dilatedCube 9 Q, 0 < patchRadius W' L' x := fun x hx ↦
    (mul_pos (by norm_num) h3).trans_le (hrad x hx).1
  rw [h9]
  refine ⟨fun x hx ↦ ⟨hpos x hx, ?_, ?_⟩, fun x hx y hy ↦ ?_⟩
  · rw [localScale, Real.le_logb_iff_rpow_le (by norm_num) (hpos x hx), Real.rpow_intCast]
    exact le_trans (le_mul_of_one_le_left h3.le (by norm_num)) (hrad x hx).1
  · rw [localScale, Real.logb_lt_iff_lt_rpow (by norm_num) (hpos x hx),
      show (Q.scale : ℝ) + 3 = ((Q.scale + 3 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact (hrad x hx).2
  · have hlog : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le three_pos]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have key : ∀ a b : ℝ, (5 / 2 : ℝ) * 3 ^ Q.scale ≤ a → (5 / 2 : ℝ) * 3 ^ Q.scale ≤ b →
        Real.log a - Real.log b ≤ |a - b| * (3 : ℝ) ^ (-Q.scale) := by
      intro a b ha hb'
      have ha0 : 0 < a := (mul_pos (by norm_num) h3).trans_le ha
      have hb0 : 0 < b := (mul_pos (by norm_num) h3).trans_le hb'
      rw [← Real.log_div ha0.ne' hb0.ne', zpow_neg]
      refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
      rw [div_sub_one hb0.ne', div_eq_mul_inv]
      exact mul_le_mul (le_abs_self _)
        (inv_anti₀ h3 ((le_mul_of_one_le_left h3.le (by norm_num)).trans hb'))
        (inv_nonneg.2 hb0.le) (abs_nonneg _)
    have hr := abs_patchRadius_sub_le W' L' x y
    have hlip : |Real.log (patchRadius W' L' x) - Real.log (patchRadius W' L' y)| ≤
        (3 : ℝ) ^ (-Q.scale) * dist x y := by
      have hd : |patchRadius W' L' x - patchRadius W' L' y| ≤ dist x y :=
        hr.trans (by linarith only [dist_nonneg (x := x) (y := y)])
      have h30 : (0 : ℝ) ≤ (3 : ℝ) ^ (-Q.scale) := zpow_nonneg zero_le_three _
      rw [mul_comm]
      refine abs_sub_le_iff.2 ⟨(key _ _ (hrad x hx).1 (hrad y hy).1).trans
        (mul_le_mul_of_nonneg_right hd h30), (key _ _ (hrad y hy).1 (hrad x hx).1).trans
        (mul_le_mul_of_nonneg_right (by rwa [abs_sub_comm]) h30)⟩
    rw [localScale, localScale, Real.logb, Real.logb, ← sub_div, abs_div,
      abs_of_pos (zero_lt_one.trans_le hlog)]
    exact (div_le_self (abs_nonneg _) hlog).trans hlip

/-- The bounds for `σ̄_t` on a Whitney cube (`12:124`): on `9Q`, `σ̄_𝔩` is within
`C γ |log γ|² σ_Q` of `σ_Q = σ̄_{l+2}`, it lies in `[σ_Q/2, 2σ_Q]`, and it is Lipschitz with
constant `C γ |log γ|² σ_Q 3^{-l}`. -/
theorem exists_interpDiffusivity_patch_bounds (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ (W' : Set (Vec d)) (L' : ℤ), ∀ Q ∈ whitneyCubes W' L',
          let σQ := sigmaBar M (Q.scale + 2)
          let U := cube (cubeCenter Q) (Q.scale + 2)
          (∀ x ∈ U,
              |interpDiffusivity (sigmaBar M) (localScale W' L' x) - σQ| ≤
                  C * γ * |Real.log γ| ^ 2 * σQ ∧
                interpDiffusivity (sigmaBar M) (localScale W' L' x) ∈ Set.Icc (σQ / 2) (2 * σQ)) ∧
            LipschitzOnWith (C * γ * |Real.log γ| ^ 2 * σQ * (3 : ℝ) ^ (-Q.scale)).toNNReal
              (fun x ↦ interpDiffusivity (sigmaBar M) (localScale W' L' x)) U := by
  obtain ⟨C, γ₁, hC, hγ₁, hroot⟩ := Root.sigmaBar_root_bounds d hc
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set K : ℝ := 36 * C with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, min (min γ₁ (1 / 4)) (((32 * K)⁻¹) ^ 2), hK0.le,
    lt_min (lt_min hγ₁ (by norm_num)) (by positivity), fun γ M hM hγ W' L' Q hQ ↦ ?_⟩
  intro σQ U
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ4 : M.gamma ≤ 1 / 4 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr : M.gamma ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  set l := Q.scale
  set ℓ := |Real.log M.gamma| ^ 2 with hℓ
  have hσ : ∀ n, 0 < sigmaBar M n := fun n ↦ (Annealed.sigmaBar M n).2
  have hlog1 : 1 ≤ |Real.log M.gamma| := by
    have h1 : Real.log M.gamma ≤ -1 := by
      rw [Real.log_le_iff_le_exp hγ0, Real.exp_neg]
      refine hγ4.trans ?_
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact le_abs.2 (Or.inr (by linarith only [h1]))
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hlog1
  set D : ℝ := 18 * C * M.gamma * ℓ * σQ with hD
  have hD0 : 0 ≤ D := by
    have := (hσ (l + 2)).le
    positivity
  have hstep : ∀ a : ℤ, l ≤ a → a ≤ l + 2 → |sigmaBar M (a + 1) - sigmaBar M a| ≤ D := by
    intro a ha ha'
    have h := hroot M hcs hγr a (a + 1) (by omega)
    have h2 := (hroot M hcs hγr a (l + 2) ha').2.1
    change sigmaBar M a ≤ 2 * σQ at h2
    have hdef := h.2.2.2
    change |sigmaBar M (a + 1) / sigmaBar M a - 1| + _ ≤ _ at hdef
    have hgap : ((a + 1 : ℤ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
    rw [hgap, mul_one] at hdef
    have h3 : (3 : ℝ) ^ M.gamma ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ4])
    have hΘ : |sigmaBar M (a + 1) / sigmaBar M a - 1| ≤ 9 * C * M.gamma * ℓ := by
      refine (le_add_of_nonneg_right (abs_nonneg _)).trans (hdef.trans ?_)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (show 1 + ℓ ≤ 3 * ℓ by linarith only [hℓ1])
        (by positivity)) h3 (Real.rpow_nonneg zero_le_three _) (by positivity)).trans_eq (by ring)
    have heq : sigmaBar M (a + 1) - sigmaBar M a =
        (sigmaBar M (a + 1) / sigmaBar M a - 1) * sigmaBar M a := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (hσ a).ne']
    rw [heq, abs_mul, abs_of_pos (hσ a)]
    exact (mul_le_mul hΘ h2 (hσ a).le (by positivity)).trans_eq (by rw [hD]; ring)
  have hinterp : ∀ s ∈ Set.Ico (l : ℝ) (l + 3), ∀ t ∈ Set.Ico (l : ℝ) (l + 3),
      |interpDiffusivity (sigmaBar M) s - interpDiffusivity (sigmaBar M) t| ≤ D * |s - t| := by
    intro s hs t ht
    refine locEst_abs_interp_sub_le (hstep l le_rfl (by omega)) ?_ ?_ hs ht
    · simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num] using
        hstep (l + 1) (by omega) (by omega)
    · simpa only [add_assoc, show (2 : ℤ) + 1 = 3 by norm_num] using
        hstep (l + 2) (by omega) le_rfl
  have hsmall : K * M.gamma * ℓ ≤ 1 / 2 := by
    set q : ℝ := M.gamma ^ (1 / 4 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hγ0 _
    have hq4 : q ^ 4 = M.gamma := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]
      norm_num
    have hlog : |Real.log M.gamma| ≤ 4 * q⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hγ0.le (hγ4.trans (by norm_num))), ← hq4, Real.log_pow]
      have h := Real.log_le_self (inv_nonneg.2 hq0.le)
      rw [Real.log_inv] at h
      push_cast
      linarith only [h]
    have hq2 : q ^ 2 ≤ (32 * K)⁻¹ := by
      refine (pow_le_pow_iff_left₀ (sq_nonneg q) (by positivity) two_ne_zero).1 ?_
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hq4]
      exact hγ.trans (min_le_right _ _)
    have h1 : M.gamma * ℓ ≤ 16 * q ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlog 2) hγ0.le).trans_eq ?_
      rw [← hq4]
      field_simp
      ring
    calc K * M.gamma * ℓ = K * (M.gamma * ℓ) := by ring
      _ ≤ K * (16 * (32 * K)⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hq2 (by norm_num))) hK0.le
      _ = 1 / 2 := by field_simp; ring
  have h2D : 2 * D = K * M.gamma * ℓ * σQ := by rw [hD, hK]; ring
  have hDK : D ≤ K * M.gamma * ℓ * σQ := by linarith only [h2D, hD0]
  obtain ⟨hmem, hlip⟩ := locEst_localScale hQ
  refine ⟨fun x hx ↦ ?_, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · have ht := (hmem x hx).2
    have h2 : ((l : ℝ) + 2) ∈ Set.Ico (l : ℝ) (l + 3) := ⟨by linarith, by linarith⟩
    have h := hinterp _ ht _ h2
    rw [show (l : ℝ) + 2 = ((l + 2 : ℤ) : ℝ) by push_cast; ring, interpDiffusivity_intCast] at h
    have hdist : |localScale W' L' x - ((l + 2 : ℤ) : ℝ)| ≤ 2 := by
      push_cast
      exact abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hmain : |interpDiffusivity (sigmaBar M) (localScale W' L' x) - σQ| ≤
        K * M.gamma * ℓ * σQ :=
      h.trans ((mul_le_mul_of_nonneg_left hdist hD0).trans_eq (by rw [← h2D]; ring))
    refine ⟨hmain, ?_⟩
    have hhalf := abs_le.1 (hmain.trans (mul_le_mul_of_nonneg_right hsmall (hσ (l + 2)).le))
    have hQ0 : 0 < σQ := hσ (l + 2)
    exact ⟨by linarith only [hhalf.1], by linarith only [hhalf.2, hQ0]⟩
  · rw [Real.dist_eq, Real.coe_toNNReal _ (by have := (hσ (l + 2)).le; positivity)]
    refine (hinterp _ (hmem x hx).2 _ (hmem y hy).2).trans ?_
    refine (mul_le_mul hDK (hlip x hx y hy) (abs_nonneg _) (hD0.trans hDK)).trans_eq (by ring)

end AnomalousScaling.LocalStability
