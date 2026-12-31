module

public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Basic.OrderRange
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Arithmetic of the maximal-function ladder

The ceiling in the definition of the block length gives the uniform child
coefficient and the lower scale for the fluctuation estimate.
-/

public section

open Filter
open scoped Topology

namespace AZCondensed.Maximal

private theorem ladder_blockLength_pos {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    0 < blockLength γ :=
  Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))

private theorem ladder_blockLength_one_le {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    1 ≤ (blockLength γ : ℝ) := by
  exact_mod_cast (show 1 ≤ blockLength γ from ladder_blockLength_pos hγ hγ₁)

/-- Equation (6.22). The child coefficient is at most twice the inverse quarter power of the block
scale, uniformly in the orders and in the two ladder indices. -/
theorem exists_child_scale_coefficient_bound :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ p : ℝ), 0 < γ → γ ≤ γ₀ → 2 ≤ p →
        p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (g₀ : ℤ) (a b : ℕ), a < b →
        let h := blockLength γ
        let g (i : ℕ) := g₀ + (i : ℤ) * h
        (3 : ℝ) ^ (-((g b - g a : ℤ) : ℝ) / 4) + Real.sqrt (8 * p * γ) ≤
          (3 : ℝ) ^ (-(h : ℝ) / 4) *
            (1 + C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) ∧
        (3 : ℝ) ^ (-(h : ℝ) / 4) *
            (1 + C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) ≤
          2 * (3 : ℝ) ^ (-(h : ℝ) / 4) := by
  let C := Real.sqrt 8 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun γ : ℝ => C * γ ^ (1 / 16 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hr := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 16)).continuousAt
      (x := (0 : ℝ))
    simpa only [Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0), mul_zero] using
      tendsto_const_nhds.mul (hr.continuousWithinAt (s := Set.Ioi 0))
  have hs : ∀ᶠ γ in 𝓝[>] (0 : ℝ), C * γ ^ (1 / 16 : ℝ) ≤ 1 ∧ γ ≤ 1 / 4 := by
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with γ hγ hγ₄
    exact ⟨hγ.le, hγ₄.2⟩
  obtain ⟨γ₀, hγ₀, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1 hs
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ p hγ hγ₀' hp hrange g₀ a b hab h g
  obtain ⟨hsmall', hγ₄⟩ := hsmall ⟨hγ, hγ₀'⟩
  have hγ₁ : γ < 1 := by linarith
  have hhZ : 0 < h := ladder_blockLength_pos hγ hγ₁
  have hh : 0 < (h : ℝ) := Int.cast_pos.2 hhZ
  have hh₁ : 1 ≤ (h : ℝ) := ladder_blockLength_one_le hγ hγ₁
  have hgap : h ≤ g b - g a := by
    have hab' : (a : ℤ) + 1 ≤ b := by exact_mod_cast hab
    have hmul := mul_le_mul_of_nonneg_right hab' hhZ.le
    dsimp only [g]
    rw [add_mul, one_mul] at hmul
    omega
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hchild : (3 : ℝ) ^ (-((g b - g a : ℤ) : ℝ) / 4) ≤ 3 ^ (-(h : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by
        have hg : (h : ℝ) ≤ ((g b - g a : ℤ) : ℝ) := by exact_mod_cast hgap
        linarith only [hg])
  have hceil : (h : ℝ) ≤ -(3 / 4 : ℝ) * Real.logb 3 γ + 1 := by
    calc
      _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| + 1 := (Int.ceil_lt_add_one _).le
      _ = _ := by rw [abs_of_neg (Real.logb_neg (by norm_num) hγ hγ₁)]; ring
  have hbase : (3 : ℝ) ^ (-1 / 4 : ℝ) * γ ^ (3 / 16 : ℝ) ≤ 3 ^ (-(h : ℝ) / 4) := by
    rw [← Real.rpow_logb hthree (by norm_num) hγ, ← Real.rpow_mul hthree.le,
      ← Real.rpow_add hthree]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hceil])
  have hroot : Real.sqrt (8 * p * γ) ≤ Real.sqrt 8 * γ ^ (1 / 4 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hb := (order_range_bounds hγ hγ₄ hp hrange).2
    rw [Real.div_rpow hγ.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le] at hb
    calc
      _ ≤ Real.sqrt 8 * (γ ^ (1 / 4 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hb) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hfactor : Real.sqrt 8 * γ ^ (1 / 4 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ) ≤
      3 ^ (-(h : ℝ) / 4) * (C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) := by
    calc
      _ = (3 ^ (-1 / 4 : ℝ) * γ ^ (3 / 16 : ℝ)) *
          (C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) := by
        dsimp only [C]
        calc
          _ = Real.sqrt 8 * (3 ^ (-1 / 4 : ℝ) * 3 ^ (1 / 4 : ℝ)) *
              (γ ^ (3 / 16 : ℝ) * γ ^ (1 / 16 : ℝ)) * (h : ℝ) ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_add hthree, ← Real.rpow_add hγ]
            norm_num
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (by positivity)
  constructor
  · linarith only [hchild, hroot, hfactor, show
      (3 : ℝ) ^ (-(h : ℝ) / 4) * (1 + C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) =
      3 ^ (-(h : ℝ) / 4) + 3 ^ (-(h : ℝ) / 4) * (C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) by ring]
  · have hhpower : (h : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hh₁ (by norm_num)
    have hcsmall := mul_le_mul hsmall' hhpower (Real.rpow_nonneg hh.le _) zero_le_one
    have hf : 1 + C * γ ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ) ≤ 2 := by
      linarith only [hcsmall]
    calc
      _ ≤ (3 : ℝ) ^ (-(h : ℝ) / 4) * 2 := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := mul_comm _ _

private theorem ladder_blockLength_tendsto_atTop :
    Tendsto (fun γ : ℝ => (blockLength γ : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 3))
    (-(4 / 3) * t)] with γ hγ
  calc
    t ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
    _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
    _ ≤ (blockLength γ : ℝ) := Int.le_ceil _

private theorem ladder_blockLength_mul_sqrt_tendsto_zero :
    Tendsto (fun γ : ℝ => (blockLength γ : ℝ) * Real.sqrt γ) (𝓝[>] 0) (𝓝 0) := by
  have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hlog : Tendsto (fun γ : ℝ => Real.log γ * Real.sqrt γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hroot : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt
    rw [Real.sqrt_zero] at hs
    exact hs.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun γ : ℝ => -(3 / 4 / Real.log 3) * (Real.log γ * Real.sqrt γ) + Real.sqrt γ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hlog).add hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with γ hγ
    exact mul_nonneg (Int.cast_nonneg (Int.ceil_nonneg (by positivity))) (Real.sqrt_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ
    have hb : (blockLength γ : ℝ) ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| + 1 :=
      (Int.ceil_lt_add_one _).le
    have habs : |Real.logb 3 γ| = -Real.log γ / Real.log 3 := by
      rw [Real.logb, abs_div, abs_of_pos hlog3, abs_of_nonpos (Real.log_nonpos hγ.1.le hγ.2)]
    rw [habs] at hb
    calc
      _ ≤ ((3 / 4 : ℝ) * (-Real.log γ / Real.log 3) + 1) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ = -(3 / 4 / Real.log 3) * (Real.log γ * Real.sqrt γ) + Real.sqrt γ := by ring

private theorem ladder_fluctuation_order_bound {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ p →
        p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        (C₁ + 1) * (p + (blockLength γ : ℝ)) ≤ γ ^ (-1 / 2 : ℝ) := by
  have ht₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    ladder_blockLength_tendsto_atTop
  have ht : Tendsto (fun γ : ℝ => (C₁ + 1) * ((blockLength γ : ℝ) ^ (-1 / 2 : ℝ) +
      (blockLength γ : ℝ) * Real.sqrt γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, zero_add, mul_zero] using
      tendsto_const_nhds.mul (ht₁.add ladder_blockLength_mul_sqrt_tendsto_zero)
  have he := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1 he
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro γ p hγ hγδ hp hrange
  have hγ₄ := hγδ.trans (min_le_right _ _)
  have hs := (order_range_bounds hγ hγ₄ hp hrange).1
  have hre : (C₁ + 1) * (p + (blockLength γ : ℝ)) * Real.sqrt γ ≤ 1 := by
    calc
      _ = (C₁ + 1) * (p * Real.sqrt γ + (blockLength γ : ℝ) * Real.sqrt γ) := by ring
      _ ≤ (C₁ + 1) * ((blockLength γ : ℝ) ^ (-1 / 2 : ℝ) + (blockLength γ : ℝ) * Real.sqrt γ) :=
        mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by linarith only [hC₁])
      _ ≤ 1 := (hsmall (show γ ∈ Set.Ioc 0 δ from ⟨hγ, hγδ.trans (min_le_left _ _)⟩)).le
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow,
    ← one_div]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).2 hre

/-- Proposition 8.4 (fluctuation scale) (the proof of Proposition 8.4, `6074`). The lower scale
given by the ceiling formula is the endpoint or an earlier ladder scale. Its gap is bounded above
and below as stated. -/
theorem exists_fluctuation_scale_gap (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ p C₀ : ℝ) (n g₀ : ℤ) (J k : ℕ),
        (max 256 (3 * (J : ℝ))) ≤ C₀ → 64 ≤ J → 3 * J ≤ k →
        0 < γ → γ ≤ γ₀ → γ ≤ C₀⁻¹ → 2 ≤ p →
        p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
        n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      let h := blockLength γ
      let L' := g₀ + (k : ℤ) * h - ((J : ℤ) + 1) * h
      let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
      (j = n + 2 ∨ ∃ a : ℕ, a ≤ k - 1 - J ∧ j = g₀ + (a : ℤ) * h) ∧
        h ≤ L' - j ∧ ((L' - j : ℤ) : ℝ) ≤ (C₁ + 1) * (p + (h : ℝ)) ∧
        (C₁ + 1) * (p + (h : ℝ)) ≤ γ ^ (-1 / 2 : ℝ) ∧
        (n + 2 < j → C₁ * (p + (h : ℝ)) ≤ ((L' - j : ℤ) : ℝ)) := by
  obtain ⟨γ₀, hγ₀, hγ₀₄, horder⟩ := ladder_fluctuation_order_bound hC₁
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p C₀ n g₀ J k hC₀ hJ hk hγ hγmax _hγC₀ hp hrange hg₀ hg₁ h L' j
  have hh : 0 < h := ladder_blockLength_pos hγ (by linarith only [hγmax, hγ₀₄])
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hC₀₁ : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hC₀inv : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC₀₁
  have hp0 : 0 ≤ p := by linarith
  have hprange : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hpos := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hpos.le, ← mul_assoc, one_pow]
    exact hrange.trans hC₀inv
  let i := k - 1 - J
  have hi : 1 ≤ i := by omega
  have hicast : (i : ℤ) = (k : ℤ) - (J : ℤ) - 1 := by
    dsimp [i]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have hL : L' = g₀ + (i : ℤ) * h := by dsimp only [L']; rw [hicast]; ring
  let t : ℝ := C₁ * (1 + p / (h : ℝ))
  let r : ℤ := ⌈t⌉
  have ht : 1 ≤ t := (le_mul_of_one_le_right (by linarith : 0 ≤ C₁)
    (le_add_of_nonneg_right (div_nonneg hp0 hhR.le))).trans' hC₁
  have hr : 1 ≤ r := by exact_mod_cast ht.trans (Int.le_ceil t)
  have hj : j = max (n + 2) (L' - h * r) := rfl
  have hjlo : L' - h * r ≤ j := hj ▸ le_max_right _ _
  have hLlo : n + 2 + h ≤ L' := by
    rw [hL]
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ i by exact_mod_cast hi) hh.le
    rw [one_mul] at hm
    omega
  have hjhi : j ≤ L' - h := by
    rw [hj]
    apply max_le (by omega)
    have hm := mul_le_mul_of_nonneg_left hr hh.le
    rw [mul_one] at hm
    omega
  have hgap : ((L' - j : ℤ) : ℝ) ≤ (h : ℝ) * r := by
    exact_mod_cast (show L' - j ≤ h * r by omega)
  have ht_mul : (h : ℝ) * t = C₁ * (p + (h : ℝ)) := by
    dsimp only [t]
    field_simp
    ring
  have hgaphi : ((L' - j : ℤ) : ℝ) ≤ (C₁ + 1) * (p + (h : ℝ)) := calc
    _ ≤ (h : ℝ) * r := hgap
    _ ≤ (h : ℝ) * (t + 1) := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one t).le hhR.le
    _ = C₁ * (p + (h : ℝ)) + (h : ℝ) := by rw [mul_add, ht_mul, mul_one]
    _ ≤ _ := by linarith only [hp]
  refine ⟨?_, by omega, hgaphi, horder γ p hγ hγmax hp hprange, ?_⟩
  · by_cases hjend : j = n + 2
    · exact Or.inl hjend
    · have hjeq : j = L' - h * r := by rw [hj] at hjend ⊢; exact max_eq_right (le_of_not_ge (fun h => hjend (max_eq_left h)))
      have hn : n + 2 < j := lt_of_le_of_ne (hj ▸ le_max_left _ _) (Ne.symm hjend)
      have ha : 0 ≤ (i : ℤ) - r := by
        by_contra! hneg
        have hm := mul_le_mul_of_nonneg_right (show (i : ℤ) - r ≤ -1 by omega) hh.le
        rw [neg_one_mul] at hm
        have he : j = g₀ + ((i : ℤ) - r) * h := by rw [hjeq, hL]; ring
        omega
      let a := ((i : ℤ) - r).toNat
      have haeq : (a : ℤ) = (i : ℤ) - r := Int.toNat_of_nonneg ha
      have hale : a ≤ i := by exact_mod_cast (show (a : ℤ) ≤ i by omega)
      exact Or.inr ⟨a, hale, by rw [haeq, hjeq, hL]; ring⟩
  · intro hn
    have hjeq : j = L' - h * r := by
      rw [hj] at hn ⊢
      exact max_eq_right (by omega)
    rw [hjeq, sub_sub_cancel, Int.cast_mul, ← ht_mul]
    exact mul_le_mul_of_nonneg_left (Int.le_ceil t) hhR.le

end AZCondensed.Maximal
