module

public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Maximal.Order.Small
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summation and absorption of the ladder weights. -/

public section

open scoped BigOperators Topology
open Filter

namespace AZCondensed.Maximal

private theorem absorption_h_tendsto :
    Tendsto (fun γ : ℝ => (blockLength γ : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 3))
    (-(4 / 3) * t)] with γ hγ
  calc
    t ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
    _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
    _ ≤ (blockLength γ : ℝ) := Int.le_ceil _

private theorem absorption_sum_le {d : ℕ} (hd : 2 ≤ d) {h t : ℝ}
    (hh : 1 ≤ h) (ht : t ≤ (d : ℝ) / 2) (b : ℕ) :
    (∑ l ∈ Finset.range (b + 1), (3 : ℝ) ^ (-(d : ℝ) * l * h + t * (l + 1) * h)) ≤
      2 * (3 : ℝ) ^ (t * h) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ ∑ l ∈ Finset.range (b + 1), (3 : ℝ) ^ (t * h) * (1 / (2 : ℝ)) ^ l := by
      apply Finset.sum_le_sum
      intro l _
      have hl : 0 ≤ (l : ℝ) := by positivity
      have he : -(d : ℝ) * l * h + t * (l + 1) * h ≤ t * h - l := by
        have h1 := mul_le_mul_of_nonneg_right ht (mul_nonneg hl (show 0 ≤ h by linarith))
        have h2 := mul_le_mul_of_nonneg_right hh hl
        have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (d : ℝ) / 2 by linarith)
          (mul_nonneg hl (show 0 ≤ h by linarith))
        nlinarith only [h1, h2, h3]
      calc
        _ ≤ (3 : ℝ) ^ (t * h - l) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
        _ = (3 : ℝ) ^ (t * h) * ((3 : ℝ)⁻¹) ^ l := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
            Real.rpow_natCast, inv_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = (3 : ℝ) ^ (t * h) * ∑ l ∈ Finset.range (b + 1), (1 / (2 : ℝ)) ^ l := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)

/-- Proposition 6.3 (absorption). The expected pair-sum bound from the preceding step implies the
uniform comparison of the finite maxima. This numerical step uses the exact preceding scalar
inequality, in the case where both maxima are finite. -/
theorem ladder_absorption_of_inputs (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K γ₀ : ℝ, 1 ≤ K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (b : ℕ) (A B : ℝ), 1 ≤ A → 1 ≤ B →
      let h := (blockLength γ : ℝ)
      A ^ (2 * p) ≤ C ^ p * A ^ p * (B + (3 : ℝ) ^ (-h / 4) * A) ^ p *
          (∑ a ∈ Finset.range b, (3 : ℝ) ^
            (-(d : ℝ) * ((b : ℝ) - a - 1) * h + C * p * Real.sqrt γ * ((b : ℝ) - a) * h)) +
          C ^ p * (3 : ℝ) ^ (-(d : ℝ) * b * h + C * p * Real.sqrt γ * (b + 1) * h) →
      A ≤ K * B := by
  let L : ℝ := 2 * C * (3 : ℝ) ^ C
  have hL : 1 ≤ L := by
    have hpow : 1 ≤ (3 : ℝ) ^ C := Real.one_le_rpow (by norm_num) (by linarith)
    dsimp [L]
    nlinarith only [hC, hpow, mul_nonneg (show 0 ≤ C - 1 by linarith)
      (show 0 ≤ (3 : ℝ) ^ C - 1 by linarith)]
  obtain ⟨δ, hδ, horder⟩ := order_small_bounds 1 zero_lt_one
  let H := max 1 (C ^ 2)
  have hevent : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      H ≤ (blockLength γ : ℝ) ∧ (3 : ℝ) ^ (-(blockLength γ : ℝ) / 4) ≤ 1 / (2 * L) := by
    have hsmall : Tendsto (fun γ : ℝ => (3 : ℝ) ^ (-(blockLength γ : ℝ) / 4))
        (𝓝[>] 0) (𝓝 0) := by
      have ht := (tendsto_rpow_atTop_of_base_lt_one ((3 : ℝ) ^ (-1 / 4 : ℝ)) (by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-1 / 4 : ℝ)
        linarith)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (by norm_num : (-1 / 4 : ℝ) < 0))).comp
        absorption_h_tendsto
      convert ht using 1
      ext γ
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    filter_upwards [tendsto_atTop.1 absorption_h_tendsto H,
      hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * L) by positivity))] with γ hH hsmall'
    exact ⟨hH, hsmall'.le⟩
  obtain ⟨δ', hδ', hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1 hevent
  refine ⟨2 * L, min δ' (min δ (1 / 4)), by linarith, by positivity,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ p hγ hγ₀ hp hrange b A B hA hB h hestimate
  have hγ₄ : γ ≤ 1 / 4 := hγ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hH, hLsmall⟩ := hsmall ⟨hγ, hγ₀.trans (min_le_left _ _)⟩
  change max 1 (C ^ 2) ≤ h at hH
  change (3 : ℝ) ^ (-h / 4) ≤ 1 / (2 * L) at hLsmall
  have hh : 1 ≤ h := (le_max_left _ _).trans hH
  have hhC : C ^ 2 ≤ h := (le_max_right _ _).trans hH
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : C ≤ Real.sqrt h := (Real.le_sqrt (by linarith) (by linarith)).2 hhC
  have ht : C * p * Real.sqrt γ ≤ (d : ℝ) / 2 := by
    have hr := (order_range_bounds hγ hγ₄ hp hrange).1
    change p * Real.sqrt γ ≤ h ^ (-1 / 2 : ℝ) at hr
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith : 0 ≤ h),
      ← Real.sqrt_eq_rpow] at hr
    calc
      _ = C * (p * Real.sqrt γ) := by ring
      _ ≤ C * (Real.sqrt h)⁻¹ := mul_le_mul_of_nonneg_left hr (by linarith)
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 (by linarith))]
        exact hroot
      _ ≤ _ := by linarith
  have hhγ : Real.sqrt γ * h ≤ 1 := by
    have horder' := (horder γ hγ (hγ₀.trans (min_le_right _ _)) p hp hrange).2
    have hs : Real.sqrt γ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (by nlinarith only [hp, hγ])
    have hhpow : h ≤ h ^ 4 := by
      calc
        h = h ^ (1 : ℕ) := by rw [pow_one]
        _ ≤ _ := pow_le_pow_right₀ hh (by norm_num)
    exact (by
      rw [mul_comm]
      exact (mul_le_mul hhpow hs (Real.sqrt_nonneg _) (by positivity)).trans horder')
  let t := C * p * Real.sqrt γ
  let E := B + (3 : ℝ) ^ (-h / 4) * A
  have hE : 1 ≤ E := by dsimp [E]; nlinarith only [hB, show 0 ≤ (3 : ℝ) ^ (-h / 4) * A by positivity]
  have hAE : 1 ≤ A ^ p * E ^ p := by
    have h1 := Real.one_le_rpow hA (by linarith : 0 ≤ p)
    have h2 := Real.one_le_rpow hE (by linarith : 0 ≤ p)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hreflect :
      (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-(d : ℝ) * ((b : ℝ) - a - 1) * h + t * ((b : ℝ) - a) * h)) =
        ∑ l ∈ Finset.range b, (3 : ℝ) ^ (-(d : ℝ) * l * h + t * (l + 1) * h) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : l < b := Finset.mem_range.mp hl
    rw [Nat.cast_sub (show l ≤ b - 1 by omega), Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
    congr 1
    ring
  have hcombine : A ^ (2 * p) ≤
      C ^ p * A ^ p * E ^ p * (∑ l ∈ Finset.range (b + 1),
        (3 : ℝ) ^ (-(d : ℝ) * l * h + t * (l + 1) * h)) := by
    change A ^ (2 * p) ≤ C ^ p * A ^ p * E ^ p *
      (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-(d : ℝ) * ((b : ℝ) - a - 1) * h + t * ((b : ℝ) - a) * h)) +
      C ^ p * (3 : ℝ) ^ (-(d : ℝ) * b * h + t * (b + 1) * h) at hestimate
    rw [hreflect] at hestimate
    refine hestimate.trans ?_
    rw [Finset.sum_range_succ, mul_add (C ^ p * A ^ p * E ^ p)]
    apply add_le_add_right
    calc
      _ = C ^ p * 1 * (3 : ℝ) ^ (-(d : ℝ) * b * h + t * (b + 1) * h) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_assoc (C ^ p)]
        exact mul_le_mul_of_nonneg_left hAE (by positivity)
  have hbound : A ^ (2 * p) ≤ C ^ p * A ^ p * E ^ p * (2 * (3 : ℝ) ^ (t * h)) :=
    hcombine.trans (mul_le_mul_of_nonneg_left
    (absorption_sum_le hd hh ht b) (by positivity))
  have htake := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ (2 * p)) hbound (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (by linarith : 0 ≤ A), show 2 * p * (1 / p) = ((2 : ℕ) : ℝ) by field_simp; norm_num,
    Real.rpow_natCast] at htake
  -- Extract the pth root of each factor.
  rw [Real.mul_rpow (by positivity : 0 ≤ C ^ p * A ^ p * E ^ p)
    (by positivity : 0 ≤ 2 * (3 : ℝ) ^ (t * h))] at htake
  rw [one_div, Real.mul_rpow (by positivity : 0 ≤ C ^ p * A ^ p) (by positivity : 0 ≤ E ^ p),
    Real.mul_rpow (by positivity : 0 ≤ C ^ p) (by positivity : 0 ≤ A ^ p),
    Real.rpow_rpow_inv (by linarith : 0 ≤ C) (by linarith : p ≠ 0),
    Real.rpow_rpow_inv (by linarith : 0 ≤ A) (by linarith : p ≠ 0),
    Real.rpow_rpow_inv (by linarith : 0 ≤ E) (by linarith : p ≠ 0),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (3 : ℝ) ^ (t * h)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at htake
  have hex : t * h * (1 / p) = C * (Real.sqrt γ * h) := by
    dsimp [t]
    field_simp
  rw [one_div] at hex
  rw [hex] at htake
  have hp2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ (by linarith : 0 < p)).2 (by linarith))
      _ = _ := Real.rpow_one _
  have hp3 : (3 : ℝ) ^ (C * (Real.sqrt γ * h)) ≤ 3 ^ C :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [mul_le_mul_of_nonneg_left hhγ (show 0 ≤ C by linarith)])
  have hfinal : A ^ 2 ≤ L * A * E := by
    calc
      _ ≤ C * A * E * (2 ^ (1 / p) * 3 ^ (C * (Real.sqrt γ * h))) := by simpa only [one_div] using htake
      _ ≤ C * A * E * (2 * 3 ^ C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hp2 hp3 (by positivity) (by positivity)) (by positivity)
      _ = _ := by dsimp [L]; ring
  have hcoef : L * (3 : ℝ) ^ (-h / 4) ≤ 1 / 2 := by
    have hpos : 0 < L := by linarith
    have htmp := (le_div_iff₀ (show 0 < 2 * L by positivity)).1 hLsmall
    nlinarith only [htmp]
  have hcancel : A ≤ L * E := by
    apply le_of_mul_le_mul_left (a := A) _ (show 0 < A by linarith)
    nlinarith only [hfinal]
  have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ A by linarith)
  dsimp only [E] at hcancel
  nlinarith only [hcancel, hmul]

end AZCondensed.Maximal
