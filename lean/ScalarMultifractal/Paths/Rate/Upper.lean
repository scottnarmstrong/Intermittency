module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import ScalarMultifractal.Paths.Rate.Selection

import IntermittentField.Block.Remainders.Columns
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Paths.Rate.Annealed
import ScalarMultifractal.Paths.Rate.Depth
import ScalarMultifractal.Paths.Rate.Increment

/-!
# The upper bound at a fixed law

`sections/12-paths.tex:36-52` (Step 2 of the proof of Theorem 3.20). In the regime `3^N (ν_k / s₀(m_k))^{κ'/p} → 0`,
eventually `S^L_p ≤ 3^{np + (ξ_p + ε) N}` for every unit slope: the annealed bound is used with cells of scale
`n + δN`, `δ` small.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

/-- The three terms of the annealed bound at the depth `N`, with cells of relative scale `j ≤ δN < j + 1`. -/
private theorem sum_le_three_rpow {C C₂ Cs c p a x ε δ N j η E : ℝ} (hC : 0 < C) (hC₂ : 0 < C₂) (hCs : 0 < Cs)
    (hc : 0 < c) (hp : 0 < p) (ha : 0 ≤ a) (hax : a ≤ x + ε / 2) (hx : 0 < x) (hε : 0 < ε)
    (hδ : p * δ ≤ ε / 4) (hN : 0 ≤ N) (hj0 : 0 ≤ j) (hj : j ≤ δ * N) (hE : (9 : ℝ) ^ (δ * N) ≤ E)
    (hη0 : 0 ≤ η) (hη : (3 : ℝ) ^ N * η ≤ 1)
    (h1 : 3 * (C * C₂ * (3 : ℝ) ^ (2 * p)) * (3 : ℝ) ^ (-(ε / 4 * N)) ≤ 1)
    (h2 : 3 * (C * Cs ^ p) * (3 : ℝ) ^ (-(ε * N)) ≤ 1)
    (h3 : 3 * C * (3 : ℝ) ^ (p * N) * Real.exp (-(c * (9 : ℝ) ^ (δ * N))) ≤ 1) :
    C * (C₂ * (3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-((p - a) * (N - j - 2))) + (Cs * (3 : ℝ) ^ N * η) ^ p) +
      C * (3 : ℝ) ^ (N * p) * Real.exp (-(c * E)) ≤ (3 : ℝ) ^ ((x + ε) * N) := by
  have h30 : (0 : ℝ) < 3 := by norm_num
  have h31 : (1 : ℝ) ≤ 3 := by norm_num
  have hR : 1 ≤ (3 : ℝ) ^ ((x + ε) * N) := Real.one_le_rpow h31 (by positivity)
  have t1 : 3 * (C * (C₂ * (3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-((p - a) * (N - j - 2))))) ≤ (3 : ℝ) ^ ((x + ε) * N) := by
    have e : (3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-((p - a) * (N - j - 2))) ≤
        (3 : ℝ) ^ (2 * p) * (3 : ℝ) ^ (-(ε / 4 * N)) * (3 : ℝ) ^ ((x + ε) * N) := by
      rw [← Real.rpow_add h30, ← Real.rpow_add h30, ← Real.rpow_add h30]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      have i1 : (p - a) * j ≤ p * (δ * N) := mul_le_mul (by linarith) hj hj0 hp.le
      have i2 : p * δ * N ≤ ε / 4 * N := mul_le_mul_of_nonneg_right hδ hN
      have i3 : a * N ≤ (x + ε / 2) * N := mul_le_mul_of_nonneg_right hax hN
      linarith
    calc _ = 3 * (C * C₂) * ((3 : ℝ) ^ (N * p) * (3 : ℝ) ^ (-((p - a) * (N - j - 2)))) := by ring
      _ ≤ 3 * (C * C₂) * ((3 : ℝ) ^ (2 * p) * (3 : ℝ) ^ (-(ε / 4 * N)) * (3 : ℝ) ^ ((x + ε) * N)) := by gcongr
      _ = 3 * (C * C₂ * (3 : ℝ) ^ (2 * p)) * (3 : ℝ) ^ (-(ε / 4 * N)) * (3 : ℝ) ^ ((x + ε) * N) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h1
  have t2 : 3 * (C * (Cs * (3 : ℝ) ^ N * η) ^ p) ≤ (3 : ℝ) ^ ((x + ε) * N) := by
    have e : (Cs * (3 : ℝ) ^ N * η) ^ p ≤ Cs ^ p := by
      refine Real.rpow_le_rpow (by positivity) ?_ hp.le
      rw [mul_assoc]
      exact mul_le_of_le_one_right hCs.le hη
    have h2' : 3 * (C * Cs ^ p) ≤ (3 : ℝ) ^ (ε * N) := by
      rwa [Real.rpow_neg h30.le, ← div_eq_mul_inv, div_le_one (by positivity)] at h2
    calc _ ≤ 3 * (C * Cs ^ p) := by gcongr
      _ ≤ _ := h2'.trans (Real.rpow_le_rpow_of_exponent_le h31 (by nlinarith only [hx, hN]))
  have t3 : 3 * (C * (3 : ℝ) ^ (N * p) * Real.exp (-(c * E))) ≤ (3 : ℝ) ^ ((x + ε) * N) := by
    refine le_trans ?_ (h3.trans hR)
    rw [mul_comm N p, ← mul_assoc, ← mul_assoc]
    gcongr
  linarith

/-- **Step 2, the upper bound for `S^L_p`.** -/
theorem exists_lagStructureFn_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ s₀ : ℤ → ℝ, (∀ m, 0 < s₀ m) → ∀ κ' Csel : ℝ, 0 < Csel →
    (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m →
      (∫⁻ ω, ivlim_osc m ξ ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (Csel * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p))) →
    ∀ x : ℝ, 0 < x → x < p → (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → Tendsto (fun k : ℕ ↦
      Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) →
    ∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ), Tendsto (fun k ↦ m k - n k) atTop atTop →
    (∀ k, ν k ≤ s₀ (m k)) →
    Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ (κ' / p)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagStructureFn { M with nu := ν k, nu_pos := hν k } hd hγ p (m k) (n k) ξ ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε) * ((m k - n k : ℤ) : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HA⟩ := exists_lagStructureFn_le d hd cstar hcstar
  obtain ⟨c, γ₂, hc, hγ₂, HI⟩ := exists_lintegral_incAvg_le d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨c, min γ₁ (min γ₂ γ₃), hc, by positivity, ?_⟩
  intro γ hγ hle p hp hpc M hM hRot s₀ hs₀ κ' Csel hCsel hsel x hx hxp hlim ν hν m n hmn hνs hreg ε hε
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃⟩ := hle
  have hp0 : 0 < p := by linarith
  obtain ⟨C, c₁, J, hC, hc₁, HA⟩ := HA γ hγ hle₁ p hp0
  set e : Vec d := Pi.single ⟨0, by omega⟩ 1 with he
  have he1 : Book.Ch02.vecNorm e = 1 := bkrem_vecNorm_single _
  set a : ℝ := min p (x + ε / 2) with ha
  have hxa : x < a := lt_min hxp (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_forall_rate_bounds (S := fun N hN ↦ inviscidStructureFn M e p N hN) (half_pos hx)
    (half_lt_self hx) hxa (fun N hN ↦ ((HV γ hγ.1 hle₃ M hM hRot e he1 p hp0).2 N hN).2.2) (hlim e he1)
  obtain ⟨C₂, K₀, hC₂, HI⟩ := HI γ hγ.1 hle₂ p hp hpc M hM hRot e he1 a N₀ (hx.trans hxa).le (min_le_left _ _)
    fun N hN h ↦ (hN₀ N hN h).2
  set δ : ℝ := min (ε / (4 * p)) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδp : p * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hp0.le).trans_eq ?_
    field_simp
  have hmnR : Tendsto (fun k ↦ ((m k : ℝ) - n k)) atTop atTop :=
    (tendsto_intCast_atTop_atTop.comp hmn).congr fun k ↦ by simp
  have t1 := (tendsto_const_mul_rpow_mul_three_rpow_neg (3 * (C * C₂ * (3 : ℝ) ^ (2 * p))) 0
    (by positivity : 0 < ε / 4)).comp hmnR
  have t2 := (tendsto_const_mul_rpow_mul_three_rpow_neg (3 * (C * Csel ^ p)) 0 hε).comp hmnR
  have t3 := (tendsto_const_mul_three_rpow_mul_exp_neg (3 * C) p hc₁ hδ0).comp hmnR
  filter_upwards [hmnR.eventually_ge_atTop (max 6 (max (2 * K₀ + 4) ((J + 1) / δ))),
    hreg.eventually (gt_mem_nhds one_pos), t1.eventually (gt_mem_nhds one_pos),
    t2.eventually (gt_mem_nhds one_pos), t3.eventually (gt_mem_nhds one_pos)] with k hk1 hk2 hk3 hk4 hk5 ξ hξ
  simp only [Function.comp_apply, Real.rpow_zero, mul_one] at hk3 hk4 hk5
  simp only [max_le_iff] at hk1
  obtain ⟨hN6, hNK, hNJ⟩ := hk1
  set N : ℝ := (m k : ℝ) - n k with hN
  have hN0 : 0 ≤ N := by linarith
  set j : ℕ := ⌊δ * N⌋₊ with hj
  have hj1 : (j : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have hj2 : δ * N < j + 1 := Nat.lt_floor_add_one _
  have hjN : (j : ℝ) ≤ N / 2 := hj1.trans (by
    have := mul_le_mul_of_nonneg_right (min_le_right (ε / (4 * p)) (1 / 2)) hN0
    linarith)
  have hJj : J ≤ j := by
    rw [div_le_iff₀' hδ0] at hNJ
    refine Nat.le_floor ?_
    linarith
  have hjm : n k + j + 3 ≤ m k := by
    have : ((n k + j + 3 : ℤ) : ℝ) ≤ m k := by push_cast; linarith
    exact_mod_cast this
  have hKK : K₀ ≤ m k - n k - j - 2 := by
    have : (K₀ : ℝ) ≤ ((m k - n k - j - 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨hmeas, hI⟩ := HI ξ hξ (m k) _ hKK
  rw [show m k - (m k - n k - j - 2) = n k + j + 2 by ring] at hmeas hI
  set η : ℝ := (ν k / s₀ (m k)) ^ (κ' / p) with hη
  have hη0 : 0 ≤ η := Real.rpow_nonneg (div_nonneg (hν k).le (hs₀ _).le) _
  have hS : ∫⁻ ω, ivlim_osc (m k) ξ ω (ν k) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal ((Csel * (3 : ℝ) ^ (m k) * η) ^ p) := by
    have h := hsel (m k) ξ ⟨ν k, hν k⟩ (hνs k)
    rw [hξ, mul_one, one_div, ENNReal.rpow_inv_le_iff hp0,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h
    exact h
  have h := HA { M with nu := ν k, nu_pos := hν k } hM hRot (m k) (n k) j hJj hjm ξ hξ hmeas
  refine h.trans ((add_le_add (mul_le_mul' le_rfl (add_le_add hI hS)) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3N : (3 : ℝ) ^ (m k - n k) = (3 : ℝ) ^ N := by rw [← Real.rpow_intCast, Int.cast_sub]
  have h3m : (3 : ℝ) ^ (m k) = (3 : ℝ) ^ (n k) * (3 : ℝ) ^ N := by
    rw [← h3N, ← zpow_add₀ (by norm_num), add_sub_cancel]
  have h3mp : ((3 : ℝ) ^ (m k)) ^ p = (3 : ℝ) ^ ((n k : ℝ) * p) * (3 : ℝ) ^ (N * p) := by
    rw [h3m, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num)]
  have h3η : (Csel * (3 : ℝ) ^ (m k) * η) ^ p = (3 : ℝ) ^ ((n k : ℝ) * p) * (Csel * (3 : ℝ) ^ N * η) ^ p := by
    rw [h3m, show Csel * ((3 : ℝ) ^ (n k) * (3 : ℝ) ^ N) * η = (3 : ℝ) ^ (n k) * (Csel * (3 : ℝ) ^ N * η) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  have hsum := sum_le_three_rpow (j := j) (E := 9 ^ (j + 1)) hC hC₂ hCsel hc₁ hp0 (hx.trans hxa).le
    (min_le_right _ _) hx hε hδp hN0 (Nat.cast_nonneg _) hj1 (by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; exact hj2.le) hη0 (by rw [← h3N]; exact hk2.le) hk3.le hk4.le hk5.le
  rw [Real.rpow_add (by norm_num), h3mp, h3η]
  push_cast
  rw [← hN]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum (by positivity))
  ring

end ScalarMultifractal.Paths.Rate
