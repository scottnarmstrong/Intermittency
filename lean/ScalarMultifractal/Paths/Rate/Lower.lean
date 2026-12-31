module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import LagrangianIntermittency.PathMoments.LowerCell.Theta
public import ScalarMultifractal.Paths.Rate.Selection

import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Block.Remainders.Columns
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Paths.Rate.Boundary
import ScalarMultifractal.Paths.Rate.Columns
import ScalarMultifractal.Paths.Rate.Depth
import ScalarMultifractal.Paths.Rate.Interior

/-!
# The lower bound at a fixed law

`sections/12-paths.tex:24-28` (Step 1 of the proof of Theorem 3.20). In the regime `3^N (ν_k / s₀(m_k))^{κ'/p} → 0`,
eventually `Θ_p ≥ 3^{np + (ξ_p - ε) N}` for every unit slope, where `Θ_p` is the moment of order `p/2` of the mean
path dissipation, which is a lower bound of `S^L_p` and of `D^L_p`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

/-- In the regime the molecular ratio at the scale `n + 2` is at most `γ s² c_*⁻¹ 3^{-N}`. -/
private theorem molecularRatio_le {γ cstar s ν a : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (hs : 0 < s)
    (hν : 0 < ν) (ha : 0 < a ∧ a ≤ 1) {m n : ℤ} (hnm : n + 2 ≤ m) (hη : ν ≤ (3 : ℝ) ^ (γ * m) * s)
    (hreg : (3 : ℝ) ^ (m - n) * (ν / ((3 : ℝ) ^ (γ * m) * s)) ^ a ≤ 1) :
    molecularRatio ν γ cstar (n + 2) ≤ γ * s ^ 2 / cstar * (3 : ℝ) ^ (-(1 * ((m : ℝ) - n))) := by
  have hN : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
  set S : ℝ := (3 : ℝ) ^ (γ * m) * s with hS
  have hS0 : 0 < S := by positivity
  have h1 : ν / S ≤ (3 : ℝ) ^ (-((m : ℝ) - n)) := by
    refine (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hS0).2 hη) ha.2).trans ?_
    rw [Real.rpow_neg (by norm_num), ← one_div, le_div_iff₀ (by positivity), mul_comm, ← Int.cast_sub,
      Real.rpow_intCast]
    exact hreg
  have h2 : ν ^ 2 ≤ ((3 : ℝ) ^ (-((m : ℝ) - n)) * S) ^ 2 := pow_le_pow_left₀ hν.le ((div_le_iff₀ hS0).1 h1) 2
  have e : ((3 : ℝ) ^ (-((m : ℝ) - n)) * S) ^ 2 = s ^ 2 * (3 : ℝ) ^ (-(2 * ((m : ℝ) - n)) + 2 * γ * m) := by
    rw [hS, mul_pow, mul_pow, Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    ring_nf
  rw [molecularRatio, div_le_iff₀ (by positivity)]
  have h3 : (3 : ℝ) ^ (-(2 * ((m : ℝ) - n)) + 2 * γ * m) ≤
      (3 : ℝ) ^ (-(1 * ((m : ℝ) - n))) * (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith only [hN, hγ.1, hγ.2]
  calc ν ^ 2 * γ ≤ s ^ 2 * ((3 : ℝ) ^ (-(1 * ((m : ℝ) - n))) * (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ))) * γ := by
        rw [e] at h2
        exact mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg s))) hγ.1.le
    _ = _ := by field_simp

/-- The last step: `3^{yN} ≤ b 3^{-np} Θ + A` with `2A ≤ 3^{yN}` and `2b ≤ 3^{(y-z)N}` gives `3^{np+zN} ≤ Θ`. -/
private theorem rpow_le_of_le_add {Θ : ℝ≥0∞} {A b y z N q : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (h : ENNReal.ofReal ((3 : ℝ) ^ (y * N)) ≤ ENNReal.ofReal (b * (3 : ℝ) ^ (-q)) * Θ + ENNReal.ofReal A)
    (h1 : 2 * A ≤ (3 : ℝ) ^ (y * N)) (h2 : 2 * b * (3 : ℝ) ^ (z * N) ≤ (3 : ℝ) ^ (y * N)) :
    ENNReal.ofReal ((3 : ℝ) ^ (q + z * N)) ≤ Θ := by
  have hb' : 0 < b * (3 : ℝ) ^ (-q) := by positivity
  have h3 : ENNReal.ofReal (b * (3 : ℝ) ^ (-q)) * ENNReal.ofReal ((3 : ℝ) ^ (q + z * N)) + ENNReal.ofReal A ≤
      ENNReal.ofReal ((3 : ℝ) ^ (y * N)) := by
    rw [← ENNReal.ofReal_mul hb'.le, ← ENNReal.ofReal_add (by positivity) hA]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : b * (3 : ℝ) ^ (-q) * (3 : ℝ) ^ (q + z * N) = b * (3 : ℝ) ^ (z * N) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel_left]
    rw [e]
    linarith
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hb').ne' ENNReal.ofReal_ne_top).1
    ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h3.trans h))

/-- **Step 1, the lower bound for `Θ_p`.** -/
theorem exists_theta_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ s₀ : ℤ → ℝ, (∀ m, 0 < s₀ m) → (∀ m : ℤ, s₀ m = (3 : ℝ) ^ (γ * m) * s₀ 0) →
    ∀ κ' Csel : ℝ, 0 < κ' → κ' < 1 → 0 < Csel →
    (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m →
      (∫⁻ ω, ivlim_osc m ξ ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (Csel * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p))) →
    ∀ x : ℝ, 0 < x → (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → Tendsto (fun k : ℕ ↦
      Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) →
    ∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ), Tendsto (fun k ↦ m k - n k) atTop atTop →
    (∀ k, ν k ≤ s₀ (m k)) →
    Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ (κ' / p)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
        ljlowA_theta { M with nu := ν k, nu_pos := hν k } hd hγ p (m k) (n k) (Measure.dirac ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HI⟩ := exists_columnMoment_interior_le d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HC⟩ := exists_inviscidStructureFn_le_columnMoment d hd cstar hcstar
  obtain ⟨c, γ₃, hc, hγ₃, HB⟩ := exists_columnMoment_le_interior_add d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨c, min (min γ₁ γ₂) (min γ₃ γ₄), hc, by positivity, ?_⟩
  intro γ hγ hle p hp hpc M hM hRot s₀ hs₀ hs κ' Csel hκ' hκ'1 hCsel hsel x hx hlim ν hν m n hmn hνs hreg ε hε
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, hC₁, HI⟩ := HI γ hγ hle₁ p 0 hp le_rfl
  obtain ⟨C₂, hC₂, HC⟩ := HC γ hγ.1 hle₂ M hM hRot p hp
  obtain ⟨C₃, hC₃, HB⟩ := HB γ hγ.1 hle₃ p hp hpc
  let k₀ : Fin d := ⟨0, by omega⟩
  set e : Vec d := Pi.single k₀ 1 with he
  have he1 : Book.Ch02.vecNorm e = 1 := bkrem_vecNorm_single k₀
  set y : ℝ := max (x - ε / 2) (x / 2) with hy
  have hy0 : 0 < y := lt_max_of_lt_right (by linarith)
  have hyx : y < x := max_lt (by linarith) (by linarith)
  have hyε : x - ε / 2 ≤ y := le_max_left _ _
  obtain ⟨N₀, hN₀⟩ := exists_forall_rate_bounds (S := fun N hN ↦ inviscidStructureFn M e p N hN) hy0 hyx (lt_add_one x)
    (fun N hN ↦ ((HV γ hγ.1 hle₄ M hM hRot e he1 p hp0).2 N hN).2.2) (hlim e he1)
  set A : ℝ := C₂ * (C₁ + C₃) + C₂ * Csel ^ p with hA
  have hA0 : 0 < A := by positivity
  have hmnR : Tendsto (fun k ↦ ((m k : ℝ) - n k)) atTop atTop :=
    (tendsto_intCast_atTop_atTop.comp hmn).congr fun k ↦ by simp
  have t1 := (tendsto_const_mul_rpow_mul_three_rpow_neg (γ * s₀ 0 ^ 2 / cstar) 0 one_pos).comp hmnR
  have t2 := (tendsto_const_mul_rpow_mul_three_rpow_neg (2 * A) 0 hy0).comp hmnR
  have t3 := (tendsto_const_mul_rpow_mul_three_rpow_neg (2 * (C₂ * C₁)) (13 * p / 2) (half_pos hε)).comp hmnR
  filter_upwards [hmn.eventually_ge_atTop (max N₀ 2), hreg.eventually (gt_mem_nhds one_pos),
    t1.eventually (gt_mem_nhds one_pos), t2.eventually (gt_mem_nhds one_pos),
    t3.eventually (gt_mem_nhds one_pos)] with k hk1 hk2 hk3 hk4 hk5 ξ hξ
  simp only [Function.comp_apply, Real.rpow_zero, mul_one] at hk3 hk4 hk5
  have hnm : n k + 2 ≤ m k := by have := (le_max_right N₀ 2).trans hk1; omega
  set N : ℝ := (m k : ℝ) - n k with hN
  have hN2 : 2 ≤ N := by have : (n k : ℝ) + 2 ≤ m k := by exact_mod_cast hnm
                         rw [hN]; linarith
  have h3N : (3 : ℝ) ^ (m k - n k) = (3 : ℝ) ^ (m k) * ((3 : ℝ) ^ (n k))⁻¹ := by
    rw [zpow_sub₀ (by norm_num), div_eq_mul_inv]
  have hϱ : molecularRatio (ν k) γ cstar (n k + 2) ≤ 1 := by
    refine (molecularRatio_le (a := κ' / p) hγ hcstar.1 (hs₀ 0) (hν k) ⟨by positivity, ?_⟩ hnm
      ((hνs k).trans_eq (hs _)) ?_).trans hk3.le
    · rw [div_le_one hp0]; linarith
    · rw [← hs]; exact hk2.le
  set η : ℝ := (ν k / s₀ (m k)) ^ (κ' / p) with hη
  have hη0 : 0 ≤ η := Real.rpow_nonneg (div_nonneg (hν k).le (hs₀ _).le) _
  have h1 := HC (m k) (n k) hnm ⟨ν k, hν k⟩ (Csel * (3 : ℝ) ^ (m k) * η) (by positivity) (fun j ↦ by
    have := hsel (m k) (Pi.single j 1) ⟨ν k, hν k⟩ (hνs k)
    rwa [bkrem_vecNorm_single, mul_one] at this) e ξ he1 hξ
  have h2 := HB { M with nu := ν k, nu_pos := hν k } hM hRot (m k) (n k) hnm hϱ ξ hξ
  have h3 := HI { M with nu := ν k, nu_pos := hν k } hM hRot (m k) (n k) hnm ξ hξ
  have h4 := (hN₀ (m k - n k) (by omega) ((le_max_left _ _).trans hk1)).1
  have h5 : (((3 : ℝ) ^ (n k))⁻¹ * (Csel * (3 : ℝ) ^ (m k) * η)) ^ p ≤ Csel ^ p := by
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    calc _ = Csel * ((3 : ℝ) ^ (m k - n k) * η) := by rw [h3N]; ring
      _ ≤ Csel * 1 := mul_le_mul_of_nonneg_left hk2.le hCsel.le
      _ = Csel := mul_one _
  rw [zero_mul, neg_zero, Real.rpow_zero, mul_one] at h3
  rw [Int.cast_sub, ← hN] at h4 ⊢
  refine rpow_le_of_le_add (A := A) (b := C₂ * C₁ * (1 + N) ^ (13 * p / 2)) (y := y) hA0.le (by positivity) ?_ ?_ ?_
  · refine h4.trans (h1.trans ((add_le_add (mul_le_mul' le_rfl (h2.trans (add_le_add h3 le_rfl)))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h5 hC₂.le))).trans_eq ?_))
    rw [add_assoc, ← ENNReal.ofReal_add hC₁.le hC₃.le, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC₂.le,
      ← ENNReal.ofReal_mul hC₂.le, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), hA]
    congr 3
    ring
  · rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_one (by positivity)] at hk4
    exact hk4.le
  · rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_one (by positivity)] at hk5
    calc _ = 2 * (C₂ * C₁) * (1 + N) ^ (13 * p / 2) * (3 : ℝ) ^ ((x - ε) * N) := by ring
      _ ≤ (3 : ℝ) ^ (ε / 2 * N) * (3 : ℝ) ^ ((x - ε) * N) := by gcongr
      _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith only [hyε, hN2]

end ScalarMultifractal.Paths.Rate
