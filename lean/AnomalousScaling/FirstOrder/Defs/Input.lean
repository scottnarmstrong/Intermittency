module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Root.Defs.Shell
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Constants.Order.Arithmetic
import AnomalousScaling.Root.Defs.Sigma

/-!
# The inputs on the comparators and the shells

AZ §13, `(e.fo.input)` (`sections/13-first-order.tex:6-13`), for `σ = σ̄_{L'}` and
`|k - L'| ≤ N_* h`, and the bound `3^{s(m-L'+2)} ≤ C γ^{-1/128}` of `13:6`.

The third bound of `(e.fo.input)`, `‖M_k(S)‖_{L^q} ≤ C (√q + √log(1+M))`, is
`AnomalousScaling.Root.eLpNorm_shellSize_le`; here `𝔰_k(S)` is `shellSize 0 k S` and `M_k(S)` is
`shellSize γ k S`. In the range, `pγ ≤ √γ` is `AnomalousScaling.Range.mul_gamma_le_range`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **`(e.fo.input)`** (`13:9-13`): `σ⁻¹ 3^{γk} ≤ C √γ`, `|σ̄_k/σ - 1| ≤ C γ h²` and
`σ⁻¹ 𝔰_k(S) ≤ C √γ M_k(S)`, with `hγ ≤ √γ` (so that `(p+h)γ ≤ 2√γ`). -/
theorem fo_input (d : ℕ) {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ) (hκ1 : κ < 1)
    (Nstar : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ → ∀ h : ℕ,
        (h : ℤ) = AnomalousScaling.blockLength κ M.gamma → ∀ L' k : ℤ, |k - L'| ≤ Nstar * h →
          (sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ C * Real.sqrt M.gamma ∧
          |sigmaBar M k / sigmaBar M L' - 1| ≤ C * M.gamma * (h : ℝ) ^ 2 ∧
          M.gamma * h ≤ Real.sqrt M.gamma ∧
          ∀ (S : Set (Vec d)) (j : ShellField d),
            ENNReal.ofReal (sigmaBar M L')⁻¹ * Root.shellSize 0 k S j ≤
              ENNReal.ofReal (C * Real.sqrt M.gamma) * Root.shellSize M.gamma k S j := by
  obtain ⟨Cb, γb, -, hγb, hbounds⟩ := Root.sigmaBar_root_bounds d hc
  obtain ⟨Cd, γd, hCd, hγd, hdefect⟩ := Root.sigmaBar_root_defect_le d hc hκ hκ1 Nstar
  obtain ⟨γh, hγh, hγh256, hsmall⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0
    (a := 1 / 2) (by norm_num) 1 one_pos
  set C₁ : ℝ := 2 * (Real.sqrt cstar)⁻¹ * (3 : ℝ) ^ (Nstar : ℝ) with hC₁
  refine ⟨max C₁ Cd, min γb (min γd γh),
    (zero_lt_one.trans_le hCd).trans_le (le_max_right _ _), lt_min hγb (lt_min hγd hγh),
    fun M hM hγ h hh L' k hk ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨h1, h2, h3⟩ := hγ
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ1 : M.gamma ≤ 1 := h3.trans (hγh256.trans (by norm_num))
  have hγh' : M.gamma * h ≤ Real.sqrt M.gamma := by
    have h := (hsmall M.gamma hγ0 h3 h hh).2
    rw [← Real.sqrt_eq_rpow, Real.rpow_one] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg M.gamma)
    rwa [← mul_assoc, Real.mul_self_sqrt hγ0.le, mul_one] at h'
  have hσ : ∀ l, 0 < sigmaBar M l := fun l ↦ (Annealed.sigmaBar M l).2
  have hkr := abs_le.1 hk
  have hfirst : (sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤
      max C₁ Cd * Real.sqrt M.gamma := by
    have hb : (sigmaBar M L')⁻¹ * (3 : ℝ) ^ (M.gamma * (L' : ℝ)) ≤
        2 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma :=
      (hbounds M hM h1 L' L' le_rfl).1
    have hshift : (3 : ℝ) ^ (M.gamma * ((k : ℝ) - L')) ≤ (3 : ℝ) ^ (Nstar : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hr : (k : ℝ) - L' ≤ Nstar * h := by exact_mod_cast hkr.2
      have hsq : Real.sqrt M.gamma ≤ 1 := Real.sqrt_le_one.2 hγ1
      refine (mul_le_mul_of_nonneg_left hr hγ0.le).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hγh'.trans hsq) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have hsplit : (3 : ℝ) ^ (M.gamma * (k : ℝ)) =
        (3 : ℝ) ^ (M.gamma * (L' : ℝ)) * (3 : ℝ) ^ (M.gamma * ((k : ℝ) - L')) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    rw [hsplit, ← mul_assoc]
    refine (mul_le_mul hb hshift (Real.rpow_nonneg zero_le_three _) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left C₁ Cd)
      (Real.sqrt_nonneg _))
    rw [hC₁]
    ring
  have hrange : (Nstar : ℤ) * h ≤ 2 * Nstar * h := by
    have : (0 : ℤ) ≤ Nstar * h := by positivity
    linarith only [this]
  have hdef : |sigmaBar M k / sigmaBar M L' - 1| ≤ Cd * M.gamma * (h : ℝ) ^ 2 := by
    rcases le_total L' k with hle | hle
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hdefect M hM h2 h hh L' k hle (by lia))
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hdefect M hM h2 h hh k L' hle (by lia))
  refine ⟨hfirst, hdef.trans ?_, hγh', fun S j ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ0.le)
      (sq_nonneg _)
  have hsize : Root.shellSize 0 k S j =
      ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * (k : ℝ))) * Root.shellSize M.gamma k S j := by
    rw [Root.shellSize, Root.shellSize, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← Real.rpow_add three_pos,
      add_neg_cancel, zero_mul, neg_zero]
  rw [hsize, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (hσ L').le)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfirst) le_rfl

/-- **`13:6`**: `3^{s(n+2)} ≤ 3 γ^{-1/128}` for `n ≤ N_* h` and `s ≤ (128 N_*)⁻¹`; used with
`n = m - L'`. -/
theorem fo_three_rpow_le {κ γ s : ℝ} {h Nstar : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ1 : κ ≤ 1)
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) (hs : 0 ≤ s) (hN : 1 ≤ Nstar)
    (hsN : s * (128 * Nstar) ≤ 1) {n : ℤ} (hn : n ≤ Nstar * h) :
    (3 : ℝ) ^ (s * (n + 2)) ≤ 3 * γ ^ (-(1 / 128) : ℝ) := by
  have hN' : (1 : ℝ) ≤ Nstar := by exact_mod_cast hN
  have ha : s * Nstar ≤ 1 / 128 := by linarith only [hsN]
  have ha0 : 0 ≤ s * Nstar := mul_nonneg hs (Nat.cast_nonneg _)
  have hss : s ≤ s * Nstar := le_mul_of_one_le_right hs hN'
  have hn' : (n : ℝ) ≤ Nstar * h := by exact_mod_cast hn
  have hexp : s * ((n : ℝ) + 2) ≤ s * Nstar * h + 2 * s := by
    have := mul_le_mul_of_nonneg_left hn' hs
    linarith only [this]
  have hblock := AnomalousScaling.Constants.three_rpow_mul_block_length_le hγ hγ1 hκ1 hh ha0
  have hpow : γ ^ (-(s * Nstar)) ≤ γ ^ (-(1 / 128) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (neg_le_neg ha)
  have hconst : (3 : ℝ) ^ (s * Nstar) * (3 : ℝ) ^ (2 * s) ≤ 3 := by
    rw [← Real.rpow_add three_pos]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
    linarith only [ha, hss]
  calc (3 : ℝ) ^ (s * (n + 2))
      ≤ (3 : ℝ) ^ (s * Nstar * h) * (3 : ℝ) ^ (2 * s) := by
        rw [← Real.rpow_add three_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ ((3 : ℝ) ^ (s * Nstar) * γ ^ (-(1 / 128) : ℝ)) * (3 : ℝ) ^ (2 * s) :=
        mul_le_mul_of_nonneg_right (hblock.trans (mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg zero_le_three _))) (Real.rpow_nonneg zero_le_three _)
    _ = ((3 : ℝ) ^ (s * Nstar) * (3 : ℝ) ^ (2 * s)) * γ ^ (-(1 / 128) : ℝ) := by ring
    _ ≤ 3 * γ ^ (-(1 / 128) : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hγ.le _)

end AnomalousScaling.FirstOrder
