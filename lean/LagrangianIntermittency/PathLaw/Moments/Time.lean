module

public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-! # Lemma 14.1(a): a bounded number of scales above gives the time `t₀ τ_n`

`sections/11-law.tex:32-34`: for `γ` small there is `k` with `τ_{n+k} ≥ t₀ τ_n` for every `n`. The
paper cites AZ (5.2) (`σ̄_{n+k} ≤ 2·3^{γk} σ̄_n`); here the same comparison is
`log (σ̄_{n+k}/σ̄_n) ≤ H_{n+k}(n) + 1 ≤ γ (k − 2) log 3 + 1`, from `(e.height.sigma)` and
`(e.height.id)` of *The intermittent field*. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
  IntermittentField
open LagrangianIntermittency.PathMoments

namespace LagrangianIntermittency.PathLaw

/-- There are `k ≥ 2` and `γ₂ > 0` with `t₀ τ_n ≤ τ_{n+k}` for all `n`, all `γ ≤ γ₂` and all
rotation invariant shell models (`τ_n = 3^{2n}/σ̄_n`). -/
theorem lllaw1_exists_time_shift (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (t₀ : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ n : ℤ,
        t₀ * diffusiveTime M n ≤ diffusiveTime M (n + k) := by
  obtain ⟨γ₀, C, hγ₀, H⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  obtain ⟨γT, hγT, -, HT⟩ := ljmpar_exists_threshold (κ := 3 / 4) (csharp := 1)
    (γthr := 1) (Creg := 1) (cloc := 1) (by norm_num) one_pos one_pos one_pos one_pos
    C 0 0 0 0 0 0 0
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  refine ⟨⌈t₀⌉₊ + 2, by omega, min γ₀ (min γT (1 / 4)),
    lt_min hγ₀ (lt_min hγT (by norm_num)), fun γ hγ hγ2 M hM hRot n ↦ ?_⟩
  have hγ0 : γ ≤ γ₀ := hγ2.trans (min_le_left _ _)
  have hγT' : γ ≤ γT := hγ2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 : γ ≤ 1 / 4 := hγ2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set k : ℕ := ⌈t₀⌉₊ + 2 with hk
  have hkn : n + 2 ≤ n + k := by omega
  have h1 := H γ hγ hγ0 M hM hRot n (n + k) hkn
  have hT := HT γ hγ hγT'
  simp only at hT
  have hε := hT.2.1
  have hh := (exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, hγ4⟩ M.nu M.nu_pos.le n (n + k)
    (by omega)).2.2
  have hs : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hs2 : 0 < sigmaBar M (n + k) := (Annealed.sigmaBar M (n + k)).2
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlr : Real.log (sigmaBar M (n + k) / sigmaBar M n) ≤ k * Real.log 3 / 4 + 1 := by
    have := (abs_le.1 h1).2
    push_cast at hh
    have h3 : γ * ((k : ℝ) - 2) * Real.log 3 ≤ k * Real.log 3 / 4 := by
      have : γ * ((k : ℝ) - 2) ≤ k / 4 := by nlinarith
      nlinarith
    nlinarith
  have hr : sigmaBar M (n + k) / sigmaBar M n ≤ Real.exp (k * Real.log 3 / 4 + 1) := by
    rw [← Real.exp_log (div_pos hs2 hs)]
    exact Real.exp_le_exp.2 hlr
  have ht0 : t₀ ≤ k := by
    have := Nat.le_ceil t₀
    have h2 : ((⌈t₀⌉₊ : ℕ) : ℝ) ≤ k := by simp [hk]
    linarith
  -- `t₀ e^{k log 3 / 4 + 1} ≤ 3^{2k}`
  have hexp : t₀ * Real.exp (k * Real.log 3 / 4 + 1) ≤ Real.exp (2 * k * Real.log 3) := by
    have h5 : t₀ ≤ Real.exp (7 * k * Real.log 3 / 4 - 1) := by
      have := Real.add_one_le_exp (7 * k * Real.log 3 / 4 - 1)
      nlinarith
    calc t₀ * Real.exp (k * Real.log 3 / 4 + 1)
        ≤ Real.exp (7 * k * Real.log 3 / 4 - 1) * Real.exp (k * Real.log 3 / 4 + 1) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp (2 * k * Real.log 3) := by rw [← Real.exp_add]; ring_nf
  have h32 : (3 : ℝ) ^ (2 * ((n + k : ℤ)) : ℤ) = (3 : ℝ) ^ (2 * n) * Real.exp (2 * k * Real.log 3) := by
    rw [show (2 * ((n + k : ℤ)) : ℤ) = 2 * n + 2 * k by ring, zpow_add₀ (by norm_num)]
    congr 1
    rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show Real.exp (2 * k * Real.log 3) = Real.exp (((2 * k : ℕ) : ℝ) * Real.log 3) by
        push_cast; ring_nf, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold diffusiveTime
  rw [h32, ← mul_div_assoc, div_le_div_iff₀ hs hs2]
  have hpos : 0 < (3 : ℝ) ^ (2 * n) := zpow_pos (by norm_num) _
  have h6 : t₀ * sigmaBar M (n + k) ≤ Real.exp (2 * k * Real.log 3) * sigmaBar M n := by
    have := (div_le_iff₀ hs).1 hr
    rcases le_or_gt t₀ 0 with h0 | h0
    · nlinarith [mul_nonneg (Real.exp_pos (2 * k * Real.log 3)).le hs.le]
    · calc t₀ * sigmaBar M (n + k) ≤ t₀ * (Real.exp (k * Real.log 3 / 4 + 1) * sigmaBar M n) :=
            mul_le_mul_of_nonneg_left this h0.le
        _ = (t₀ * Real.exp (k * Real.log 3 / 4 + 1)) * sigmaBar M n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hexp hs.le
  nlinarith [mul_le_mul_of_nonneg_left h6 hpos.le]

end LagrangianIntermittency.PathLaw
