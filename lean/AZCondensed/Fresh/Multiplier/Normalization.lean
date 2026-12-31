module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Fresh.Multiplier.Scale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The squared normalization of a fresh shell. -/

public section

open Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology

namespace AZCondensed.Fresh.Multiplier

variable {d : ℕ}

private theorem eventually_blockLength_bounds :
    ∀ᶠ γ : ℝ in 𝓝[>] 0,
      (blockLength γ : ℝ) * (Real.sqrt γ * |Real.log γ|) ≤ 1 ∧
      γ * (blockLength γ : ℝ) ^ 2 ≤ 1 := by
  have ht := blockLength_mul_rpow_tendsto_zero (r := 1 / 4) (by norm_num)
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)
  have hm : Tendsto (fun γ : ℝ ↦
      -(((blockLength γ : ℝ) * γ ^ (1 / 4 : ℝ)) * (Real.log γ * γ ^ (1 / 4 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using (ht.mul hl).neg
  have ht' : Tendsto (fun γ : ℝ ↦ ((blockLength γ : ℝ) * γ ^ (1 / 2 : ℝ)) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (blockLength_mul_rpow_tendsto_zero (r := 1 / 2) (by norm_num)).pow 2
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with γ hγ h₁ h₂
  constructor
  · apply (le_of_lt h₁).trans' (le_of_eq ?_)
    rw [abs_of_nonpos (Real.log_nonpos hγ.1.le hγ.2), Real.sqrt_eq_rpow,
      show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hγ.1]
    ring
  · apply (le_of_lt h₂).trans' (le_of_eq ?_)
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hγ.1.le]
    ring

/-- Equation (4.43). The diffusivity-normalized variance scale differs from one by at most a
constant times `(1 + lam) / h`. -/
theorem exists_abs_fresh_shell_normalization_sub_one_le_of_inputs
    (_hd : 2 ≤ d) (J : ℕ) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (scalar :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ,
        |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
          sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
        C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
        (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
          (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ k : ℤ, L < k → k ≤ m →
      |cstar * (3 : ℝ) ^ (2 * γ * (k : ℝ)) / (γ * sigmaBar M L ^ 2) - 1|
        ≤ C * (1 + lam) / (blockLength γ : ℝ) := by
  obtain ⟨_, _, hscalar⟩ := scalar
  obtain ⟨C, γ₁, hC, hγ₁, hγ₁max, hs⟩ := hscalar cstar hcstar.1 hcstar.2
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1 eventually_blockLength_bounds
  refine ⟨9 * C + 18 * J + 1, min γ₁ δ, by positivity, lt_min hγ₁ hδ,
    (min_le_left _ _).trans hγ₁max, ?_⟩
  intro lam hlam γ hγ hγmax M hM hR m g hg hgmax p hp hpg L hρmax k hk hkm
  have hc : 0 < cstar := hcstar.1
  let h : ℝ := blockLength γ
  let ρ := molecularRatio M.nu γ cstar L
  let σ := sigmaBar M L
  let N := M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (L : ℝ))
  let u := Real.sqrt N / σ
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ, molecularRatio]; positivity
  have hρ₁ : 1 ≤ 1 + ρ := le_add_of_nonneg_right hρ
  have hρpos : 0 < 1 + ρ := by positivity
  have hgr : (g : ℝ) ≤ 3 * J * h := by
    have hgmax' : (((g : ℤ) : ℝ)) ≤ (((3 * (J : ℤ) * blockLength γ : ℤ)) : ℝ) :=
      Int.cast_le.mpr hgmax
    simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using hgmax' 
  have hh : 0 < h := by
    have hg' : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)) (hg'.trans_le hgr)
  obtain ⟨hε, hγh⟩ := hsmall ⟨hγ, hγmax.trans (min_le_right _ _)⟩
  have hγg : γ * g ≤ 1 / 4 := by
    have hs : (4 : ℝ) ≤ p ^ 2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ γ * g by positivity), hpg]
  have hLk : (0 : ℝ) ≤ (k : ℝ) - L := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have hkL : (k : ℝ) - L ≤ g := by
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    simp only [L, Int.cast_sub, Int.cast_natCast]
    linarith
  have hscaled : γ * ((k : ℝ) - L) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hkL hγ.le).trans hγg
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog : Real.log 3 ≤ 3 / 2 := by linarith only [Real.log_three_lt_d9]
  let t := 2 * γ * ((k : ℝ) - L) * Real.log 3
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 3 * (γ * ((k : ℝ) - L)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ γ * ((k : ℝ) - L) by positivity)
    dsimp [t]
    linarith only [hmul]
  have ht₁ : t ≤ 1 := by linarith only [ht', hscaled]
  have he := Real.abs_exp_sub_one_le (abs_of_nonneg ht ▸ ht₁)
  rw [abs_of_nonneg ht] at he
  have hA := hs γ hγ (hγmax.trans (min_le_left _ _)) M hM hR L
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : |u - 1| ≤ C * Real.sqrt γ * |Real.log γ| := by
    rw [abs_sub_comm]
    exact hA.1
  have huplus : u + 1 ≤ 3 := by linarith only [(abs_le.1 hu₁).2, hA.2.1]
  have hu₂ : |u ^ 2 - 1| ≤ 3 * (C * Real.sqrt γ * |Real.log γ|) := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u + 1)]
    calc
      _ ≤ (C * Real.sqrt γ * |Real.log γ|) * 3 := by gcongr
      _ = _ := by ring
  let a := Real.exp t / (1 + ρ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha3 : a ≤ 3 := by
    refine (div_le_self (Real.exp_pos _).le hρ₁).trans ?_
    linarith only [(abs_le.1 he).2, ht₁]
  have ha₁ : |a - 1| ≤ 2 * t + ρ := by
    dsimp [a]
    rw [div_sub_one hρpos.ne', abs_div, abs_of_pos hρpos]
    refine (div_le_self (abs_nonneg _) hρ₁).trans ?_
    rw [show Real.exp t - (1 + ρ) = (Real.exp t - 1) - ρ by ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hρ]; gcongr)
  have hsplit : cstar * (3 : ℝ) ^ (2 * γ * (k : ℝ)) / (γ * σ ^ 2) = a * u ^ 2 := by
    let B := cstar * (3 : ℝ) ^ (2 * γ * (L : ℝ))
    have hB : 0 < B := by dsimp [B]; positivity
    have hfactor : N = (1 + ρ) * (B / γ) := by
      change M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (L : ℝ)) =
        (1 + M.nu ^ 2 * γ / B) * (B / γ)
      dsimp [B]
      field_simp [hγ.ne', hc.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
        (2 * γ * (L : ℝ))).ne']
      ring
    have hpow : cstar * (3 : ℝ) ^ (2 * γ * (k : ℝ)) = Real.exp t * B := by
      dsimp [B, t]
      rw [show 2 * γ * ((k : ℝ) - L) * Real.log 3 =
        Real.log 3 * (2 * γ * ((k : ℝ) - L)) by ring,
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_left_comm,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      ring_nf
    dsimp [a, u]
    rw [hpow, div_pow, Real.sq_sqrt hN, hfactor]
    field_simp [hγ.ne', hσ.ne', hρpos.ne']
  change |cstar * (3 : ℝ) ^ (2 * γ * (k : ℝ)) / (γ * σ ^ 2) - 1| ≤ _
  rw [hsplit, show a * u ^ 2 - 1 = a * (u ^ 2 - 1) + (a - 1) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg ha0]
  have hfirst : a * |u ^ 2 - 1| ≤ 9 * C / h := by
    apply (le_div_iff₀ hh).2
    have hε' : h * (Real.sqrt γ * |Real.log γ|) ≤ 1 := hε
    calc
      _ ≤ (3 * (3 * (C * Real.sqrt γ * |Real.log γ|))) * h := by gcongr
      _ = (9 * C) * (h * (Real.sqrt γ * |Real.log γ|)) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε' (by positivity : 0 ≤ 9 * C)
  have hsecond : 2 * t ≤ 18 * J / h := by
    apply (le_div_iff₀ hh).2
    have hγh' : γ * h ^ 2 ≤ 1 := hγh
    calc
      _ ≤ (6 * (γ * ((k : ℝ) - L))) * h := by nlinarith only [mul_le_mul_of_nonneg_right ht' hh.le]
      _ ≤ (6 * (γ * (3 * J * h))) * h := by gcongr; exact hkL.trans hgr
      _ = (18 * J) * (γ * h ^ 2) := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hγh' (by positivity : 0 ≤ 18 * (J : ℝ))
  have hbound : 0 ≤ (9 * C + 18 * J) * lam := by positivity
  have hr : ρ ≤ lam / h := hρmax
  calc
    _ ≤ 9 * C / h + (18 * J / h + lam / h) := add_le_add hfirst (ha₁.trans (add_le_add hsecond hr))
    _ = (9 * C + 18 * J + lam) / h := by ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hh).2 (by nlinarith only [hbound])

end AZCondensed.Fresh.Multiplier
