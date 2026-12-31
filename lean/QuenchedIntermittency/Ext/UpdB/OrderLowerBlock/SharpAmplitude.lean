module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockScales
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Propagation.Law.Scales

/-! # The amplitude of a tilted block

Section 11, Step 6e(i) (`12-order.tex:337`): for small `γ` the total amplitude
`η̄_j = ∑_k 3^{γk}/σ̄_{r_j}` of the active shells of a block is `(1 + O(κ)) c*^{-1/2} L_act √γ`, for
any fixed `κ > 0` and any fixed length of the block.
-/

public section

open Algsuperdiff.Section3 AnomalousScaling IntermittentField
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.OrderLowerBlock

/-- One active shell: `3^{γk}/σ̄_b = (1 ± κ) c*^{-1/2} √γ` for `b ≤ k ≤ b + N`, if `γ` and the
molecular ratio at the scale `b` are small, depending on `κ` and `N`. -/
theorem exists_shell_amplitude (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ γ₀ ϱ₀ : ℝ, 0 < γ₀ ∧ 0 < ϱ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ b : ℤ, molecularRatio M.nu γ cstar b ≤ ϱ₀ → ∀ k : ℤ, b ≤ k → k ≤ b + N →
      (1 - κ) * (cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) ≤ (3 : ℝ) ^ (γ * (k : ℝ)) / sigmaBar M b ∧
        (3 : ℝ) ^ (γ * (k : ℝ)) / sigmaBar M b ≤
          (1 + κ) * (cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) := by
  obtain ⟨γ₁, C, hγ₁, happrox⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  set t : ℝ := min κ 1 / 4 with ht
  have ht0 : 0 < t := by have := lt_min hκ one_pos; positivity
  have htκ : t ≤ κ / 4 := by rw [ht]; have := min_le_left κ 1; linarith only [this]
  have ht1 : t ≤ 1 / 4 := by rw [ht]; have := min_le_right κ 1; linarith only [this]
  obtain ⟨γ₂, hγ₂, hsmall⟩ := exconv_small_sqrt_mul_log (C / (3 * t))
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ : 0 < Real.log (1 + t) / (((N : ℝ) + 1) * Real.log 3) :=
    div_pos (Real.log_pos (by linarith only [ht0])) (by positivity)
  refine ⟨min γ₁ (min γ₂ (Real.log (1 + t) / (((N : ℝ) + 1) * Real.log 3))), t,
    lt_min hγ₁ (lt_min hγ₂ hδ), ht0, ?_⟩
  intro γ M hγ hγ₀ hM hR b hmol k hbk hkN
  set σ : ℝ := sigmaBar M b with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M b).2
  set P : ℝ := Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (b : ℝ)) with hPdef
  have hP : 0 < P := mul_pos (mul_pos (Real.sqrt_pos.2 hcstar.1) (inv_pos.mpr (Real.sqrt_pos.2 hγ)))
    (Real.rpow_pos_of_pos three_pos _)
  have hPsq : P ^ 2 = cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (b : ℝ)) := by
    rw [hPdef, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hcstar.1.le, Real.sq_sqrt hγ.le,
      sq_three_rpow]
    ring_nf
  -- the profile
  have hν : M.nu ^ 2 ≤ t * P ^ 2 := by
    unfold molecularRatio at hmol
    have hp : 0 < cstar * (3 : ℝ) ^ (2 * γ * (b : ℝ)) :=
      mul_pos hcstar.1 (Real.rpow_pos_of_pos three_pos _)
    have hν' := (le_div_iff₀ hγ).2 ((div_le_iff₀ hp).1 hmol)
    rw [hPsq]
    convert hν' using 1
    field_simp
  have hS : profile M.nu γ cstar b = Real.sqrt (M.nu ^ 2 + P ^ 2) := by rw [profile, hPsq]
  have hSl : P ≤ profile M.nu γ cstar b := by
    rw [hS]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hSu : profile M.nu γ cstar b ≤ (1 + t) * P := by
    rw [hS]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : 0 ≤ t * P ^ 2 := by positivity
    have h2 : 0 ≤ t ^ 2 * P ^ 2 := by positivity
    linarith only [hν, h1, h2]
  have hγ₂' : γ ≤ min γ₂ _ := hγ₀.trans (min_le_right ..)
  have hclose : |σ - profile M.nu γ cstar b| ≤ t * σ := by
    refine (happrox γ hγ (hγ₀.trans (min_le_left ..)) M hM hR b).trans
      (mul_le_mul_of_nonneg_right ?_ hσ.le)
    have h := mul_le_mul_of_nonneg_left (hsmall γ hγ (hγ₂'.trans (min_le_left ..)))
      (by positivity : 0 ≤ 3 * t)
    calc C * Real.sqrt γ * |Real.log γ| = 3 * t * (C / (3 * t) * Real.sqrt γ * |Real.log γ|) := by
          field_simp
      _ ≤ _ := h
      _ = t := by ring
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hclose
  -- the power of the scale
  set f : ℝ := (3 : ℝ) ^ (γ * ((k : ℝ) - b)) with hf
  have hkb : (0 : ℝ) ≤ (k : ℝ) - b := by have : (b : ℝ) ≤ k := by exact_mod_cast hbk
                                         linarith only [this]
  have hkN' : (k : ℝ) - b ≤ N := by have : (k : ℝ) ≤ b + N := by exact_mod_cast hkN
                                    linarith only [this]
  have hf1 : 1 ≤ f := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le hkb)
  have hf2 : f ≤ 1 + t := by
    have hu := (le_div_iff₀ (by positivity)).1 (hγ₂'.trans (min_le_right ..))
    rw [← Real.exp_log (by linarith only [ht0] : (0 : ℝ) < 1 + t), hf,
      Real.rpow_def_of_pos three_pos]
    refine Real.exp_le_exp.2 (le_trans ?_ hu)
    have h1 := mul_le_mul_of_nonneg_left hkN' (mul_nonneg hγ.le hlog.le)
    have h2 := mul_nonneg hγ.le hlog.le
    linarith only [h1, h2]
  set A : ℝ := cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ with hA
  have hA0 : 0 < A := mul_pos (Real.rpow_pos_of_pos hcstar.1 _) (Real.sqrt_pos.2 hγ)
  have hkey : (3 : ℝ) ^ (γ * (k : ℝ)) = A * (f * P) := by
    have h3 : (3 : ℝ) ^ (γ * (k : ℝ)) = f * (3 : ℝ) ^ (γ * (b : ℝ)) := by
      rw [hf, ← Real.rpow_add three_pos]; congr 1; ring
    have hc := (Real.sqrt_pos.2 hcstar.1).ne'
    have hg := (Real.sqrt_pos.2 hγ).ne'
    rw [h3, hA, hPdef, Real.rpow_neg hcstar.1.le, ← Real.sqrt_eq_rpow]
    field_simp
  have hlow : (1 - κ) * σ ≤ f * P := by
    have h1 : P ≤ f * P := le_mul_of_one_le_left hP.le hf1
    have h2 := mul_le_mul_of_nonneg_right htκ hσ.le
    have h3 : (1 - t) * σ ≤ (1 + t) * P := by linarith only [hc₂, hSu]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [ht1] : 0 ≤ 1 - t)
    have h5 : 0 ≤ t ^ 2 * P := by positivity
    have h6 : 0 ≤ t ^ 2 * σ := by positivity
    have h7 := mul_nonneg hκ.le hσ.le
    linarith only [h1, h2, h4, h5, h6, h7]
  have hupp : f * P ≤ (1 + κ) * σ := by
    have h1 : P ≤ (1 + t) * σ := by linarith only [hc₁, hSl]
    have h2 := mul_le_mul hf2 h1 hP.le (by linarith only [ht0])
    have h3 := mul_le_mul_of_nonneg_right htκ hσ.le
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 ht0.le) hσ.le
    have h5 := mul_nonneg hκ.le hσ.le
    linarith only [h2, h3, h4, h5]
  rw [hkey, le_div_iff₀ hσ, div_le_iff₀ hσ]
  have h1 := mul_le_mul_of_nonneg_left hlow hA0.le
  have h2 := mul_le_mul_of_nonneg_left hupp hA0.le
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- The total amplitude `η̄_j = ∑_{k_j^- ≤ k ≤ k_j^+} 3^{γk}/σ̄_{r_j}` of the active shells of the
block `j`. -/
@[expose] noncomputable def blockAmplitude {d : ℕ} (M : ABKModel d) (G : BlockScales) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc (G.first j) (G.last j), (3 : ℝ) ^ (M.gamma * (k : ℝ)) / sigmaBar M (G.cutoff j)

/-- `η̄_j = (1 ± κ) c*^{-1/2} L_act √γ`, if `γ` and the molecular ratio at the fine cutoff are small,
depending on `κ` and the integers of the block. -/
theorem exists_blockAmplitude (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ γ₀ ϱ₀ : ℝ, 0 < γ₀ ∧ 0 < ϱ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ G : BlockScales, 0 ≤ G.act → 0 ≤ G.inner → 0 ≤ G.hom → G.act + G.inner + G.hom ≤ N →
      ∀ j : ℤ, molecularRatio M.nu γ cstar (G.cutoff j) ≤ ϱ₀ →
      (1 - κ) * (cstar ^ (-(1 / 2 : ℝ)) * (G.act * Real.sqrt γ)) ≤ blockAmplitude M G j ∧
        blockAmplitude M G j ≤ (1 + κ) * (cstar ^ (-(1 / 2 : ℝ)) * (G.act * Real.sqrt γ)) := by
  obtain ⟨γ₀, ϱ₀, hγ₀, hϱ₀, h⟩ := exists_shell_amplitude d hd cstar hcstar hκ N
  refine ⟨γ₀, ϱ₀, hγ₀, hϱ₀, fun γ M hγ hγ' hM hR G ha hi hh hN j hmol ↦ ?_⟩
  have hk (k : ℤ) (hk : k ∈ Finset.Icc (G.first j) (G.last j)) :=
    h γ M hγ hγ' hM hR (G.cutoff j) hmol k
      (by have := (Finset.mem_Icc.1 hk).1; unfold BlockScales.cutoff BlockScales.innerScale; omega)
      (by
        have := (Finset.mem_Icc.1 hk).2
        unfold BlockScales.cutoff BlockScales.innerScale BlockScales.first
        omega)
  have hcard : ((Finset.Icc (G.first j) (G.last j)).card : ℝ) = G.act := by
    have h1 : (Finset.Icc (G.first j) (G.last j)).card = G.act.toNat := by
      rw [Int.card_Icc]; unfold BlockScales.first; congr 1; ring
    rw [h1]
    exact_mod_cast Int.toNat_of_nonneg ha
  have hl := Finset.card_nsmul_le_sum _ _ _ fun k hk' ↦ (hk k hk').1
  have hu := Finset.sum_le_card_nsmul _ _ _ fun k hk' ↦ (hk k hk').2
  rw [nsmul_eq_mul, hcard] at hl hu
  unfold blockAmplitude
  rw [hM.1]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

end QuenchedIntermittency.OrderLowerBlock
