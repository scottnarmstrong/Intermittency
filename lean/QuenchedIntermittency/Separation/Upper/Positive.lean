module

public import LagrangianIntermittency.Frozen.quenchedExponent_floor
public import QuenchedIntermittency.Frozen.spatialAvg_eq_cellGradientSum

/-! # The quenched upper bound of Theorem 3.10(b) at positive viscosity (`08-separation.tex:128`)

*Lagrangian intermittency*, Theorem 3.15(a) (`LagrangianIntermittency.quenchedExponent_floor`) bounds the
quenched exponent `ζ_p(n;ξ) = liminf_m (−log₃ I_{m,n}(p;ξ))/(m − n)` below by `(1 − C_reg √γ) p`. Since
`X_{m,n}(p;ξ) = 3^{p(m−n)} I_{m,n}(p;ξ)` (`spatialAvg_eq_cellGradientSum`), the rate of the spatial average is
`p − (rate of −log₃ I)`, whence `limsup_m log₃ X_{m,n}(p;ξ)/(m − n) ≤ C_reg √γ p`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency

namespace QuenchedIntermittency.Separation

/-- The rate of a quantity `S = (3^N)^p · I` is `p` minus the rate of `1/I` (in `EReal`, `log 0 = −∞`). -/
theorem qisepUp_rate_eq (p I : ℝ) (N : ℤ) (hN : 0 < N) :
    ENNReal.log (ENNReal.ofReal (((3 : ℝ) ^ N) ^ p * I)) * ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) =
      (p : EReal) - (-ENNReal.log (ENNReal.ofReal I) * ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < ((N : ℝ) * Real.log 3)⁻¹ := inv_pos.2 (mul_pos hN' hl)
  have h3 : 0 < ((3 : ℝ) ^ N) ^ p := by positivity
  rcases le_or_gt I 0 with hI | hI
  · have h1 : ENNReal.ofReal I = 0 := ENNReal.ofReal_eq_zero.2 hI
    have h2 : ENNReal.ofReal (((3 : ℝ) ^ N) ^ p * I) = 0 :=
      ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos h3.le hI)
    rw [h1, h2, ENNReal.log_zero, EReal.neg_bot, EReal.top_mul_of_pos (by exact_mod_cast hc),
      EReal.sub_top, EReal.bot_mul_of_pos (by exact_mod_cast hc)]
  · rw [ENNReal.log_ofReal_of_pos (mul_pos h3 hI), ENNReal.log_ofReal_of_pos hI, ← EReal.coe_neg,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    rw [Real.log_mul h3.ne' hI.ne', Real.log_rpow (by positivity), Real.log_zpow]
    field_simp
    ring

/-- Theorem 3.10(b) at `ν > 0` (`01-statements.tex:240–242`), from *Lagrangian intermittency*'s
`quenchedExponent_floor`: there are `C_reg ≥ 1` and `γ_SS ∈ (0, 1/32]`, depending only on `d, c*`, such that
for `γ ≤ γ_SS` and every rotation-invariant shell model, almost surely, for all `n`, unit `ξ` and real
`r > 0`, `limsup_m log₃ X_{m,n}(r;ξ)/(m − n) ≤ C_reg √γ r` (the sequence is indexed by `m = n + 2 + k`). -/
theorem qisepUp_positive (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 0 < r →
      limsup (fun k : ℕ ↦
        ENNReal.log (ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) *
          ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal) := by
  obtain ⟨C, γS, hC, hγS, hγS', h⟩ := quenchedExponent_floor d hd cstar hcstar
  refine ⟨C, γS, hC, hγS, hγS', fun γ hγ hle M hM hrot ↦ ?_⟩
  filter_upwards [h γ hγ hle M hM hrot] with ω hω n ξ hξ r hr
  have hfl := (hω ξ hξ n r hr).1
  set f : ℤ → EReal := fun m ↦ -ENNReal.log (ENNReal.ofReal (cellGradientSum M r m n ξ ω)) *
    ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ) with hf
  have hg : ∀ k : ℕ, ENNReal.log (ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = (r : EReal) - f (n + 2 + k) := by
    intro k
    have := qisepUp_rate_eq r (cellGradientSum M r (n + 2 + k) n ξ ω) ((k : ℤ) + 2) (by omega)
    have e : n + 2 + (k : ℤ) - n = (k : ℤ) + 2 := by ring
    rw [spatialAvg_eq_cellGradientSum, e]
    simp only [hf, e]
    push_cast at this ⊢
    exact this
  have hφ : Tendsto (fun k : ℕ ↦ n + 2 + (k : ℤ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hlim : liminf f atTop ≤ liminf (fun k : ℕ ↦ f (n + 2 + k)) atTop :=
    hφ.liminf_le_liminf_comp
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  have hy : C * Real.sqrt γ * r < y := by exact_mod_cast hy1
  have hfl' : (((1 - C * Real.sqrt γ) * r : ℝ) : EReal) ≤ liminf f atTop := hfl
  have hlt : ((r - y : ℝ) : EReal) < liminf (fun k : ℕ ↦ f (n + 2 + k)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by nlinarith)) (hfl'.trans hlim)
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hy2.le
  filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
  rw [hg k]
  induction hfk : f (n + 2 + k) using EReal.rec with
  | bot => rw [hfk] at hk; exact absurd hk (by simp)
  | top => simp
  | coe a =>
    rw [hfk] at hk
    rw [← EReal.coe_sub]
    exact_mod_cast (by have := EReal.coe_lt_coe_iff.1 hk; linarith)

end QuenchedIntermittency.Separation
