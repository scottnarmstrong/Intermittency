module

public import LagrangianIntermittency.Invariance.Parameters.Limits
import LagrangianIntermittency.Invariance.Parameters.Asymptotics

/-! # The parameters of §13: the error function `η` and its limit

`sections/10-clt.tex:39,112-114`: `η₀(s) → 0`, `η₁ → 0` and hence `η(γ, m - n) = max {η₀(s₋), η₁} → 0` as
`γ → 0+` and `m - n → ∞`, and `η ≥ 0`. -/

public section

namespace LagrangianIntermittency.Invariance

open Filter Topology Real

private theorem ltpar_tendsto_fst :
    Tendsto (Prod.fst : ℝ × ℕ → ℝ) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝[>] 0) := tendsto_fst

/-- `η₀(s) ≥ 0` for `C ≥ 0`, `γ > 0`, `s ≥ 0`. -/
theorem ltpar_eta0_nonneg {C cex sp γ s : ℝ} {K : ℤ} (hC : 0 ≤ C) (hγ : 0 < γ) (hs : 0 ≤ s) :
    0 ≤ ltpar_eta0 C cex sp γ K s := by
  unfold ltpar_eta0 ltpar_theta
  positivity



/-- `η₀(s) → 0` as `γ → 0+`, `m - n → ∞` (`10:100`). -/
theorem ltpar_tendsto_eta0 {C cex sp s : ℝ} (hcex : 0 < cex) :
    Tendsto (fun p : ℝ × ℕ ↦ ltpar_eta0 C cex sp p.1 (ltpar_K p.1 p.2) s)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
  have h1 := (ltpar_tendsto_rpow_zero (by norm_num : (0 : ℝ) < 1 / 8)).comp ltpar_tendsto_fst
  have h2 := (ltpar_tendsto_rpow_zero (by norm_num : (0 : ℝ) < 1 / 240)).comp ltpar_tendsto_fst
  have h3 := ltpar_tendsto_theta hcex (ltpar_k0 sp)
  have := ((h1.div_const s).add (h2.const_mul (1 + √sp))).add h3
  have := this.const_mul C
  simpa [ltpar_eta0] using this

private theorem ltpar_nine_zpow_rpow (m : ℤ) : ((9 : ℝ) ^ m) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ ((m : ℝ) / 2) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
    show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- The one-variable limit `2x exp (-c √x) → 0`. -/
private theorem ltpar_tendsto_mul_exp_sqrt {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ 2 * x * exp (-(b * √x))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp Real.tendsto_sqrt_atTop).const_mul 2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [Real.rpow_two, Real.sq_sqrt hx]
  ring_nf

/-- `η₁ → 0` as `γ → 0+`, `m - n → ∞` (`10:114`). -/
theorem ltpar_tendsto_eta1 {C cex sp : ℝ} (hcex : 0 < cex) (hsp : 0 < sp) :
    Tendsto (fun p : ℝ × ℕ ↦ ltpar_eta1 C cex sp p.1 (ltpar_K p.1 p.2))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) := by
  set F : Filter (ℝ × ℕ) := 𝓝[>] (0 : ℝ) ×ˢ atTop with hF
  set k₀ := ltpar_k0 sp
  let N : ℝ × ℕ → ℝ := fun p ↦ (ltpar_N p.1 (ltpar_K p.1 p.2) : ℝ)
  have hNtop : Tendsto N F atTop := tendsto_natCast_atTop_atTop.comp ltpar_tendsto_N
  have hγ0 : ∀ᶠ p in F, 0 < p.1 := ltpar_tendsto_fst.eventually self_mem_nhdsWithin
  have hN1 : ∀ᶠ p in F, 1 ≤ N p := hNtop.eventually_ge_atTop 1
  -- the three terms
  have T1 : Tendsto (fun p ↦ C * (1 + √sp) * N p ^ (-(1 / 4 : ℝ))) F (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hNtop).const_mul
      (C * (1 + √sp))
  have T2 : Tendsto (fun p ↦ 2 * N p * exp (-(cex * √(N p) / (2 * sp)))) F (𝓝 0) := by
    have := (ltpar_tendsto_mul_exp_sqrt (by positivity : 0 < cex / (2 * sp))).comp hNtop
    refine this.congr fun p ↦ ?_
    simp only [Function.comp]
    congr 3; ring
  have A : Tendsto (fun p : ℝ × ℕ ↦ N p ^ 2 * p.1 ^ (1 / 8 : ℝ)) F (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((ltpar_tendsto_rpow_zero
      (by norm_num : (0 : ℝ) < 1 / 8 - 1 / 250)).comp ltpar_tendsto_fst)
    · filter_upwards [hγ0] with p hp; positivity
    · filter_upwards [hγ0] with p hp
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (ltpar_N_le_rpow (K := ltpar_K p.1 p.2) hp) 2
      calc N p ^ 2 * p.1 ^ (1 / 8 : ℝ) ≤ (p.1 ^ (-(1 / 500 : ℝ))) ^ 2 * p.1 ^ (1 / 8 : ℝ) := by
            gcongr
        _ = p.1 ^ (1 / 8 - 1 / 250 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]; norm_num
  have B : Tendsto (fun p : ℝ × ℕ ↦ N p * p.1 ^ (1 / 240 : ℝ)) F (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((ltpar_tendsto_rpow_zero
      (by norm_num : (0 : ℝ) < 1 / 240 - 1 / 500)).comp ltpar_tendsto_fst)
    · filter_upwards [hγ0] with p hp; positivity
    · filter_upwards [hγ0] with p hp
      calc N p * p.1 ^ (1 / 240 : ℝ) ≤ p.1 ^ (-(1 / 500 : ℝ)) * p.1 ^ (1 / 240 : ℝ) := by
            gcongr; exact ltpar_N_le_rpow hp
        _ = p.1 ^ (1 / 240 - 1 / 500 : ℝ) := by
            rw [← Real.rpow_add hp]; ring_nf
  have D : Tendsto (fun p : ℝ × ℕ ↦ N p * ltpar_theta cex k₀ (ltpar_K p.1 p.2)) F (𝓝 0) := by
    have hX := ltpar_tendsto_nine_zpow k₀
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 4) (cex / 36)
      (by positivity)).comp hX).const_mul ((3 : ℝ) ^ ((k₀ : ℝ) / 2))
    rw [mul_zero] at h
    refine squeeze_zero' ?_ ?_ h
    · exact Eventually.of_forall fun p ↦ by unfold ltpar_theta; positivity
    · refine Eventually.of_forall fun p ↦ ?_
      simp only [Function.comp, ltpar_theta]
      have h3 : N p ≤ (3 : ℝ) ^ ((k₀ : ℝ) / 2) * ((9 : ℝ) ^ (ltpar_K p.1 p.2 - k₀)) ^ (1 / 4 : ℝ) := by
        rw [ltpar_nine_zpow_rpow, ← Real.rpow_add (by norm_num)]
        refine (ltpar_N_le_three_pow (γ := p.1) (ltpar_K p.1 p.2)).trans_eq ?_
        congr 1; push_cast; ring
      have : exp (-(1 / 36) * cex * (9 : ℝ) ^ (ltpar_K p.1 p.2 - k₀)) =
          exp (-(cex / 36) * (9 : ℝ) ^ (ltpar_K p.1 p.2 - k₀)) := by congr 1; ring
      rw [this, ← mul_assoc]
      gcongr
  have T3 : Tendsto (fun p : ℝ × ℕ ↦ N p * (ltpar_eta0 C cex sp p.1 (ltpar_K p.1 p.2) (sp / N p) +
      5 * ltpar_theta cex k₀ (ltpar_K p.1 p.2))) F (𝓝 0) := by
    have := (((A.const_mul (C / sp)).add (B.const_mul (C * (1 + √sp)))).add (D.const_mul (C + 5)))
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hN1] with p hp
    have hN0 : N p ≠ 0 := by linarith
    simp only [ltpar_eta0]
    field_simp
    ring
  have := (T1.add T2).add T3
  rw [add_zero, add_zero] at this
  exact this


end LagrangianIntermittency.Invariance
