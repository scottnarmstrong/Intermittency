module

public import IntermittentField.Inviscid.Balance.Event.Defs
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Inviscid.PreA.DepthMoments
import IntermittentField.Inviscid.Negative.Path.Finite

/-!
# The lower limit of Lemma 10.3, with the scale separation

`sections/07-inviscid.tex`, Lemma `l.inv.balance`, (e.inv.liminf): almost surely
`liminf_i (K_{9γ/8,ν_i} + R_{ν_i}² + X_{ν_i}) < ∞` for `ν_i = 2^{-i} σ̄₀(0)`. The event `ivbalEvent` on which
the Lean proves the local energy balance contains the finiteness of the lower limit without the scale
separation `X_ν`; `inviscid_balance_event_liminf_ae` adds this term.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField.Statements

/-- `n ≤ c⁻¹ 3^{c n}` for `c > 0`, in `ℝ≥0∞`. -/
private theorem natCast_le_mul_rpow {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (n : ℝ≥0∞) ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (c * (n : ℝ))) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : c * (n : ℝ) ≤ (3 : ℝ) ^ (c * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h2 := Real.add_one_le_exp (Real.log 3 * (c * (n : ℝ)))
    have h3 : 1 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h4 : 0 ≤ c * (n : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h3 h4]
  calc (n : ℝ) = c⁻¹ * (c * (n : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

/-- **Lemma 10.3 of *The intermittent field* (`l.inv.balance`), (e.inv.liminf).** There is an event of
probability one on which `liminf_i (K_{9γ/8,ν_i} + R_{ν_i}² + X_{ν_i}) < ∞`, where `ν_i = 2^{-i} σ₀`
(`ivbalNu`), `σ₀` is the limit `σ̄₀(0)` of `σ̄₀(ν)` as `ν ↓ 0`, `9γ/8` is `ivbalExp M`, `R_ν` is `ivpre_R` and
`X_ν = X₀(0, α; ν)` with `α = 1 - C_reg √γ` is `ivpre_X`, the scale separation of Lemma 10.1. The event is
contained in `ivbalEvent M σ₀`, the event on which the local energy balance (e.inv.balance) is proved. The
quantity `ivcoarse_K` is formed with `λ⁻¹_{1/4,2}(Q)` in place of the printed `|s_*⁻¹(Q)|`
(`Inviscid/Coarse/Defs.lean`), which is the larger quantity by ABK (2.52).
The statement holds for all admissible parameters `C1 ≥ 2` and `kC ≥ 11` of the scale separation and
for every `C_reg` above a threshold which depends only on `d`, `c_*`, `C1` and `kC`. -/
theorem inviscid_balance_event_liminf_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (C1 : ℝ) (hC1 : 2 ≤ C1) (kC : ℕ) (hkC : 11 ≤ kC) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
        ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
        ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 →
        ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbalEvent M σ₀ ∧
          liminf (fun i ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ i) ω +
            ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ i) ω) ^ 2 +
            (ivpre_X M (ivbridge_shellLaw M hM hcstar) (ivbalNu σ₀ i) C1 (ivpre_alpha Creg γ) kC ω :
              ℝ≥0∞)) atTop < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hE⟩ := ivbalEvent_ae d hd cstar hcstar
  obtain ⟨γ₂, h₂, hY⟩ := ivbal_moment_Y d hd cstar hcstar
  obtain ⟨Ctail, hCt, hX⟩ := ivpre_depthMoments d cstar hcstar C1 hC1 kC hkC
  refine ⟨Ctail, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γ₃, h₃, -, -, hX⟩ := hX Creg hCreg
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min h₁ (lt_min h₂ h₃), fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨l1, l2, l3⟩ := hle
  have hexp : γ < ivbalExp M := by
    have hMγ : M.gamma = γ := hM.1
    rw [ivbalExp, hMγ]; linarith
  obtain ⟨Cb, hCb, hb⟩ := hY γ hγ l2 _ hexp
  obtain ⟨hα, B, C, hB, -, hX⟩ := hX γ hγ l3
  have hc : 0 < 4 * (1 - ivpre_alpha Creg γ) := by linarith [hα.2]
  have hXm (i : ℕ) : Measurable fun ω ↦
      (ivpre_X M (ivbridge_shellLaw M hM hcstar) (ivbalNu σ₀ i) C1 (ivpre_alpha Creg γ) kC ω : ℝ≥0∞) :=
    measurable_from_top.comp (ivpre_measurable_X M _ _ C1 _ kC)
  have hYm (i : ℕ) : Measurable fun ω ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ i) ω +
      ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ i) ω) ^ 2 :=
    (ivneg_measurable_K M _ _).add
      ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M _)).pow_const 2)
  have hXb (i : ℕ) : ∫⁻ ω, (ivpre_X M (ivbridge_shellLaw M hM hcstar) (ivbalNu σ₀ i) C1
      (ivpre_alpha Creg γ) kC ω : ℝ≥0∞) ∂M.P.toMeasure ≤
        ENNReal.ofReal (4 * (1 - ivpre_alpha Creg γ))⁻¹ * B := by
    refine (lintegral_mono fun ω ↦ natCast_le_mul_rpow hc _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact le_self_add.trans (hX M hM (ivbalNu σ₀ i)).1
  have hbound (i : ℕ) : ∫⁻ ω, (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ i) ω +
      ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ i) ω) ^ 2 +
      (ivpre_X M (ivbridge_shellLaw M hM hcstar) (ivbalNu σ₀ i) C1 (ivpre_alpha Creg γ) kC ω :
        ℝ≥0∞)) ∂M.P.toMeasure ≤ Cb + ENNReal.ofReal (4 * (1 - ivpre_alpha Creg γ))⁻¹ * B :=
    (lintegral_add_left (hYm i) _).trans_le
      (add_le_add (hb M hM hrot (ivbalNu σ₀ i)) (hXb i))
  have hlt := (lintegral_liminf_le (μ := M.P.toMeasure) fun i ↦ (hYm i).add (hXm i)).trans_lt
    ((liminf_le_of_frequently_le' (Frequently.of_forall (f := atTop) hbound)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hCb.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB⟩))
  filter_upwards [hE γ hγ l1 M hM hrot s₀ hs σ₀ hσ,
    ae_lt_top (Measurable.liminf fun i ↦ (hYm i).add (hXm i)) hlt.ne] with ω h1 h2
  exact ⟨h1, h2⟩

end IntermittentField.Statements
