module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import QuenchedIntermittency.Ext.Upd.Bounded.Rate
import LagrangianIntermittency.Peclet.Lower.Scales

/-! # Corollary 3.12: no separation of quadratic type for bounded shells

At a large `Λ`, a lower rate `a Λ² - b` exceeds the upper rate of Theorem 3.11
(`sections/10-bounded.tex:163-165`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- The quadratic lower rate exceeds the rate `C Λ log(2+Λ)` at arbitrarily large `Λ`. -/
private theorem exists_quadratic_gt {a : ℝ} (ha : 0 < a) (b l C : ℝ) (hC : 0 < C) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ l ≤ Λ ∧ C * Λ * Real.log (2 + Λ) < a * Λ ^ 2 - b := by
  let s := 1 + |l| + (4 * C + |b| + 1) / a
  have hb := abs_nonneg b
  have hl := abs_nonneg l
  have hq : 0 < (4 * C + |b| + 1) / a := by positivity
  have hs : 1 ≤ s := by dsimp only [s]; linarith
  have hs₀ : 0 < s := by linarith
  have has : 4 * C + |b| + 1 ≤ a * s := by
    rw [← div_le_iff₀' ha]
    dsimp only [s]
    linarith
  have hsq : s ≤ s ^ 2 := le_self_pow₀ hs (by norm_num)
  refine ⟨s ^ 2, hs.trans hsq, ?_, ?_⟩
  · refine le_trans ?_ hsq
    dsimp only [s]
    linarith [le_abs_self l]
  · have hlog : Real.log (2 + s ^ 2) ≤ 4 * s := by
      have h₁ : 2 + s ^ 2 ≤ (2 * s) ^ 2 := by nlinarith only [hs]
      calc
        _ ≤ Real.log ((2 * s) ^ 2) := Real.log_le_log (by positivity) h₁
        _ = 2 * Real.log (2 * s) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (2 * s) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 2 * s by positivity)
          linarith
        _ = _ := by ring
    have h₂ : C * s ^ 2 * Real.log (2 + s ^ 2) ≤ s ^ 3 * (4 * C) := by
      calc
        _ ≤ C * s ^ 2 * (4 * s) := by gcongr
        _ = _ := by ring
    have h₃ : s ^ 3 * (4 * C + |b| + 1) ≤ a * (s ^ 2) ^ 2 := by
      calc
        _ ≤ s ^ 3 * (a * s) := by gcongr
        _ = _ := by ring
    have h₄ : |b| + 1 ≤ s ^ 3 * (|b| + 1) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs)
    linarith [le_abs_self b]

/-- The block length is positive on `γ ≤ 1/4`, so that `1/h` is a genuine threshold. -/
private theorem blockLength_pos_of_le {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4) :
    (0 : ℝ) < blockLength κ γ := by
  have hlog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ (by linarith)
  exact Int.cast_pos.2 (Int.ceil_pos.2 (mul_pos hκ (abs_pos.2 hlog.ne)))

/-- Corollary 3.12 (no separation as in Theorem 3.10 for bounded shells,
`01-statements.tex:265–267`). Let `ρ` be a law of `𝐣₀`, almost surely bounded as in Theorem 3.11,
such that for every `γ ∈ (0, 1/4]` the independent shells with the laws of `3^{γk} 𝐣₀(3^{−k}·)` form
a law as in Definition 2.1 (a model `M` with `IsShellModel M γ cstar`, `IsRotationInvariant M` and
shell-zero law `ρ`; `IsShellModel` fixes the law of the sequence from `ρ` and `γ`). Fix a unit `e'`.
There are no `a > 0`, `b`, `Λ_*` such that for every `Λ ≥ Λ_*` there is `γ₀' > 0` with: for every
`γ ∈ (0, γ₀']`, `p = Λ γ^{−1/2}`, (e.sep.annealed) `liminf_m log₃ 𝒮_p(m;n)/(m − n) ≥ aΛ² − b` for
every `ν > 0` and `n` with `ϱ_{n+2} ≤ 1/h`. The same with (e.sep.inviscid) in place of
(e.sep.annealed). -/
theorem no_separation_bounded_shells_lib (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ M0 : ℝ, 0 < M0 → ∀ ρ : ProbabilityMeasure (ShellField d),
      (∀ᵐ j ∂ρ.toMeasure, IsBoundedShell j M0) →
      (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ M : ABKModel d, IsShellModel M γ cstar ∧
        IsRotationInvariant M ∧ ShellField.zeroShellLaw M.P = ρ) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (¬ ∃ a b Λstar : ℝ, 0 < a ∧ ∀ Λ : ℝ, Λstar ≤ Λ → ∃ γ₀' : ℝ, 0 < γ₀' ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀' →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ShellField.zeroShellLaw M.P = ρ →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) →
          ((a * Λ ^ 2 - b : ℝ) : EReal) ≤
            lowerLogRate (fun k ↦ structureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ))) (n + 2 + k) n
              (by omega))) ∧
      ¬ ∃ a b Λstar : ℝ, 0 < a ∧ ∀ Λ : ℝ, Λstar ≤ Λ → ∃ γ₀' : ℝ, 0 < γ₀' ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀' →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ShellField.zeroShellLaw M.P = ρ →
          ((a * Λ ^ 2 - b : ℝ) : EReal) ≤
            lowerLogRate (fun k ↦ inviscidStructureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ)))
              ((k : ℤ) + 2) (by omega)) :=
  by
  have : NeZero d := ⟨by omega⟩
  intro M0 hM0 ρ hρ hmodel e' he
  obtain ⟨_, C, _, hC, _, hrate⟩ := bounded_shells_rate_lib d hd cstar hcstar
  have hC' : 0 < C * (1 + M0) := by positivity
  have hlaw {M : ABKModel d} (hM : ShellField.zeroShellLaw M.P = ρ) :
      ∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0 := by
    rw [← hM] at hρ
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hρ
  constructor
  · rintro ⟨a, b, Λs, ha, hsep⟩
    obtain ⟨Λ, hΛ, hΛs, hgt⟩ := exists_quadratic_gt ha b Λs _ hC'
    obtain ⟨γ₀, hγ₀, _, _, hrate⟩ := hrate M0 hM0 Λ hΛ
    obtain ⟨γ₁, hγ₁, hsep⟩ := hsep Λ hΛs
    let γ := min γ₀ (min γ₁ (1 / 4))
    have hγ : 0 < γ := lt_min hγ₀ (lt_min hγ₁ (by norm_num))
    have hγ4 : γ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨M, hM, hrot, hMρ⟩ := hmodel γ hγ hγ4
    have hh := blockLength_pos_of_le (show 0 < κ by linarith [hκ.1]) hγ hγ4
    let n := ⌈Real.logb 3 (blockLength κ γ * (M.nu ^ 2 * γ / cstar)) / (2 * γ)⌉ - 2
    have hn : molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) := by
      rw [LagrangianIntermittency.Peclet.lipec_molecularRatio_le_iff M.nu_pos hγ hcstar.1 hh]
      simpa only [n, sub_add_cancel] using Int.le_ceil _
    have hlow := hsep γ hγ ((min_le_right _ _).trans (min_le_left _ _)) M hM hrot hMρ n hn
    have hup := (hrate γ hγ (min_le_left _ _) M hM hrot (hlaw hMρ)).1 n e' he
    exact (EReal.coe_le_coe_iff.1 (hlow.trans ((liminf_le_limsup).trans hup))).not_gt hgt
  · rintro ⟨a, b, Λs, ha, hsep⟩
    obtain ⟨Λ, hΛ, hΛs, hgt⟩ := exists_quadratic_gt ha b Λs _ hC'
    obtain ⟨γ₀, hγ₀, _, _, hrate⟩ := hrate M0 hM0 Λ hΛ
    obtain ⟨γ₁, hγ₁, hsep⟩ := hsep Λ hΛs
    let γ := min γ₀ (min γ₁ (1 / 4))
    have hγ : 0 < γ := lt_min hγ₀ (lt_min hγ₁ (by norm_num))
    obtain ⟨M, hM, hrot, hMρ⟩ := hmodel γ hγ ((min_le_right _ _).trans (min_le_right _ _))
    have hlow := hsep γ hγ ((min_le_right _ _).trans (min_le_left _ _)) M hM hrot hMρ
    have hup := (hrate γ hγ (min_le_left _ _) M hM hrot (hlaw hMρ)).2 e' he
    exact (EReal.coe_le_coe_iff.1 (hlow.trans ((liminf_le_limsup).trans hup))).not_gt hgt

end QuenchedIntermittency
