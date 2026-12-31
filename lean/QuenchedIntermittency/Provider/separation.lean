module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.spatialAvg

import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Separation.Growth.Main.Proposition
import QuenchedIntermittency.Separation.Main.Moment
import QuenchedIntermittency.Separation.Main.Rate
import QuenchedIntermittency.Separation.Upper.Positive
import QuenchedIntermittency.Separation.Upper.Zero

/-! Proof of `QuenchedIntermittency.separation`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.10 (separation, `01-statements.tex:230–249`), (a)–(c) in one declaration (shared
`a, b, Λ_*, γ₀` and `C_reg`). `C_reg ≥ 1` depends only on `d, c*` (one existential for (b) and (c));
`a > 0`, `b`, `Λ_*` on `d, c*, c_G` (not on `κ` or `C_mol`, `01-statements.tex:252`); `γ₀` on the
data, `c_G`, `Λ`, `C_mol` (`Λ γ₀^{−1/2} ≥ 2`). With `p = Λ γ^{−1/2}`:
(a) at `ν > 0` under the molecular condition, `liminf_m log₃ 𝒮_p(m;n)/(m−n) ≥ aΛ² − b`, and at
`ν = 0`, `liminf_N N⁻¹ log₃ 𝒮⁰_p(N) ≥ aΛ² − b` (the inviscid structure function is *The intermittent
field*'s `inviscidStructureFn`, the limit `ν ↓ 0` at fixed depth; then `N → ∞`);
(b) almost surely, for all `n`, unit `ξ`, real `r ≥ 2`: `limsup_m log₃ X_{m,n}(r;ξ)/(m−n) ≤
C_reg √γ r`, and the same at `ν = 0`, `m = 0` for `X_{0,−N}(r;ξ)`;
(c) `aΛ² − b > C_reg Λ`, and for every real `r ≥ p` the lower limits of (a) at the order `r` are at
least `(r/p)(aΛ² − b)`, which exceeds `C_reg √γ r`. -/
theorem separation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ cG : ℝ, 0 < cG →
    ∃ a b Λstar : ℝ, 0 < a ∧
    ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 → ∀ Λ : ℝ, Λstar ≤ Λ → ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let h : ℝ := blockLength κ γ
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        HasGaussianComponent M γ cG →
      -- (a), positive viscosity `ν = M.nu`
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          ENNReal.log (structureFn M e' p (n + 2 + k) n (by omega)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
      -- (a), zero viscosity
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          ENNReal.log (inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
      -- (b), positive viscosity
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          ENNReal.log (ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (b), zero viscosity, `m = 0`
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (c)
      Creg * Λ < a * Λ ^ 2 - b ∧
      ∀ r : ℝ, p ≤ r →
        (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (structureFn M e' r (n + 2 + k) n (by omega)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
        Creg * Real.sqrt γ * r < r / p * (a * Λ ^ 2 - b) :=
  by
    have : NeZero d := ⟨by omega⟩
    obtain ⟨Cpos, γSS, hCpos, hγSS, _, hUpper⟩ := Separation.qisepUp_positive d hd cstar hcstar
    obtain ⟨Czero, _, hZero⟩ := Separation.qisepUp_zero d hd cstar hcstar
    let Creg := max Cpos Czero
    have hCreg := hCpos.trans (le_max_left Cpos Czero)
    obtain ⟨γA, hγA, hUpperZero⟩ := hZero Creg (le_max_right _ _)
    obtain ⟨γlim, hγlim, hLimit⟩ := exconv_limit d hd cstar hcstar
    refine ⟨Creg, hCreg, fun cG hcG ↦ ?_⟩
    obtain ⟨B, c, L, Ds, Kmin, hL, hDs, hB, hc, hKmin, hGrowth⟩ :=
      Separation.qigrow_proposition_structureFn d hd hcstar hcG
    let a : ℝ := c ^ 2 / (4 * (Ds : ℝ) * Real.log 3)
    let b : ℝ := d + 2 * B / Real.log 3
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hD : 0 < (Ds : ℝ) := by exact_mod_cast hDs
    have ha : 0 < a := by dsimp only [a]; positivity
    have hb : 0 ≤ b := by
      have := zero_lt_one.trans_le hB
      dsimp only [b]
      positivity
    refine ⟨a, b, max (2 * Kmin / c) (max 1 ((Creg + b + 1) / a)), ha, ?_⟩
    intro κ hκ Λ hΛ Cmol _
    have hΛ₁ : 1 ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
    have hΛ₀ := zero_lt_one.trans_le hΛ₁
    have hΛK : 2 * Kmin / c ≤ Λ := (le_max_left _ _).trans hΛ
    have hΛa : (Creg + b + 1) / a ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
    have hgap : Creg * Λ < a * Λ ^ 2 - b := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hΛa) hΛ₀.le
      have hbΛ := mul_le_mul_of_nonneg_left hΛ₁ hb
      nlinarith only [h, hbΛ, hΛ₁]
    let K := c * Λ / 2
    have hK : Kmin ≤ K := by
      have h := (div_le_iff₀ hc).1 hΛK
      dsimp only [K]
      linarith only [h]
    let Cmax := max 1 Cmol
    obtain ⟨γK, hγK, _, hG⟩ := hGrowth K hK Cmax
      (zero_le_one.trans (le_max_left _ _)) κ hκ
    obtain ⟨γblock, hγblock, _, hBlock⟩ :=
      exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
    let γ₀ := min ((Λ / 2) ^ (2 : ℕ)) (min γK (min γblock (min γlim (min γSS γA))))
    have hγ₀ : 0 < γ₀ := lt_min (by positivity)
      (lt_min hγK (lt_min hγblock (lt_min hγlim (lt_min hγSS hγA))))
    have hp_eq {γ : ℝ} (hγ : 0 < γ) : Λ * γ ^ (-(1 / 2 : ℝ)) = Λ / Real.sqrt γ := by
      rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hp_ge {γ : ℝ} (hγ : 0 < γ) (hγle : γ ≤ γ₀) : 2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) := by
      have hs := Real.sqrt_le_sqrt (hγle.trans (min_le_left _ _))
      rw [Real.sqrt_sq (by positivity : 0 ≤ Λ / 2)] at hs
      rw [hp_eq hγ, le_div_iff₀ (Real.sqrt_pos.2 hγ)]
      linarith only [hs]
    refine ⟨γ₀, hγ₀, hp_ge hγ₀ le_rfl, ?_⟩
    intro γ hγ hγle h p M hM hrot hGauss
    have hp : 2 ≤ p := hp_ge hγ hγle
    have hp₀ : 0 < p := zero_lt_two.trans_le hp
    have hγbounds := hγle
    change γ ≤ min ((Λ / 2) ^ (2 : ℕ)) (min γK (min γblock (min γlim (min γSS γA)))) at hγbounds
    simp only [le_min_iff] at hγbounds
    obtain ⟨_, hγk, hγb, hγl, hγs, hγa⟩ := hγbounds
    have hh : 0 < h := zero_lt_one.trans_le (hBlock γ hγ hγb).1
    have hps : p * Real.sqrt γ = Λ := by
      change Λ * γ ^ (-(1 / 2 : ℝ)) * Real.sqrt γ = Λ
      rw [hp_eq hγ, div_mul_cancel₀ _ (Real.sqrt_pos.2 hγ).ne']
    let A : ℝ := c ^ 2 * Λ ^ 2 / 4
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hcoef : c * p * (K * Real.sqrt γ) - K ^ 2 = A := by
      calc
        _ = c * K * (p * Real.sqrt γ) - K ^ 2 := by ring
        _ = A := by rw [hps]; dsimp only [K, A]; ring
    have hrate : A / ((Ds : ℝ) * Real.log 3) - b = a * Λ ^ 2 - b := by
      dsimp only [A, a]
      ring
    have hdepth : ∀ᶠ k : ℕ in atTop, L + 2 + Ds ≤ (k : ℤ) + 2 :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have hfinite {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ (M' : ABKModel d),
        IsShellModel M' γ cstar → IsRotationInvariant M' → HasGaussianComponent M' γ cG →
        ∀ n : ℤ, molecularRatio M'.nu γ cstar (n + 2) ≤ Cmax / h →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ENNReal.ofReal ((3 : ℝ) ^ ((a * Λ ^ 2 - b - ε) * ((k : ℝ) + 2))) ≤
            structureFn M' e' p (n + 2 + k) n (by omega) := by
      filter_upwards [hdepth, Separation.qisep_depth_lower d (by omega) hDs (L := L) p B hA hε]
        with k hk hratek M' hM' hrot' hGauss' n hn e' he'
      have hkm : L + 2 + Ds ≤ n + 2 + (k : ℤ) - n := by omega
      have H := hG γ hγ hγk M' hM' hrot' hGauss' n (n + 2 + k) hkm hn p hp e' he'
      dsimp only at H
      push_cast at H
      rw [show (n : ℝ) + 2 + (k : ℝ) - n = (k : ℝ) + 2 by ring, hcoef,
        add_sub_cancel_right, show (k : ℝ) + 2 + 1 = k + 3 by ring] at H
      have hR := hratek n
      change (3 : ℝ) ^ ((A / ((Ds : ℝ) * Real.log 3) - b - ε) * ((k : ℝ) + 2)) ≤ _ at hR
      rw [hrate] at hR
      exact (ENNReal.ofReal_le_ofReal hR).trans H
    have hpos (n : ℤ) (hn : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h)
        (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k : ℕ in atTop, ENNReal.ofReal ((3 : ℝ) ^ ((a * Λ ^ 2 - b - ε) * ((k : ℝ) + 2))) ≤
          structureFn M e' p (n + 2 + k) n (by omega) :=
      (hfinite hε).mono fun _ hk ↦ hk M hM hrot hGauss n
        (hn.trans (div_le_div_of_nonneg_right (le_max_right _ _) hh.le)) e' he'
    have hzero (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k : ℕ in atTop, ENNReal.ofReal ((3 : ℝ) ^ ((a * Λ ^ 2 - b - ε) * ((k : ℝ) + 2))) ≤
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega) := by
      filter_upwards [hfinite hε] with k hk
      let n : ℤ := -((k : ℤ) + 2)
      have hm : n + 2 ≤ 0 := by dsimp only [n]; omega
      have hn : n + 2 + (k : ℤ) = 0 := by dsimp only [n]; omega
      let F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
      have : F.NeBot := ivlim_neBot
      have hν : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ molecularRatio ν.1 γ cstar (n + 2)) F (𝓝 0) := by
        have hcont : Continuous fun x : ℝ ↦ molecularRatio x γ cstar (n + 2) := by
          unfold molecularRatio
          fun_prop
        have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) F (𝓝 0) :=
          tendsto_comap.mono_right nhdsWithin_le_nhds
        simpa [molecularRatio, Function.comp_def] using (hcont.tendsto 0).comp hv
      have hmol : ∀ᶠ ν in F, molecularRatio ν.1 γ cstar (n + 2) < Cmax / h :=
        hν.eventually_lt_const (div_pos (zero_lt_one.trans_le (le_max_left _ _)) hh)
      have hlim := hLimit γ hγ hγl M hM hrot e' he' p hp 0 n hm
      have hN : 0 - n = (k : ℤ) + 2 := by dsimp only [n]; omega
      have hpoint : ENNReal.ofReal ((3 : ℝ) ^ ((a * Λ ^ 2 - b - ε) * ((k : ℝ) + 2))) ≤
          inviscidStructureFn M e' p (0 - n) (by omega) := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [hmol] with ν hνmol
        have H := hk { M with nu := ν.1, nu_pos := ν.2 } hM hrot hGauss n hνmol.le e' he'
        simpa only [hn] using H
      simpa only [hN] using hpoint
    refine ⟨fun n hn e' he' ↦ Common.qicommon_liminf_logRate_ge (hpos n hn e' he'),
      fun e' he' ↦ Common.qicommon_liminf_logRate_ge (hzero e' he'), ?_, ?_, hgap, ?_⟩
    · filter_upwards [hUpper γ hγ hγs M hM hrot] with ω hω n ξ hξ r hr
      have hr₀ := zero_lt_two.trans_le hr
      refine (hω n ξ hξ r hr₀).trans (EReal.coe_le_coe_iff.2 ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hr₀.le
    · filter_upwards [hUpperZero γ hγ hγa M hM hrot] with ω hω ξ hξ r hr
      exact hω ξ hξ r (zero_lt_two.trans_le hr)
    · intro r hpr
      have hs : 0 < r / p := div_pos (hp₀.trans_le hpr) hp₀
      refine ⟨?_, ?_, ?_⟩
      · intro n hn e' he'
        exact Separation.qisep_power_rate_lower hs
          (fun k ↦ Separation.qisep_structureFn_rpow_le M e' hp₀ hpr (by omega))
          (hpos n hn e' he')
      · intro e' he'
        apply Separation.qisep_power_rate_lower hs _ (hzero e' he')
        intro k
        have hm : (0 : ℤ) + 2 ≤ (k : ℤ) + 2 := by omega
        have hlimP := hLimit γ hγ hγl M hM hrot e' he' p hp ((k : ℤ) + 2) 0 hm
        have hlimR := hLimit γ hγ hγl M hM hrot e' he' r (hp.trans hpr) ((k : ℤ) + 2) 0 hm
        have := ivlim_neBot
        have hmono := le_of_tendsto_of_tendsto'
          ((ENNReal.continuous_rpow_const.tendsto _).comp hlimP) hlimR
          (fun ν ↦ Separation.qisep_structureFn_rpow_le { M with nu := ν.1, nu_pos := ν.2 } e' hp₀ hpr hm)
        simpa only [sub_zero] using hmono
      · have heq : r / p * (Creg * Λ) = Creg * Real.sqrt γ * r := by
          rw [← hps]
          field_simp
        rw [← heq]
        exact mul_lt_mul_of_pos_left hgap hs

end

end QuenchedIntermittency.Provider
