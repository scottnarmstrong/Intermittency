module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.Truncated
public import QuenchedIntermittency.Frozen.Defs.criticalCoeff
import AnomalousScaling.Ext.Roots.Radius
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Frozen.inviscidStructureFn_eq
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Exponents
import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelBounds
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import QuenchedIntermittency.Ext.UpdB.OrderSecond.TruncatedFirst
import QuenchedIntermittency.Ext.UpdB.OrderSecond.TruncatedSecond
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.Main
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.SmoothedGrowth
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-!
# The first and the second moments of the truncated average

`sections/12-order.tex`, Step 8.3, (e.ord7.trunc), case (b): for `Λ < Λ_c` the truncated average at `ν = 0`
keeps at least `3/4` of the lower bound for the mean of the spatial average, and its second moment is at most
`C ^ p 𝒮⁰_p(N) ^ 2`. The upper profile of Step 5 is `structureFn_upper_profile`; the lower scale inequality of
Step 6 is a hypothesis.

The constants depend on `d`, `cstar`, `Λ₀`, `Λ` and the function `Υ`, and not on `γ` or the law.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Below the critical coefficient, `𝖣(Λ) = Λ Υ'(Λ) - Υ(Λ) < d`. -/
theorem order_legendre_lt_of_lt_criticalCoeff {d : ℕ} [NeZero d] {cstar : ℝ}
    {ρ : ProbabilityMeasure (ShellField d)} (hρ : IsModelZeroShellLaw cstar ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : (Λ : EReal) < criticalCoeff cstar ρ hρ) :
    Λ * deriv (strainProfile cstar ρ hρ) Λ - strainProfile cstar ρ hρ Λ < d := by
  obtain ⟨-, -, -, hs, hc, -⟩ := strainProfile_analytic_properties cstar ρ hρ
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
  obtain ⟨⟨-, htd⟩, hlt⟩ := lt_iSup_iff.1 ht
  exact (orderProfile_legendre_monotone hc.convexOn (hs.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) hΛ
    (EReal.coe_lt_coe_iff.1 hlt).le).trans_lt htd

private theorem le_inv_mul_of_mul_le {A : ℝ} (hA : 0 < A) {x y : ℝ≥0∞} (h : ENNReal.ofReal A * x ≤ y) :
    x ≤ ENNReal.ofReal A⁻¹ * y := by
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one, one_mul]

/-- The two consequences of the lower scale inequality at one order. -/
private theorem lower_scale_bounds {d : ℕ} [NeZero d] {M : ABKModel d} {e : Vec d} {p cm η : ℝ} (hcm : 0 < cm)
    {N : ℤ} (hN : 2 ≤ N)
    (h : ∀ s : ℤ, 0 ≤ s → ∀ hs : s ≤ N - 2, ENNReal.ofReal (cm ^ p * (3 : ℝ) ^ (η * s)) *
      inviscidStructureFn M e p (N - s) (by omega) ≤ inviscidStructureFn M e p N hN)
    (h₂ : ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ inviscidStructureFn M e p 2 le_rfl) :
    (∀ s : ℕ, (s : ℤ) + 2 ≤ N → exexistSeq M e p (N - s).toNat ≤
      ENNReal.ofReal ((cm⁻¹) ^ p * (3 : ℝ) ^ (-η * s)) * inviscidStructureFn M e p N hN) ∧
    1 ≤ ENNReal.ofReal ((4 / 3 * cm⁻¹) ^ p * (3 : ℝ) ^ (-η * (N - 2))) * inviscidStructureFn M e p N hN := by
  have hinv (x : ℝ) : (cm ^ p * (3 : ℝ) ^ (η * x))⁻¹ = (cm⁻¹) ^ p * (3 : ℝ) ^ (-η * x) := by
    rw [mul_inv, ← Real.inv_rpow hcm.le, ← Real.rpow_neg (by norm_num), neg_mul]
  constructor
  · intro s hs
    have h₁ := le_inv_mul_of_mul_le (by positivity) (h s (Int.natCast_nonneg s) (by omega))
    rw [hinv, Int.cast_natCast, exexistSeq_eq M e p (n := (N - s).toNat) _ (by omega)] at h₁
    exact h₁
  · have h₁ := le_inv_mul_of_mul_le (by positivity) (h (N - 2) (by omega) le_rfl)
    rw [hinv, exexist_inv_congr M e p (show N - (N - 2) = 2 by ring) _ le_rfl] at h₁
    have h₃ := mul_le_mul' (le_refl (ENNReal.ofReal ((4 / 3 : ℝ) ^ p))) (h₂.trans h₁)
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)] at h₃
    norm_num at h₃ ⊢
    exact h₃

/-- The choice of `M₀`: the discarded parts are at most a quarter of the lower bound. -/
private theorem discarded_const_le {τ₀ p t D₀ G C₁ CF c Cp U η : ℝ} (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hp : 1 ≤ p) (ht : t = (1 + τ₀) * p) (hD : 1 ≤ D₀) (hG : 1 ≤ G) (hC₁ : 1 ≤ C₁) (hCF : 1 ≤ CF) (hc : 1 ≤ c)
    (hCp : 1 ≤ Cp) (hη : η ≤ U) (hU : 0 ≤ U) :
    ((4 * D₀ * (G * (C₁ * (C₁ * CF) ^ 2 * c) + D₀ * (Cp ^ 2 * (4 / 3 * c)) * (3 : ℝ) ^ (2 * U))) ^ (1 / τ₀)) ^
        (-(t - p)) * (G * C₁ ^ p * (C₁ * CF) ^ t * c ^ p +
          D₀ ^ (t / 2) * (Cp ^ t * (4 / 3 * c) ^ p * (3 : ℝ) ^ (2 * η))) ≤ 1 / 4 * D₀ ^ (-p / 2) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hD₀ : 0 < D₀ := zero_lt_one.trans_le hD
  have hC₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hF₀ : 0 < CF := zero_lt_one.trans_le hCF
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hCp₀ : 0 < Cp := zero_lt_one.trans_le hCp
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have ht₂ : t ≤ 2 * p := by
    rw [ht]
    exact mul_le_mul_of_nonneg_right (by linarith only [hτ₀.2]) hp₀.le
  have hsq {x : ℝ} (hx : 1 ≤ x) : x ^ t ≤ (x ^ 2) ^ p := by
    rw [← Real.rpow_ofNat, ← Real.rpow_mul (zero_le_one.trans hx)]
    exact Real.rpow_le_rpow_of_exponent_le hx ht₂
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * U) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨q₁, hq₁⟩ : ∃ q : ℝ, q = G * (C₁ * (C₁ * CF) ^ 2 * c) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q : ℝ, q = D₀ * (Cp ^ 2 * (4 / 3 * c)) * (3 : ℝ) ^ (2 * U) := ⟨_, rfl⟩
  have hq₁₀ : 0 < q₁ := by rw [hq₁]; positivity
  have hq₂₀ : 0 < q₂ := by rw [hq₂]; positivity
  have h₁ : G * C₁ ^ p * (C₁ * CF) ^ t * c ^ p ≤ q₁ ^ p := by
    calc G * C₁ ^ p * (C₁ * CF) ^ t * c ^ p ≤ G * C₁ ^ p * ((C₁ * CF) ^ 2) ^ p * c ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq (one_le_mul_of_one_le_of_one_le hC₁ hCF))
            (by positivity)) (by positivity)
      _ = G * (C₁ * (C₁ * CF) ^ 2 * c) ^ p := by
          rw [Real.mul_rpow (by positivity) hc₀.le, Real.mul_rpow hC₀.le (by positivity)]
          ring
      _ ≤ _ := by rw [hq₁]; exact order_mul_rpow_absorb hG (by positivity) hp
  have h₂ : D₀ ^ (t / 2) * (Cp ^ t * (4 / 3 * c) ^ p * (3 : ℝ) ^ (2 * η)) ≤ q₂ ^ p := by
    have a₁ : D₀ ^ (t / 2) ≤ D₀ ^ p := Real.rpow_le_rpow_of_exponent_le hD (by linarith only [ht₂])
    have a₂ : (3 : ℝ) ^ (2 * η) ≤ ((3 : ℝ) ^ (2 * U)) ^ p :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη])).trans (Real.self_le_rpow_of_one_le h3 hp)
    calc _ ≤ D₀ ^ p * ((Cp ^ 2) ^ p * (4 / 3 * c) ^ p * ((3 : ℝ) ^ (2 * U)) ^ p) :=
          mul_le_mul a₁ (mul_le_mul (mul_le_mul_of_nonneg_right (hsq hCp) (by positivity)) a₂ (by positivity)
            (by positivity)) (by positivity) (by positivity)
      _ = _ := by
          rw [hq₂, ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow hD₀.le (by positivity), ← mul_assoc D₀]
  have h₃ : ((4 * D₀ * (q₁ + q₂)) ^ (1 / τ₀)) ^ (-(t - p)) = ((4 * D₀ * (q₁ + q₂))⁻¹) ^ p := by
    rw [← Real.rpow_mul (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ht]
    congr 1
    have := hτ₀.1.ne'
    field_simp
    ring
  rw [← hq₁, ← hq₂, h₃]
  calc _ ≤ ((4 * D₀ * (q₁ + q₂))⁻¹) ^ p * (q₁ + q₂) ^ p :=
        mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans (Real.add_rpow_le_rpow_add hq₁₀.le hq₂₀.le hp))
          (by positivity)
    _ = (1 / 4 : ℝ) ^ p * D₀ ^ (-p) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hD₀.le, ← Real.inv_rpow hD₀.le,
          ← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        field_simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hp)
        (Real.rpow_le_rpow_of_exponent_le hD (by linarith only [hp₀])) (by positivity) (by norm_num)

/-- The constant of the second moment. -/
private theorem second_const_le {p D₀ P m C₂ CF c U η : ℝ} (hp : 1 ≤ p) (hD : 1 ≤ D₀) (hP : 1 ≤ P) (hm : 0 < m)
    (hC₂ : 0 < C₂) (hCF : 0 < CF) (hc : 0 < c) (hη : η ≤ U) (hU : 0 ≤ U) :
    P * m ^ p * (C₂ ^ p * (C₂ * CF) ^ p * (c ^ p) ^ 2 + D₀ ^ (p / 2) * ((4 / 3 * c) ^ p * (3 : ℝ) ^ (2 * η))) ≤
      (P * (m * (C₂ * (C₂ * CF) * c ^ 2 + D₀ * (4 / 3 * c * (3 : ℝ) ^ (2 * U))))) ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hD₀ : 0 < D₀ := zero_lt_one.trans_le hD
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * U) := Real.one_le_rpow (by norm_num) (by positivity)
  have h₁ : C₂ ^ p * (C₂ * CF) ^ p * (c ^ p) ^ 2 = (C₂ * (C₂ * CF) * c ^ 2) ^ p := by
    rw [Real.rpow_pow_comm hc.le, ← Real.mul_rpow hC₂.le (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
  have h₂ : D₀ ^ (p / 2) * ((4 / 3 * c) ^ p * (3 : ℝ) ^ (2 * η)) ≤ (D₀ * (4 / 3 * c * (3 : ℝ) ^ (2 * U))) ^ p := by
    have h : (D₀ * (4 / 3 * c * (3 : ℝ) ^ (2 * U))) ^ p =
        D₀ ^ p * ((4 / 3 * c) ^ p * ((3 : ℝ) ^ (2 * U)) ^ p) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow hD₀.le (by positivity)]
    rw [h]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD (by linarith only [hp₀])) (mul_le_mul_of_nonneg_left ?_
      (by positivity)) (by positivity) (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη])).trans
      (Real.self_le_rpow_of_one_le h3 hp)
  rw [h₁]
  calc _ ≤ P * m ^ p * (C₂ * (C₂ * CF) * c ^ 2 + D₀ * (4 / 3 * c * (3 : ℝ) ^ (2 * U))) ^ p :=
        mul_le_mul_of_nonneg_left ((add_le_add le_rfl h₂).trans
          (Real.add_rpow_le_rpow_add (by positivity) (by positivity) hp)) (by positivity)
    _ = P * (m * (C₂ * (C₂ * CF) * c ^ 2 + D₀ * (4 / 3 * c * (3 : ℝ) ^ (2 * U)))) ^ p := by
        rw [Real.mul_rpow hm.le (by positivity), mul_assoc]
    _ ≤ _ := order_mul_rpow_absorb hP (by positivity) hp

/-- **(e.ord7.trunc), case (b), from the lower scale inequality of Step 6.** Let `Υ` be the strain profile of
a shell law, `0 < Λ₀ ≤ Λ` and `Λ Υ'(Λ) - Υ(Λ) < d`, that is `Λ < Λ_c`. There are `L₀`, `ε₁`, `M₀`, `C` and a
threshold for `γ` such that, for all models with the profile `Υ`, all `p = λ γ ^ (-1/2)`, `λ ∈ [Λ₀, Λ]`, all
depths `N ≥ 2` and unit vectors `e`, `ξ`, one has `p ≥ 2` and the truncated average with
`a = (Υ'(λ) + ε₁) √γ` satisfies `E[𝖷̃⁰_N] ≥ (3/4) d ^ (-p/2) 𝒮⁰_p(N)` and
`E[(𝖷̃⁰_N) ^ 2] ≤ C ^ p 𝒮⁰_p(N) ^ 2`. The hypothesis `hlow` is the lower scale inequality in the conclusion of
`structureFn_lower_profile` (Step 6). -/
theorem order_truncated_moments_of_lower_profile (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hlow : ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ < Λ₁ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ cm : ℝ, 0 < cm ∧ cm ≤ 1 ∧ ∃ γlo : ℝ, 0 < γlo ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γlo →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      ∀ t ∈ Set.Icc Λ₀ Λ₁, ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s →
        ∀ hs : s ≤ N - 2,
          ENNReal.ofReal (cm ^ (t * γ ^ (-(1 / 2 : ℝ))) * (3 : ℝ) ^ ((1 - ε) * strainProfile cstar
              (ShellField.zeroShellLaw M.P) ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ t * s)) *
            inviscidStructureFn M e' (t * γ ^ (-(1 / 2 : ℝ))) (N - s) (by omega) ≤
          inviscidStructureFn M e' (t * γ ^ (-(1 / 2 : ℝ))) N hN)
    {Υ : ℝ → ℝ} (hΥ : ∃ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      strainProfile cstar ρ hρ = Υ)
    {Λ₀ Λ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hΛc : Λ * deriv Υ Λ - Υ Λ < d) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ Λ * ε₁ ≤ (d - (Λ * deriv Υ Λ - Υ Λ)) / 8 ∧
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      strainProfile cstar (ShellField.zeroShellLaw M.P) ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ = Υ →
      ∀ lam ∈ Set.Icc Λ₀ Λ, ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        let p : ℝ := lam * γ ^ (-(1 / 2 : ℝ))
        let a : ℝ := (deriv Υ lam + ε₁) * Real.sqrt γ
        2 ≤ p ∧
        ENNReal.ofReal (3 / 4 * (d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e p N hN ≤
          ∫⁻ ω, ENNReal.ofReal (inviscidTruncatedAvg L₀ M₀ a p N ξ ω) ∂M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (inviscidTruncatedAvg L₀ M₀ a p N ξ ω) ^ 2 ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p) * inviscidStructureFn M e p N hN ^ 2 := by
  obtain ⟨h0, heven, hs, hc⟩ : Υ 0 = 0 ∧ (∀ t, Υ (-t) = Υ t) ∧ ContDiff ℝ 2 Υ ∧ ConvexOn ℝ Set.univ Υ := by
    obtain ⟨ρ, hρ, rfl⟩ := hΥ
    obtain ⟨h0, -, heven, hs, hc, -⟩ := strainProfile_analytic_properties cstar ρ hρ
    exact ⟨h0, heven, hs.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))), hc.convexOn⟩
  have hΛp : 0 < Λ := hΛ₀.trans_le hΛ
  have hΛ2 : Λ₀ ≤ 2 * Λ := by linarith only [hΛ, hΛp]
  obtain ⟨Δ₀, hΔ⟩ : ∃ Δ₀ : ℝ, Δ₀ = d - (Λ * deriv Υ Λ - Υ Λ) := ⟨_, rfl⟩
  have hΔ₀ : 0 < Δ₀ := hΔ ▸ sub_pos.2 hΛc
  obtain ⟨M₂, hM₂, hM₂', ε₁, hε₁, hε₁', τ₀, hτ₀, hτ₀', τ, hτ, ε, hε, hpar₁, hpar₂⟩ :=
    orderExponent_exists_parameters hc hs heven h0 hΛ₀ hΛ hΔ₀
  have hε2 : ε < 1 / 2 := by linarith only [hε.2]
  obtain ⟨R, hR, hr₀, hr₁, hRτ⟩ := order_exists_holder_index hτ.1
  obtain ⟨jd, -, hjd'⟩ := exmax_exists_jd d
  have hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 := by
    have h₁ : 0 ≤ rhoC d := by
      rw [rhoC_eq]
      positivity
    have h₂ := Real.sqrt_nonneg (d : ℝ)
    linarith only [hjd', h₁, h₂, mul_nonneg h₁ h₂]
  obtain ⟨Cp, hCp, γ₁, hγ₁, hγ₁', HU⟩ := structureFn_upper_profile d hd cstar hcstar ε hε.1 hε2 Λ₀ (2 * Λ) hΛ₀ hΛ2
  obtain ⟨cm, hcm, hcm₁, γ₂, hγ₂, HL⟩ := hlow Λ₀ (2 * Λ) hΛ₀ (by linarith only [hΛ, hΛp]) ε hε.1 hε2
  obtain ⟨CF, hCF, γ₃, hγ₃, HF⟩ := orderF_le_of_upper_profile d hd cstar hcstar ε hε.1 Λ₀ (2 * Λ) hΛ₀ hΛ2 Cp hCp
  obtain ⟨C₁, hC₁, γ₄, hγ₄, H₁⟩ := order_truncated_discarded_le d hd cstar hcstar hjd hR hΛp
  obtain ⟨G, hG, H₁⟩ := H₁ (τ₀ * Λ₀ * ε₁ / 2) (by have := hτ₀.1; positivity)
  obtain ⟨C₂, hC₂, γ₅, hγ₅, H₂⟩ := order_truncated_sq_le d hd cstar hcstar hjd hR hΛp
  obtain ⟨P, hP, H₂⟩ := H₂ (Δ₀ / 2) (by positivity)
  obtain ⟨CS, hCS, γ₆, hγ₆, HS⟩ := order_spatialAvg_sq_le_of_depth_le d hd cstar hcstar (4 * ((jd + 10 : ℕ) : ℤ))
  obtain ⟨γ₇, hγ₇, HD⟩ := order_inviscid_directions d hd cstar hcstar
  obtain ⟨γ₈, hγ₈, HE⟩ := scale_face d hd cstar hcstar
  obtain ⟨γ₉, hγ₉, HT⟩ := inviscidStructureFn_eq d hd cstar hcstar
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hci : 1 ≤ cm⁻¹ := (one_le_inv₀ hcm).2 hcm₁
  have hU₀ : 0 ≤ Υ (2 * Λ) := h0.symm.le.trans (orderProfile_monotone hc hs heven le_rfl (by positivity))
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = (4 * d * (G * (C₁ * (C₁ * CF) ^ 2 * cm⁻¹) +
    d * (Cp ^ 2 * (4 / 3 * cm⁻¹)) * (3 : ℝ) ^ (2 * Υ (2 * Λ)))) ^ (1 / τ₀) := ⟨_, rfl⟩
  have hM₀₁ : 1 ≤ M₀ := by
    rw [hM₀]
    refine Real.one_le_rpow ?_ (one_div_nonneg.2 hτ₀.1.le)
    have h₁ : 1 ≤ G * (C₁ * (C₁ * CF) ^ 2 * cm⁻¹) := one_le_mul_of_one_le_of_one_le hG
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₁ hCF))) hci)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hd₁]) (h₁.trans (le_add_of_nonneg_right (by positivity)))
  have hM₀₀ : 0 < M₀ := zero_lt_one.trans_le hM₀₁
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hCF₀ : 0 < CF := zero_lt_one.trans_le hCF
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hCp₀ : 0 < Cp := zero_lt_one.trans_le hCp
  refine ⟨jd + 10, by omega, ε₁, hε₁, hΔ ▸ hε₁', M₀, hM₀₁, CS + P * (2 * M₀ * (C₂ * (C₂ * CF) * cm⁻¹ ^ 2 +
    d * (4 / 3 * cm⁻¹ * (3 : ℝ) ^ (2 * Υ (2 * Λ))))), hCS.trans (le_add_of_nonneg_right (by positivity)),
    min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) (min γ₇ (min γ₈ γ₉))), by positivity, ?_⟩
  intro γ hγ hle M hM hRot hlaw lam hlam e ξ he hξ N hN p a
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩, ⟨hle₅, hle₆⟩, hle₇, hle₈, hle₉⟩ := hle
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = γ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hg₀ : 0 < g := by rw [hg]; positivity
  have hsg : Real.sqrt γ * g = 1 := by
    rw [hg, Real.sqrt_eq_rpow, ← Real.rpow_add hγ, add_neg_cancel, Real.rpow_zero]
  have hlam₀ : 0 < lam := hΛ₀.trans_le hlam.1
  have hpg : p = lam * g := by rw [hg]
  have hp₂ : 2 ≤ p := by
    refine hγ₁'.trans ((mul_le_mul_of_nonneg_left ?_ hΛ₀.le).trans (mul_le_mul_of_nonneg_right hlam.1 (by positivity)))
    exact Real.rpow_le_rpow_of_nonpos hγ hle₁ (by norm_num)
  have hp₁ : 1 ≤ p := one_le_two.trans hp₂
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hpΛ : p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))) :=
    ⟨hp₂, mul_le_mul_of_nonneg_right hlam.2 (by positivity)⟩
  have hdir := (HD γ hγ hle₇ M hM hRot e ξ he hξ p hp₂ N hN).1
  refine ⟨hp₂, ?_⟩
  rcases lt_or_ge N (4 * ((jd + 10 : ℕ) : ℤ)) with hNL | hNL
  · simp only [inviscidTruncatedAvg_eq M₀ a p (show -N + 2 ≤ 0 by omega) hNL]
    refine ⟨le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hdir,
      (HS γ hγ hle₆ M hM hRot e ξ he hξ p hp₁ N hN hNL.le).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) hp₀.le)) le_rfl)⟩
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  -- the inputs at the orders of this step
  have hup (t : ℝ) (ht : t ∈ Set.Icc Λ₀ (2 * Λ)) : inviscidStructureFn M e (t * g) N hN ≤
      ENNReal.ofReal (Cp ^ (t * g) * (3 : ℝ) ^ ((1 + ε) * Υ t * N)) := by
    rw [← hlaw, hg]
    exact ((HU γ hγ hle₁ M hM hRot).2.2 t ht e he).2 N hN
  have hFt (t : ℝ) (ht : t ∈ Set.Icc Λ₀ (2 * Λ)) (s : ℕ) :
      orderF M e (t * g) s ≤ CF * (3 : ℝ) ^ ((1 + ε) * Υ t / (t * g) * s) := by
    rw [← hlaw, hg]
    exact HF γ hγ hle₃ M hM hRot t ht e he ((HU γ hγ hle₁ M hM hRot).2.2 t ht e he) s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - ε) * Υ lam := ⟨_, rfl⟩
  have hU₁ : 0 ≤ Υ lam := h0.symm.le.trans (orderProfile_monotone hc hs heven le_rfl hlam₀.le)
  have hηU : η ≤ Υ (2 * Λ) := by
    rw [hη]
    exact (mul_le_of_le_one_left hU₁ (by linarith only [hε.1])).trans
      (orderProfile_monotone hc hs heven hlam₀.le (by linarith only [hlam.2, hΛp]))
  obtain ⟨hshift, hone⟩ := lower_scale_bounds (M := M) (e := e) (p := p) (η := η) hcm hN (fun s hs₀ hs' ↦ by
    have h := HL γ hγ hle₂ M hM hRot lam ⟨hlam.1, by linarith only [hlam.2, hΛp]⟩ e he N hN s hs₀ hs'
    rw [hlaw, ← hη] at h
    exact h) ((HE γ hγ hle₈ M hM hRot e he p hp₁).2 2 le_rfl)
  have hN₀ : (0 : ℝ) ≤ N := by exact_mod_cast zero_le_two.trans hN
  have hStop : inviscidStructureFn M e p N hN ≠ ∞ := by
    have h := (HT γ hγ hle₉ M hM hRot e he p hp₂ 0 (-N) (by omega)).2.ne
    rwa [exexist_inv_congr M e p (show 0 - -N = N by ring) _ hN] at h
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = inviscidStructureFn M e p N hN := ⟨_, rfl⟩
  obtain ⟨r₀, hr⟩ : ∃ r₀ : ℝ, r₀ = 1 - 2 / (R : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hr₀ hr₁ hRτ
  have hinvr : lam / r₀ ≤ (1 + τ) * lam := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hRτ hlam₀.le
  have hlamr : lam ≤ lam / r₀ := le_div_self hlam₀.le hr₀ hr₁
  have hap : a * p = lam * (deriv Υ lam + ε₁) := by
    rw [hpg]
    linear_combination (deriv Υ lam + ε₁) * lam * hsg
  have hτ₁ : (1 + τ₀) * (1 + τ) ≤ 2 := by
    refine (mul_le_mul (show 1 + τ₀ ≤ 5 / 4 by linarith only [hτ₀.2]) (show 1 + τ ≤ 5 / 4 by linarith only [hτ.2])
      (by linarith only [hτ.1]) (by norm_num)).trans (by norm_num)
  constructor
  · -- the first moment
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + τ₀) * p := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 + τ₀) / r₀ * lam := ⟨_, rfl⟩
    have hx' : x = (1 + τ₀) * (lam / r₀) := by rw [hx]; ring
    have hτ1 : 1 ≤ 1 + τ₀ := by linarith only [hτ₀.1]
    have hxlam : lam / r₀ ≤ x := hx' ▸ le_mul_of_one_le_left (by positivity) hτ1
    have hx₀ : 0 < x := (hlam₀.trans_le hlamr).trans_le hxlam
    have hxI : x ∈ Set.Icc Λ₀ (2 * Λ) := by
      refine ⟨(hlam.1.trans hlamr).trans hxlam, ?_⟩
      calc x ≤ (1 + τ₀) * ((1 + τ) * lam) := hx' ▸ mul_le_mul_of_nonneg_left hinvr (by linarith only [hτ1])
        _ = (1 + τ₀) * (1 + τ) * lam := by ring
        _ ≤ _ := mul_le_mul hτ₁ hlam.2 hlam₀.le zero_le_two
    have htx : t / r₀ = x * g := by rw [ht, hpg, hx]; ring
    have hyI : (1 + τ₀) * lam ∈ Set.Icc Λ₀ (2 * Λ) := ⟨hlam.1.trans (le_mul_of_one_le_left hlam₀.le hτ1),
      mul_le_mul (by linarith only [hτ₀.2]) hlam.2 hlam₀.le zero_le_two⟩
    have hty : t = (1 + τ₀) * lam * g := by rw [ht, hpg]; ring
    have hatp : a * (t - p) = τ₀ * lam * (deriv Υ lam + ε₁) := by
      rw [ht]
      linear_combination τ₀ * hap
    have hEd := orderExponent_discarded_le hc hs heven h0 hΛ₀ hM₂' hM₂ hε₁ hτ₀ hτ hε.1.le hτ₀' hpar₁
      ⟨hr₀, hr₁⟩ hRτ hlam
    have hEt := orderExponent_discarded_le hc hs heven h0 hΛ₀ hM₂' hM₂ hε₁ hτ₀ hτ hε.1.le hτ₀' hpar₁
      (r₀ := 1) ⟨one_pos, le_rfl⟩ (by linarith only [hτ.1]) hlam
    rw [← hx, ← hη] at hEd
    rw [div_one, one_mul, ← hη] at hEt
    have hβ : (1 + ε) * Υ x / (x * g) * t = r₀ * (1 + ε) * Υ x := by
      have h : t = x * g * r₀ := by rw [← htx, div_mul_cancel₀ _ hr₀.ne']
      rw [h]
      field_simp
    have hterm : inviscidStructureFn M e t N hN ≤ ENNReal.ofReal (Cp ^ t * (4 / 3 * cm⁻¹) ^ p * (3 : ℝ) ^ (2 * η) *
        (3 : ℝ) ^ (a * (t - p) * N)) * inviscidStructureFn M e p N hN := by
      have h := hup _ hyI
      rw [← hty] at h
      refine (h.trans (le_mul_of_one_le_right' hone)).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h₁ : (3 : ℝ) ^ ((1 + ε) * Υ ((1 + τ₀) * lam) * N) * (3 : ℝ) ^ (-η * (N - 2)) ≤
          (3 : ℝ) ^ (2 * η) * (3 : ℝ) ^ (a * (t - p) * N) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h₀ : (1 + ε) * Υ ((1 + τ₀) * lam) - η - a * (t - p) ≤ 0 := by
          have : 0 ≤ τ₀ * Λ₀ * ε₁ / 2 := by have := hτ₀.1; positivity
          rw [hatp]
          linarith only [hEt, this]
        linarith only [mul_nonpos_of_nonpos_of_nonneg h₀ hN₀]
      calc _ = Cp ^ t * (4 / 3 * cm⁻¹) ^ p *
            ((3 : ℝ) ^ ((1 + ε) * Υ ((1 + τ₀) * lam) * N) * (3 : ℝ) ^ (-η * (N - 2))) := by ring
        _ ≤ Cp ^ t * (4 / 3 * cm⁻¹) ^ p * ((3 : ℝ) ^ (2 * η) * (3 : ℝ) ^ (a * (t - p) * N)) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
    have h := H₁ γ hγ hle₄ p hpΛ t ⟨ht ▸ le_mul_of_one_le_left hp₀.le hτ1,
        ht ▸ mul_le_mul_of_nonneg_right (by linarith only [hτ₀.2]) hp₀.le⟩
      (by rw [← hr, htx, ← hg]; exact mul_le_mul_of_nonneg_right hxI.2 hg₀.le) M hM hRot e ξ he hξ CF
      ((1 + ε) * Υ x / (x * g)) ((cm⁻¹) ^ p) η (Cp ^ t * (4 / 3 * cm⁻¹) ^ p * (3 : ℝ) ^ (2 * η)) a M₀ hCF₀.le
      (by positivity) (by positivity) hM₀₀ (by rw [hβ, hatp]; linarith only [hEd])
      (fun s ↦ by rw [← hr, htx]; exact hFt x hxI s) N hN hNL hshift hterm
    have hconst := discarded_const_le (G := G) (U := Υ (2 * Λ)) hτ₀ hp₁ ht hd₁ hG hC₁ hCF hci hCp hηU hU₀
    rw [← hM₀] at hconst
    have h' := (hdir.trans h).trans (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl))
    rw [← hS] at h' hStop ⊢
    refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
      (r := 1 / 4 * (d : ℝ) ^ (-p / 2))) hStop) (le_trans (le_of_eq ?_) h')
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · -- the second moment
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = lam / r₀ := ⟨_, rfl⟩
    rw [← hx] at hinvr hlamr
    have hx₀ : 0 < x := hlam₀.trans_le hlamr
    have hxΛ : x ≤ 2 * Λ := hinvr.trans (mul_le_mul (by linarith only [hτ.2]) hlam.2 hlam₀.le zero_le_two)
    have hpx : p / r₀ = x * g := by rw [hpg, hx]; ring
    have hΔlam : Δ₀ ≤ d - (lam * deriv Υ lam - Υ lam) := by
      rw [hΔ]
      exact sub_le_sub_left (orderProfile_legendre_monotone hc hs hlam₀.le hlam.2) _
    have hEp := orderExponent_pair_le (D := d) hΔ₀.le ⟨hlam₀.le, hlam.2⟩ hΔlam hε₁.le hε₁' (hpar₂ lam hlam)
    have hEt := orderExponent_terminal_le hc hs heven h0 (D := d) ⟨hlam₀.le, hlam.2⟩ hΔlam hε₁.le hτ.1.le hε.1.le
      hε₁' (hpar₂ lam hlam)
    have hβ : (1 + ε) * Υ x / (x * g) * p ≤ (1 + ε) * Υ ((1 + τ) * lam) := by
      have h : p = x * g * r₀ := by rw [← hpx, div_mul_cancel₀ _ hr₀.ne']
      have h' : (1 + ε) * Υ x / (x * g) * p = r₀ * ((1 + ε) * Υ x) := by
        rw [h]
        field_simp
      have hUx : 0 ≤ Υ x := h0.symm.le.trans (orderProfile_monotone hc hs heven le_rfl hx₀.le)
      have hε1 : 0 ≤ 1 + ε := by linarith only [hε.1]
      rw [h']
      exact (mul_le_of_le_one_left (mul_nonneg hε1 hUx) hr₁).trans
        (mul_le_mul_of_nonneg_left (orderProfile_monotone hc hs heven hx₀.le hinvr) hε1)
    have hone' : 1 ≤ ENNReal.ofReal ((4 / 3 * cm⁻¹) ^ p * (3 : ℝ) ^ (2 * η) * (3 : ℝ) ^ ((d - a * p) * N)) *
        inviscidStructureFn M e p N hN := by
      refine hone.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
      have h₀ : 0 ≤ d - a * p + η := by
        rw [hap, hη]
        linarith only [hEt, hΔ₀]
      linarith only [mul_nonneg h₀ hN₀]
    have h := H₂ γ hγ hle₅ p hpΛ (by rw [← hr, hpx, ← hg]; exact mul_le_mul_of_nonneg_right hxΛ hg₀.le)
      M hM hRot e ξ he hξ CF ((1 + ε) * Υ x / (x * g)) ((cm⁻¹) ^ p) η ((4 / 3 * cm⁻¹) ^ p * (3 : ℝ) ^ (2 * η)) a M₀
      hCF₀.le (by positivity) (by positivity) hM₀₀ (by rw [hap, hη]; linarith only [hEp, hβ])
      (fun s ↦ by rw [← hr, hpx]; exact hFt x ⟨hlam.1.trans hlamr, hxΛ⟩ s) N hN hNL hshift hone'
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine (second_const_le (U := Υ (2 * Λ)) hp₁ hd₁ hP (by positivity) hC₂₀ hCF₀ (inv_pos.2 hcm) hηU hU₀).trans ?_
    exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) hp₀.le

end QuenchedIntermittency
