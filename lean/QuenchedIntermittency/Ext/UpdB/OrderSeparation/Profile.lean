module

public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
import Mathlib.Analysis.Convex.Deriv
import QuenchedIntermittency.Ext.UpdB.Strain.Coefficients

/-! # The profile at the critical coefficient and the parameters of the secant

`sections/12-order.tex:521-543` (Steps 9a and 9b of the proof of Theorem 3.19). The critical and
terminal coefficients are read off the convex profile `Υ`, and a secant of `Υ` just above `Λ_c` has
codimension above `d`, with room for a relative error `η`.
-/

public section

open MeasureTheory Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency

/-- The profile is nonnegative. -/
theorem strainProfile_nonneg {d : ℕ} [NeZero d] (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) (t : ℝ) : 0 ≤ strainProfile cstar ρ hρ t := by
  obtain ⟨-, -, -, -, -, h⟩ := strainProfile_analytic_properties cstar ρ hρ
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  exact (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))).trans (h t)

/-- Step 9a (`12-order.tex:521–526`): the coefficients are reals `0 < Λ_c < Λ_t`, the identity
(e.ord9.crit) `Υ(Λ_c) + d = Λ_cΥ′(Λ_c)` holds, `λΥ′(λ) − Υ(λ) > d` for `λ > Λ_c`, and
`Υ(λ)/λ − Υ′(Λ_c)` has the sign of `λ − Λ_t` for `λ > 0`. -/
theorem strainProfile_critical_terminal {d : ℕ} [NeZero d] (cstar : ℝ)
    (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ) :
    let Υ := strainProfile cstar ρ hρ
    ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ ⟨Λc, hc⟩ = (Λt : EReal) ∧ 0 < Λc ∧ Λc < Λt ∧
      Υ Λc + d = Λc * deriv Υ Λc ∧ 0 < deriv Υ Λc ∧
      (∀ t : ℝ, Λc < t → (d : ℝ) < t * deriv Υ t - Υ t) ∧
      (∀ t : ℝ, 0 < t → t < Λt → Υ t / t < deriv Υ Λc) ∧ Υ Λt / Λt = deriv Υ Λc ∧
      ∀ t : ℝ, Λt < t → deriv Υ Λc < Υ t / t := by
  intro Υ
  obtain ⟨h0, -, -, -, hcv, -⟩ := strainProfile_analytic_properties cstar ρ hρ
  obtain ⟨Λc, Λt, hc, ht, hD, -, -, hc₀, hct, hDc, hder, hΛt⟩ :=
    criticalCoeff_roots_of_tendsto cstar ρ hρ (tendsto_strainProfile_critical_difference cstar ρ hρ)
  have ht₀ : 0 < Λt := hc₀.trans hct
  have heq : Υ Λt / Λt = deriv Υ Λc := by
    rw [div_eq_iff ht₀.ne', mul_comm]
    exact hΛt
  have hmono {s t : ℝ} (hs : 0 < s) (hst : s < t) : Υ s / s < Υ t / t := by
    simpa only [Υ, h0, sub_zero] using hcv.secant_strict_mono
      (mem_univ 0) (mem_univ s) (mem_univ t) hs.ne' (hs.trans hst).ne' hst
  refine ⟨Λc, Λt, hc, ht, hc₀, hct, ?_, hder, fun t h ↦ ?_, fun t h₀ h ↦ heq ▸ hmono h₀ h, heq,
    fun t h ↦ heq ▸ hmono ht₀ h⟩
  · change Λc * deriv Υ Λc - Υ Λc = d at hDc
    linarith only [hDc]
  · exact hDc.symm.trans_lt (hD hc₀.le (hc₀.trans h).le h)

/-- Step 9b (`12-order.tex:533–538`): if `bΥ′(b) − Υ(b) > δ`, then for some `a < b` and `η < 1/2`
the codimension `(ax − by)/(b − a)` of the secant exceeds `δ` for all `x ≥ (1 − η)Υ(b)` and
`y ≤ (1 + η)Υ(a)`. -/
theorem exists_secant_parameters {Υ : ℝ → ℝ} {b δ : ℝ} (hb : 0 < b) (hΥ : DifferentiableAt ℝ Υ b)
    (hδ : δ < b * deriv Υ b - Υ b) :
    ∃ a η : ℝ, 0 < a ∧ a < b ∧ 0 < η ∧ η < 1 / 2 ∧ ∀ x y : ℝ, (1 - η) * Υ b ≤ x →
      y ≤ (1 + η) * Υ a → δ < (a * x - b * y) / (b - a) := by
  have hlim : Tendsto (fun a ↦ b * slope Υ b a - Υ b) (𝓝[<] b) (𝓝 (b * deriv Υ b - Υ b)) :=
    (((hasDerivAt_iff_tendsto_slope.1 hΥ.hasDerivAt).mono_left
      (nhdsWithin_mono b fun _ h ↦ ne_of_lt h)).const_mul b).sub_const _
  obtain ⟨a, haδ, ha, hab⟩ := ((hlim.eventually_const_lt hδ).and
    (Ioo_mem_nhdsLT hb)).exists
  have hba : 0 < b - a := sub_pos.2 hab
  let G : ℝ → ℝ := fun η ↦ (a * ((1 - η) * Υ b) - b * ((1 + η) * Υ a)) / (b - a)
  have hG : Continuous G := by fun_prop
  have hG₀ : δ < G 0 := by
    refine haδ.trans_eq ?_
    simp only [G, slope_def_field]
    rw [← neg_sub b a, ← neg_sub (Υ b) (Υ a), neg_div_neg_eq]
    field_simp
    ring
  obtain ⟨η, hη, hη₀, hη₁⟩ := (((hG.tendsto 0).eventually_const_lt hG₀).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨a, η, ha, hab, hη₀, hη₁, fun x y hx hy ↦ hη.trans_le ?_⟩
  exact div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left hx ha.le)
    (mul_le_mul_of_nonneg_left hy hb.le)) hba.le

/-- The secant of the exponents at the orders `ac` and `bc` has the codimension (e.ord9.sec). -/
theorem secant_codimension_scaled {a b c x y : ℝ} (hab : a < b) (hc : 0 < c) :
    b * c * ((x - y) / (b * c - a * c)) - x = (a * x - b * y) / (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [← sub_mul]
  field_simp
  ring

end QuenchedIntermittency
