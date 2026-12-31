module

public import QuenchedIntermittency.Ext.UpdB.Strain.Profile
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The real roots defining the strain coefficients

The critical root is obtained from the increasing function `t Υ'(t) - Υ(t)`.
After this root is found, the strictly increasing secant slope crosses its
critical target because a tangent at any larger argument gives a larger slope.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- The derivative of the strain profile is strictly increasing, and the difference
between its tangent and secant terms is strictly increasing for nonnegative arguments. -/
theorem strainProfile_deriv_strictMono (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) :
    let Υ := strainProfile cstar ρ hρ
    StrictMono (deriv Υ) ∧ StrictMonoOn (fun t ↦ t * deriv Υ t - Υ t) (Ici 0) := by
  let Υ := strainProfile cstar ρ hρ
  obtain ⟨-, hpos, -, hsmooth, -, -⟩ := strainProfile_analytic_properties cstar ρ hρ
  have h₂ : ContDiff ℝ 2 Υ := hsmooth.of_le (by simp)
  have hdiff : Differentiable ℝ Υ := h₂.differentiable (by norm_num)
  have hdiff' := h₂.differentiable_deriv_two
  refine ⟨strictMono_of_deriv_pos hpos, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuous_id.mul hdiff'.continuous).sub hdiff.continuous).continuousOn
  intro t ht
  have ht' : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
  have he : HasDerivAt (fun t ↦ t * deriv Υ t - Υ t) (t * deriv (deriv Υ) t) t := by
    convert ((hasDerivAt_id t).mul (hdiff' t).hasDerivAt).sub (hdiff t).hasDerivAt using 1
    · ext s
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq, one_mul]
      ring
  change 0 < deriv (fun s ↦ s * deriv Υ s - Υ s) t
  rw [he.deriv]
  exact mul_pos ht' (hpos t)

/-- Real representatives of the coefficients, given divergence of the critical difference. -/
theorem criticalCoeff_roots_of_tendsto (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ)
    (hdiverge : Tendsto (fun t ↦ t * deriv (strainProfile cstar ρ hρ) t - strainProfile cstar ρ hρ t)
      atTop atTop) :
    let Υ := strainProfile cstar ρ hρ
    let D : ℝ → ℝ := fun t ↦ t * deriv Υ t - Υ t
    ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ ⟨Λc, hc⟩ = (Λt : EReal) ∧
      StrictMonoOn D (Ici 0) ∧ D 0 = 0 ∧ Tendsto D atTop atTop ∧
      0 < Λc ∧ Λc < Λt ∧ D Λc = d ∧ 0 < deriv Υ Λc ∧ Υ Λt = Λt * deriv Υ Λc := by
  let Υ := strainProfile cstar ρ hρ
  let D : ℝ → ℝ := fun t ↦ t * deriv Υ t - Υ t
  change Tendsto D atTop atTop at hdiverge
  obtain ⟨h0, -, heven, hΥ, -, -⟩ := strainProfile_analytic_properties cstar ρ hρ
  obtain ⟨hderiv, hmono⟩ := strainProfile_deriv_strictMono cstar ρ hρ
  change StrictMono (deriv Υ) at hderiv
  change StrictMonoOn D (Ici 0) at hmono
  change Υ 0 = 0 at h0
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hdiff : Differentiable ℝ Υ := hΥ.differentiable (by simp)
  have hcontD : Continuous D :=
    (continuous_id.mul (hΥ.continuous_deriv (by simp))).sub hΥ.continuous
  have hD0 : D 0 = 0 := by simp only [D, zero_mul, h0, sub_zero]
  obtain ⟨r, hr, hDr⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdiverge.eventually_ge_atTop (d : ℝ))).exists
  obtain ⟨c, hc, hcD⟩ := intermediate_value_Icc hr.le hcontD.continuousOn
    (show (d : ℝ) ∈ Icc (D 0) (D r) by rw [hD0]; exact ⟨hd.le, hDr⟩)
  have hc0 : 0 < c := by
    refine lt_of_le_of_ne hc.1 fun h ↦ ?_
    rw [← h, hD0] at hcD
    exact hd.ne' hcD.symm
  have hcrit : criticalCoeff cstar ρ hρ = (c : EReal) := by
    change (⨆ (t : ℝ) (_ : 0 < t ∧ D t < d), (t : EReal)) = (c : EReal)
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.2 ?_
      exact ((hmono.lt_iff_lt ht.1.le hc0.le).1 (hcD ▸ ht.2)).le
    · apply le_of_not_gt
      intro h
      obtain ⟨q, hq₁, hq₂⟩ := EReal.lt_iff_exists_real_btwn.1 h
      obtain ⟨t, ht₁, ht₂⟩ := exists_between (max_lt hc0 (EReal.coe_lt_coe_iff.1 hq₂))
      have ht₀ := lt_of_le_of_lt (le_max_left 0 q) ht₁
      have hqt := lt_of_le_of_lt (le_max_right 0 q) ht₁
      have hDc := (hmono ht₀.le hc0.le ht₂).trans_eq hcD
      exact (hq₁.trans_le (EReal.coe_le_coe_iff.2 hqt.le)).not_ge
        (le_iSup₂ (f := fun t (_ : 0 < t ∧ D t < d) ↦ (t : EReal)) t ⟨ht₀, hDc⟩)
  have hderiv0 : deriv Υ 0 = 0 := by
    have h₀ : HasDerivAt Υ (deriv Υ 0) (-(0 : ℝ)) := by simpa using (hdiff 0).hasDerivAt
    have h := h₀.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h' : (fun t : ℝ ↦ Υ (-t)) = Υ := funext heven
    rw [Function.comp_def, h', mul_neg_one] at h
    linarith only [h.deriv]
  have hdc : 0 < deriv Υ c := hderiv0 ▸ hderiv hc0
  let φ : ℝ → ℝ := fun t ↦ Υ t / t
  have hφcont : ContinuousOn φ (Ioi 0) :=
    hΥ.continuous.continuousOn.div continuous_id.continuousOn fun t ht ↦ ne_of_gt ht
  have hφmono : StrictMonoOn φ (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hφcont fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    have h := ((hdiff t).hasDerivAt.div (hasDerivAt_id t) (ne_of_gt ht)).deriv
    simp only [id_eq, mul_one, mul_comm (deriv Υ t) t] at h
    change deriv φ t = D t / t ^ 2 at h
    rw [h]
    exact div_pos (hD0 ▸ hmono (show 0 ∈ Ici (0 : ℝ) from le_rfl) ht.le ht) (sq_pos_of_pos ht)
  have hφc : φ c < deriv Υ c := by
    apply (div_lt_iff₀ hc0).2
    change c * deriv Υ c - Υ c = (d : ℝ) at hcD
    linarith only [hcD, hd]
  let s := c + 1
  have hcs : c < s := by dsimp [s]; linarith
  have hds := hderiv hcs
  let b := max (s + 1) ((s * deriv Υ s - Υ s) / (deriv Υ s - deriv Υ c) + 1)
  have hsb : s < b := (lt_add_one _).trans_le (le_max_left _ _)
  have hb : 0 < b := hc0.trans (hcs.trans hsb)
  have hφb : deriv Υ c < φ b := by
    have hdiffpos : 0 < deriv Υ s - deriv Υ c := sub_pos.2 hds
    have hineq : s * deriv Υ s - Υ s < b * (deriv Υ s - deriv Υ c) := by
      apply (div_lt_iff₀ hdiffpos).1
      exact (lt_add_one _).trans_le (le_max_right _ _)
    obtain ⟨z, hz, hzEq⟩ := exists_deriv_eq_slope Υ hsb hΥ.continuous.continuousOn
      hdiff.differentiableOn
    have hsz := hderiv hz.1
    rw [hzEq, lt_div_iff₀ (sub_pos.2 hsb)] at hsz
    apply (lt_div_iff₀ hb).2
    nlinarith only [hineq, hsz]
  have hcB : c ≤ b := (hcs.trans hsb).le
  obtain ⟨y, hy, hyEq⟩ := intermediate_value_Icc hcB
    (hφcont.mono fun t ht ↦ hc0.trans_le ht.1)
    (show deriv Υ c ∈ Icc (φ c) (φ b) from ⟨hφc.le, hφb.le⟩)
  have hcy : c < y := lt_of_le_of_ne hy.1 fun e ↦ hφc.ne (e ▸ hyEq)
  have hy0 := hc0.trans hcy
  refine ⟨c, y, hcrit, ?_, hmono, hD0, hdiverge, hc0, hcy, hcD, hdc, ?_⟩
  · have hcReal : (criticalCoeff cstar ρ hρ).toReal = c := by rw [hcrit, EReal.toReal_coe]
    unfold terminalCoeff
    dsimp only
    rw [hcReal]
    exact le_antisymm
      (iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.2 (by
        apply (hφmono.le_iff_le ht.1 hy0).1
        rw [hyEq]
        exact (div_le_iff₀ ht.1).2 (by simpa only [mul_comm] using ht.2)))
      (le_iSup₂ (f := fun t (_ : 0 < t ∧ Υ t ≤ t * deriv Υ c) ↦ (t : EReal)) y
        ⟨hy0, (by
          rw [mul_comm]
          exact (div_le_iff₀ hy0).1 hyEq.le)⟩)
  · have h := (div_eq_iff (ne_of_gt hy0)).1 hyEq
    simpa only [mul_comm] using h

end QuenchedIntermittency
