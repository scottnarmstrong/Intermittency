module

public import QuenchedIntermittency.Ext.UpdB.Strain.CoefficientRoots
import QuenchedIntermittency.Ext.UpdB.Strain.Atoms
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Moments.Basic

/-! # Critical and terminal coefficients for model zero-shell laws

A bounded critical difference would bound the profile between a line and
a constant translate of that line at infinity. The upper bound makes the
slope an upper bound for the strain, while the lower bound forces an atom
there. Rotation invariance and trace zero rule out this atom.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency

/-- The critical difference tends to infinity on the model zero-shell domain. -/
theorem tendsto_strainProfile_critical_difference {d : ℕ} [NeZero d] (cstar : ℝ)
    (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ) :
    let Υ := strainProfile cstar ρ hρ
    Tendsto (fun t ↦ t * deriv Υ t - Υ t) atTop atTop := by
  let X := axialStrain (d := d) cstar hρ.1.1
  let Υ := strainProfile cstar ρ hρ
  let D : ℝ → ℝ := fun t ↦ t * deriv Υ t - Υ t
  change Tendsto D atTop atTop
  let μ := ρ.toMeasure
  let φ : ℝ → ℝ := fun t ↦ Υ t / t
  obtain ⟨h0, -, -, hsm, hcv, hlo⟩ := strainProfile_analytic_properties cstar ρ hρ
  obtain ⟨-, hD⟩ := strainProfile_deriv_strictMono cstar ρ hρ
  change Υ 0 = 0 at h0
  change StrictConvexOn ℝ univ Υ at hcv
  change StrictMonoOn D (Ici 0) at hD
  have hd : Differentiable ℝ Υ := hsm.differentiable (by simp)
  have hD₀ : D 0 = 0 := by simp only [D, h0, zero_mul, sub_zero]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hm (t : ℝ) : Integrable (fun j ↦ Real.exp (t * X j)) μ :=
    axialStrain_exp_integrable cstar ρ hρ t
  have hmgf (t : ℝ) : mgf X μ t = Real.exp (Υ t * Real.log 3) := by
    change mgf X μ t = Real.exp (Real.log (mgf X μ t) / Real.log 3 * Real.log 3)
    rw [div_mul_cancel₀ _ hlog.ne', Real.exp_log (mgf_pos (hm t))]
  refine tendsto_atTop.2 fun K ↦ ?_
  by_contra hn
  have hK (t : ℝ) (ht : 1 ≤ t) : D t ≤ K := le_of_not_gt fun h ↦
    hn ((eventually_ge_atTop t).mono fun s hs ↦
      h.le.trans (hD.monotoneOn (zero_le_one.trans ht) (zero_le_one.trans (ht.trans hs)) hs))
  have hK0 : 0 ≤ K := hD₀ ▸
    (hD.monotoneOn (show 0 ∈ Ici (0 : ℝ) from le_rfl) zero_le_one zero_le_one).trans (hK 1 le_rfl)
  let ψ : ℝ → ℝ := fun t ↦ (Υ t + K) / t
  have hanti : AntitoneOn ψ (Ici 1) := by
    have hcont : ContinuousOn ψ (Ici 1) :=
      (hsm.continuous.add (continuous_const (y := K))).continuousOn.div continuous_id.continuousOn
        fun t ht ↦ (zero_lt_one.trans_le ht).ne'
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact DifferentiableAt.differentiableWithinAt
        (((hd t).add_const K).div differentiableAt_id (zero_lt_one.trans ht).ne')
    intro t ht
    have ht₁ : 1 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    have ht₀ := zero_lt_one.trans ht₁
    have h := (((hd t).hasDerivAt.add_const K).div (hasDerivAt_id t) ht₀.ne').deriv
    have he : deriv ψ t = (D t - K) / t ^ 2 := by
      convert h using 1
      · rfl
      · simp only [id_eq, mul_one, D]
        congr 1
        ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hK t ht₁.le)) (sq_nonneg _)
  have hφ : MonotoneOn φ (Ici 1) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hy₀ : 0 < y := zero_lt_one.trans_le hy
    simpa only [φ, h0, sub_zero] using hcv.convexOn.secant_mono
      (a := 0) (mem_univ _) (mem_univ _) (mem_univ _) hx₀.ne' hy₀.ne' hxy
  let S := sSup (φ '' Ici 1)
  have hupper (t : ℝ) (ht : 1 ≤ t) : φ t ≤ ψ t := by
    change Υ t / t ≤ (Υ t + K) / t
    gcongr
    exact le_add_of_nonneg_right hK0
  have hbdd : BddAbove (φ '' Ici 1) := by
    refine ⟨ψ 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hupper t ht).trans (hanti le_rfl ht ht)
  have hS (t : ℝ) (ht : 1 ≤ t) : φ t ≤ S ∧ S ≤ ψ t := by
    refine ⟨le_csSup hbdd ⟨t, ht, rfl⟩, csSup_le ⟨φ 1, ⟨1, le_rfl, rfl⟩⟩ ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s t with hst | hts
    · exact (hφ hs ht hst).trans (hupper t ht)
    · exact (hupper s hs).trans (hanti ht hs hts)
  have hS0 : 0 < S := by
    apply lt_of_lt_of_le _ (hS 1 le_rfl).1
    change 0 < Υ 1 / 1
    rw [div_one]
    have harg : 1 < 1 + Real.log 3 / (2 * (d + 2)) * (1 : ℝ) ^ 2 :=
      lt_add_of_pos_right 1 (by positivity)
    exact (Real.logb_pos (by norm_num) harg).trans_le (hlo 1)
  let L := S * Real.log 3
  have hL0 : 0 < L := mul_pos hS0 hlog
  let F (t : ℝ) (j : ShellField d) := Real.exp (t * (X j - L))
  have hF (t : ℝ) : Integrable (F t) μ := by
    have he : F t = fun j ↦ Real.exp (-(t * L)) * Real.exp (t * X j) := by
      funext j
      dsimp [F]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact (hm t).const_mul _
  have hMbound (t : ℝ) (ht : 1 ≤ t) : mgf X μ t ≤ Real.exp (t * L) := by
    have hu := (div_le_iff₀ (zero_lt_one.trans_le ht)).1 (hS t ht).1
    rw [hmgf, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hu hlog.le).trans_eq (by dsimp [L]; ring)
  have haele : ∀ᵐ j ∂μ, X j ≤ L := by
    refine (ae_le_const_iff_forall_gt_measure_zero X L).2 fun q hq ↦ ?_
    have hb : ∀ᶠ t : ℝ in atTop, μ.real {j | q ≤ X j} ≤ Real.exp (t * (L - q)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      calc
        _ ≤ Real.exp (-t * q) * mgf X μ t :=
          measure_ge_le_exp_mul_mgf q (zero_le_one.trans ht) (hm t)
        _ ≤ Real.exp (-t * q) * Real.exp (t * L) :=
          mul_le_mul_of_nonneg_left (hMbound t ht) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hzero := ge_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hq))) hb
    exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hzero ENNReal.toReal_nonneg)).resolve_right
      (measure_ne_top μ _)
  have haelt : ∀ᵐ j ∂μ, X j < L :=
    haele.mp ((ae_axialStrain_ne_zero_atom cstar ρ hρ L hL0.ne').mono fun _ hn hle ↦
      lt_of_le_of_ne hle hn)
  have hi : Tendsto (fun n : ℕ ↦ ∫ j, F n j ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ : ShellField d ↦ (1 : ℝ))
      (fun n : ℕ ↦ (hF n).aestronglyMeasurable) (integrable_const _) (fun n ↦
        haele.mono fun j hj ↦ by
          change ‖Real.exp ((n : ℝ) * (X j - L))‖ ≤ 1
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero, Real.exp_le_exp]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 hj))
      (haelt.mono fun j hj ↦ Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg (sub_neg.2 hj)))
    simpa only [integral_zero] using h
  have hlower : ∀ᶠ n : ℕ in atTop, Real.exp (-K * Real.log 3) ≤ ∫ j, F n j ∂μ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbound := (le_div_iff₀ (zero_lt_one.trans_le hn')).1 (hS n hn').2
    have he : (∫ j, F n j ∂μ) = Real.exp (Υ n * Real.log 3 - n * L) := by
      have eq : F n = fun j ↦ Real.exp (-(n : ℝ) * L) * Real.exp (n * X j) := by
        funext j
        dsimp [F]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [eq, integral_const_mul, ← mgf, hmgf, ← Real.exp_add]
      congr 1
      ring
    rw [he, Real.exp_le_exp]
    have h' := mul_le_mul_of_nonneg_right hbound hlog.le
    dsimp [L]
    nlinarith only [h']
  exact (Real.exp_pos _).not_ge (ge_of_tendsto hi hlower)

/-- Step 2 of the proof of Theorem 3.19 (`12-order.tex:31–40`), for every law as in Definition 2.1:
with `𝖣(λ) = λΥ′(λ) − Υ(λ)`, `𝖣` increases strictly on `[0, ∞)` from `𝖣(0) = 0` to `∞`; `Λ_c` and
`Λ_t` are reals (the extended suprema are finite), `0 < Λ_c < Λ_t`, `𝖣(Λ_c) = d`, `Υ′(Λ_c) > 0` and
`Υ(Λ_t) = Λ_tΥ′(Λ_c)`. -/
theorem criticalCoeff_spec (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let Υ : ℝ → ℝ := strainProfile cstar ρ hρ
      let D : ℝ → ℝ := fun t ↦ t * deriv Υ t - Υ t
      ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ = (Λc : EReal)),
        terminalCoeff cstar ρ hρ ⟨Λc, hc⟩ = (Λt : EReal) ∧
        StrictMonoOn D (Set.Ici 0) ∧ D 0 = 0 ∧ Tendsto D atTop atTop ∧
        0 < Λc ∧ Λc < Λt ∧ D Λc = d ∧ 0 < deriv Υ Λc ∧
        Υ Λt = Λt * deriv Υ Λc := by
  have : NeZero d := ⟨by omega⟩
  intro γ _ _ M hM hRot
  let ρ := ShellField.zeroShellLaw M.P
  have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
  exact criticalCoeff_roots_of_tendsto cstar ρ hρ
    (tendsto_strainProfile_critical_difference cstar ρ hρ)

end QuenchedIntermittency
