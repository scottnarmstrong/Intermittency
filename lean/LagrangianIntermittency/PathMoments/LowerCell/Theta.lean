module

public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Process.Quadratic.SquareMartingale
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The lower bound, Step 1: reduction to the conditional mean (`sections/09:49-56`)

`ljlowA_meanDissipation` is `𝒜(x) = 𝔼^x_ω[A_{τ_n}]`, and `ljlowA_theta` is `Θ_p`, the average of
`𝒜^{p/2}` over a slope with law `π`, the shells and a starting point uniform in `□_{m−2}` (the cells
of scale `n` tile `□_{m−2}` up to a null set). By Jensen's inequality and `𝔼𝖬² = 𝔼A`, `Θ_p` bounds
`S^L_p` and `D^L_p` from below, averaged over `π`; and `Θ_p` is at least `(E_π D^L_2)^{p/2}`, which
gives (e.mp.jensen) once (e.A.two) is known. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `𝒜(x) = 𝔼^x_ω[A_{τ_n}]` (`sections/09:49`), for the slope `ξ` and the cutoff `m`. -/
@[expose] noncomputable def ljlowA_meanDissipation (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (x : Vec d) : ℝ≥0∞ :=
  haveI : NeZero d := ⟨by omega⟩
  ∫⁻ w, pathDissipation (cube 0 m) M.nu (solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      ξ 0) (diffusiveTime M n).toNNReal w
    ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure

/-- `⨍_{□_{m−2}} 𝒜(x)^{p/2} dx`, the quenched form of `Θ_p`. -/
@[expose] noncomputable def ljlowA_quenchedTheta (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (volume (cube (0 : Vec d) (m - 2)))⁻¹ *
    ∫⁻ x in cube 0 (m - 2), ljlowA_meanDissipation M hd hγ m n ξ ω x ^ (p / 2)

/-- `Θ_p = E_π[⨍_Q 𝒜(x)^{p/2} dx]` (`sections/09:49`), with `π` the law of the slope. -/
@[expose] noncomputable def ljlowA_theta (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (π : Measure (Vec d)) : ℝ≥0∞ :=
  ∫⁻ ξ, ∫⁻ ω, ljlowA_quenchedTheta M hd hγ p m n ξ ω ∂M.P.toMeasure ∂π

/-- Jensen's inequality for a lower integral against a probability measure (no measurability). -/
theorem ljlowA_rpow_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, f x ∂μ) ^ q ≤ ∫⁻ x, f x ^ q ∂μ := by
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq μ f
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hq μ hg.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ENNReal.rpow_one, div_one] at h
  have h' := ENNReal.rpow_le_rpow h (zero_le_one.trans hq)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one, ← heq] at h'
  exact h'.trans (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hgf x) (zero_le_one.trans hq))

/-- The normalized Lebesgue measure of a triadic cube is a probability measure. -/
theorem ljlowA_isProbabilityMeasure_cube (c : Vec d) (k : ℤ) :
    IsProbabilityMeasure ((volume (cube c k))⁻¹ • volume.restrict (cube c k)) := by
  have hdom := cube_isDomain c k
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (hdom.1.measure_pos volume hdom.2.2).ne'
    hdom.2.1.measure_lt_top.ne

/-- `Θ_p` is at most any quantity `∫ ∫ ⨍_{□_{m−2}} F dx dP dπ` whose integrand dominates `𝒜^{p/2}`
for almost every starting point and every regular sample. -/
private theorem ljlowA_theta_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (p : ℝ) (m n : ℤ)
    (π : Measure (Vec d)) (F : Vec d → (ℤ → ShellField d) → ℝ≥0∞)
    (h : ∀ ξ, ∀ ω ∈ OmegaReg d γ, ljlowA_quenchedTheta M hd hγ p m n ξ ω ≤ F ξ ω) :
    ljlowA_theta M hd hγ p m n π ≤ ∫⁻ ξ, ∫⁻ ω, F ξ ω ∂M.P.toMeasure ∂π := by
  obtain ⟨hmeas, hfull, -⟩ := ivbridge_regEvent_properties M hM hc
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M :=
    (mem_ae_iff_prob_eq_one hmeas).2 hfull
  have hγM : M.gamma = γ := hM.1
  refine lintegral_mono fun ξ ↦ lintegral_mono_ae ?_
  filter_upwards [hreg] with ω hω
  refine h ξ ω ?_
  rw [← hγM]
  exact hω

/-- **Step 1 for the increments** (`sections/09:54`): `Θ_p ≤ E_π S^L_p(m,n;ξ)` for `p ≥ 2`. -/
theorem ljlowA_theta_le_lagStructureFn (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) {p : ℝ} (hp : 2 ≤ p)
    (m n : ℤ) (π : Measure (Vec d)) :
    ljlowA_theta M hd hγ p m n π ≤ ∫⁻ ξ, lagStructureFn M hd hγ p m n ξ ∂π := by
  refine ljlowA_theta_le M hd hγ hM hc p m n π _ fun ξ ω hω ↦ ?_
  have : NeZero d := ⟨by omega⟩
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  have hmart := Process.ljmartB_square_martingale hd hγ M m hω ξ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (cube_sub_two_subset 0 m) hmart] with x hx
  have h2 := hx.2.2 (diffusiveTime M n).toNNReal
  have hJ := ljlowA_rpow_lintegral_le
    (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
    (fun w ↦ ENNReal.ofReal (pathIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal w ^ 2)) (q := p / 2) (by linarith)
  rw [h2] at hJ
  refine hJ.trans (le_of_eq (lintegral_congr fun w ↦ ?_))
  rw [← sq_abs, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
    ← Real.rpow_natCast_mul (abs_nonneg _)]
  congr 2
  push_cast
  ring

/-- **Step 1 for the dissipation** (`sections/09:54`): `Θ_p ≤ E_π D^L_p(m,n;ξ)` for `p ≥ 2`. -/
theorem ljlowA_theta_le_lagDissipationFn (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 2 ≤ p) (m n : ℤ) (π : Measure (Vec d)) :
    ljlowA_theta M hd hγ p m n π ≤ ∫⁻ ξ, lagDissipationFn M hd hγ p m n ξ ∂π := by
  refine lintegral_mono fun ξ ↦ lintegral_mono fun ω ↦ ?_
  refine mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
  exact ljlowA_rpow_lintegral_le (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure _
    (by linarith)

/-- Jensen's inequality for `E_π` and the normalized integral (`sections/09:56`):
`(E_π D^L_2(m,n;ξ))^{p/2} ≤ Θ_p` for `p ≥ 2`. -/
theorem ljlowA_rpow_lagDissipationFn_two_le_theta (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 2 ≤ p) (m n : ℤ) (π : Measure (Vec d))
    [IsProbabilityMeasure π] :
    (∫⁻ ξ, lagDissipationFn M hd hγ 2 m n ξ ∂π) ^ (p / 2) ≤ ljlowA_theta M hd hγ p m n π := by
  have hq : (1 : ℝ) ≤ p / 2 := by linarith
  refine (ljlowA_rpow_lintegral_le π _ hq).trans (lintegral_mono fun ξ ↦ ?_)
  refine (ljlowA_rpow_lintegral_le M.P.toMeasure _ hq).trans (lintegral_mono fun ω ↦ ?_)
  have := ljlowA_isProbabilityMeasure_cube (0 : Vec d) (m - 2)
  have h := ljlowA_rpow_lintegral_le
    ((volume (cube (0 : Vec d) (m - 2)))⁻¹ • volume.restrict (cube (0 : Vec d) (m - 2)))
    (ljlowA_meanDissipation M hd hγ m n ξ ω) hq
  rw [lintegral_smul_measure, lintegral_smul_measure] at h
  refine le_trans (le_of_eq ?_) h
  simp only [quenchedLagDissipationFn, startAverage, div_self (two_ne_zero' ℝ), ENNReal.rpow_one]
  rfl

/-- **(e.mp.jensen)** (`sections/09:56`), from (e.A.two) in the form `c_a τ_n σ̄_m ≤ D^L_2(m,n;ξ)`
for `π`-almost every slope, and the height identity: `(c_a/e)^{p/2} 3^{np} e^{pH/2} ≤ Θ_p`. -/
theorem ljlowA_jensen (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ Cht : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ →
      Cht * Real.sqrt γ * |Real.log γ| + 2 * γ * Real.log 3 ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ p : ℝ, 2 ≤ p →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ∀ ca : ℝ, 0 < ca →
      (∀ᵐ ξ ∂π, ENNReal.ofReal (ca * diffusiveTime M n * sigmaBar M m) ≤
        lagDissipationFn M hd hγ 2 m n ξ) →
      ENNReal.ofReal ((ca / Real.exp 1) ^ (p / 2) * (3 : ℝ) ^ ((n : ℝ) * p) *
          Real.exp (p * height M.nu γ cstar m n / 2)) ≤ ljlowA_theta M hd hγ p m n π := by
  obtain ⟨γ₀, C, hγ₀, hH⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  refine ⟨γ₀, C, hγ₀, fun γ hγ hle hsmall M hM hRot n m hnm p hp π _ ca hca hD ↦ ?_⟩
  have hq : (0 : ℝ) ≤ p / 2 := by linarith
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  set H := height M.nu γ cstar m n with hHdef
  have hlog : H - 1 ≤ Real.log (sigmaBar M m / sigmaBar M n) := by
    have := (abs_le.1 (hH γ hγ.1 hle M hM hRot n m hnm)).1
    linarith
  have hratio : Real.exp (H - 1) ≤ sigmaBar M m / sigmaBar M n :=
    (Real.le_log_iff_exp_le (div_pos hσm hσn)).1 hlog
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * n) := by positivity
  have hbase : ca / Real.exp 1 * (3 : ℝ) ^ (2 * n) * Real.exp H ≤
      ca * diffusiveTime M n * sigmaBar M m := by
    have e1 : ca / Real.exp 1 * (3 : ℝ) ^ (2 * n) * Real.exp H =
        ca * (3 : ℝ) ^ (2 * n) * Real.exp (H - 1) := by
      rw [Real.exp_sub]
      ring
    have e2 : ca * diffusiveTime M n * sigmaBar M m =
        ca * (3 : ℝ) ^ (2 * n) * (sigmaBar M m / sigmaBar M n) := by
      unfold diffusiveTime
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hval : (ca / Real.exp 1) ^ (p / 2) * (3 : ℝ) ^ ((n : ℝ) * p) * Real.exp (p * H / 2) =
      (ca / Real.exp 1 * (3 : ℝ) ^ (2 * n) * Real.exp H) ^ (p / 2) := by
    have e3 : ((3 : ℝ) ^ (2 * n)) ^ (p / 2) = (3 : ℝ) ^ ((n : ℝ) * p) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by positivity) h3.le,
      e3, ← Real.exp_mul]
    congr 2
    ring
  rw [hval, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
  refine le_trans (ENNReal.rpow_le_rpow ?_ hq)
    (ljlowA_rpow_lagDissipationFn_two_le_theta M hd hγ hp m n π)
  refine (ENNReal.ofReal_le_ofReal hbase).trans ?_
  refine le_trans (le_of_eq ?_) (lintegral_mono_ae hD)
  rw [lintegral_const, measure_univ, mul_one]

end LagrangianIntermittency.PathMoments
