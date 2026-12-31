module

public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel

import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution

/-! # Monotonicity of the `L^p` norms of the quenched maximal increment (`sections/09-path.tex:168`)

For fixed `m, n, ξ, ω`, `(3^{-np} S^{L,*}_p(m,n;ξ,ω))^{1/p}` is the `L^p` norm of `3^{-n} 𝖬*_{τ_n}` for
the probability measure under which `x` is uniform in `□_{m-2}` and the path has the law `ℙ^x_ω`;
hence it is nondecreasing in `p`. Here as `S^{L,*}_p ≤ (S^{L,*}_q)^{p/q}` for `p ≤ q`, by Jensen
twice (path, then starting point). -/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling Homogenization
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- Jensen for a concave power on `ℝ≥0∞`: `∫ g^s ≤ (∫ g)^s` for a probability measure, `0 < s ≤ 1`. -/
theorem ljquen_lintegral_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) : ∫⁻ a, g a ^ s ∂μ ≤ (∫⁻ a, g a ∂μ) ^ s := by
  rcases hs1.eq_or_lt with rfl | hs
  · simp
  have hc : (1 / s).HolderConjugate (1 / (1 - s)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hs0).2 hs, ?_⟩
    field_simp
    ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f := fun a ↦ g a ^ s) (g := fun _ ↦ 1)
    (hg.pow_const s) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, one_div, inv_inv, ENNReal.one_rpow, lintegral_const,
    measure_univ] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun a ↦ ?_
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs0.ne', ENNReal.rpow_one]

/-- Jensen for `startAverage`: `⨍ 𝔼^x[F^p] ≤ (⨍ 𝔼^x[F^q])^{p/q}` for `0 < p ≤ q`. -/
theorem ljquen_startAverage_rpow_le (L : Vec d → PathLaw d) {S : Set (Vec d)}
    (h0 : 0 < volume S) (h1 : volume S < ⊤) {F : ContinuousPath (Vec d) → ℝ≥0∞} (hF : Measurable F)
    {q : ℝ} (hφ : Measurable fun x ↦ ∫⁻ w, F w ^ q ∂(L x).toMeasure) {p : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) :
    startAverage L S (fun w ↦ F w ^ p) ≤ startAverage L S (fun w ↦ F w ^ q) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hs0 : 0 < p / q := div_pos hp hq
  have hs1 : p / q ≤ 1 := (div_le_one hq).2 hpq
  have : IsProbabilityMeasure ((volume S)⁻¹ • volume.restrict S) :=
    ⟨by simp [ENNReal.inv_mul_cancel h0.ne' h1.ne]⟩
  have key : ∀ r : ℝ, startAverage L S (fun w ↦ F w ^ r) =
      ∫⁻ x, ∫⁻ w, F w ^ r ∂(L x).toMeasure ∂((volume S)⁻¹ • volume.restrict S) := by
    intro r
    rw [startAverage, lintegral_smul_measure, smul_eq_mul]
  rw [key, key]
  refine (lintegral_mono fun x ↦ ?_).trans (ljquen_lintegral_rpow_le _ hφ.aemeasurable hs0 hs1)
  have := ljquen_lintegral_rpow_le (L x).toMeasure (g := fun w ↦ F w ^ q)
    ((hF.pow_const q).aemeasurable) hs0 hs1
  simp only [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne'] at this
  exact this

/-- Measurability setup for the `ω`-fixed path maximum: `𝖬*_{τ_n}` is Borel on path space and
`x ↦ 𝔼^x_ω (𝖬*_{τ_n})^r` is Borel, for the solution `u(·; ξ, ω)`. -/
theorem ljquen_measurable_pathMaxIncrement_solution (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (r : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    Measurable (pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal) ∧
    Measurable fun x : Vec d ↦ ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal w ^ r ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  have hcont : Continuous (continuousSolution M m ξ ω) :=
    (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  have hu : Measurable fun q : Unit × Vec d ↦ continuousSolution M m ξ ω q.2 :=
    hcont.measurable.comp measurable_snd
  have h := Paths.measurable_pathMaxIncrement (cube_isDomain (0 : Vec d) m).1
    (u := fun _ : Unit ↦ continuousSolution M m ξ ω) hu (fun _ ↦ hcont) (diffusiveTime M n).toNNReal
  have hφ := (Paths.measurable_lintegral_pathMaxIncrement M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
      (diffusiveTime M n).toNNReal r).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable fun x : Vec d ↦ (ω, ξ, x))
  refine ⟨?_, hφ⟩
  convert h.comp (measurable_prodMk_left (x := ())) using 1
  rfl

/-- `S^{L,*}_p(m,n;ξ,ω) ≤ (S^{L,*}_q(m,n;ξ,ω))^{p/q}` for `0 < p ≤ q`. -/
theorem ljquen_quenched_le_rpow (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    quenchedLagMaxStructureFn M hd hγ p m n ξ ω ≤
      quenchedLagMaxStructureFn M hd hγ q m n ξ ω ^ (p / q) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hFm, hφ⟩ := ljquen_measurable_pathMaxIncrement_solution M hM hc hd hγ m n ξ ω q
  exact ljquen_startAverage_rpow_le (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω)
    (S := cube 0 (m - 2)) (volume_cube_pos _ _) (volume_cube_lt_top _ _) hFm hφ hp hpq

/-- The same with the weight `3^{-np}`: `3^{-np} S_p ≤ (3^{-nq} S_q)^{p/q}`. -/
theorem ljquen_scaled_le_rpow (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (m n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * quenchedLagMaxStructureFn M hd hγ p m n ξ ω ≤
      (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) *
        quenchedLagMaxStructureFn M hd hγ q m n ξ ω) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp hq).le,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num),
    show -(n : ℝ) * q * (p / q) = -(n : ℝ) * p by field_simp]
  exact mul_le_mul_right (ljquen_quenched_le_rpow M hM hc hd hγ hp hpq m n ξ ω) _

end LagrangianIntermittency.PathMoments
