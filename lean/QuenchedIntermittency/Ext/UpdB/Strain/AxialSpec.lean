module

public import QuenchedIntermittency.Ext.UpdB.Strain.Profile
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
import QuenchedIntermittency.Ext.UpdB.Strain.Gaussian
import QuenchedIntermittency.Ext.UpdB.Strain.ShellAdd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The strain profile in Section 11, Step 1(i)

The Gaussian component gives a Gaussian factor of the moment-generating
function. The remainder is independent of it and its moment-generating
function is even by cancellation, so it is at least one.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open QuenchedIntermittency.Separation
open scoped NNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qiStrain_gaussian_component_bound {M : ABKModel d} {γ cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (cG : ℝ) (hcG : 0 < cG)
    (hcomponent : HasGaussianComponent M γ cG) (t : ℝ) :
    let ρ := ShellField.zeroShellLaw M.P
    let hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
    cG / cstar * (t ^ 2 / (2 * (d + 2))) ≤ strainProfile cstar ρ hρ t := by
  obtain ⟨Ω, _, P, hP, j, g, r, hj, hg, hr, hJ, hsum, hind, hGauss, Mg, hG, hMg, hRotg⟩ :=
    hcomponent
  let ρ := ShellField.zeroShellLaw M.P
  let ρG := ShellField.zeroShellLaw Mg.P
  have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
  let f0 (ω : ℤ → ShellField d) := ω 0
  have hf0 : Measurable f0 := measurable_pi_apply 0
  have mpJ : MeasurePreserving j P M.P.toMeasure := ⟨hj, hJ⟩
  have mpG : MeasurePreserving g P Mg.P.toMeasure := ⟨hg, hG.symm⟩
  have mpJ0 : MeasurePreserving (f0 ∘ j) P ρ.toMeasure :=
    (show MeasurePreserving f0 M.P.toMeasure ρ.toMeasure from ⟨hf0, rfl⟩).comp mpJ
  have mpG0 : MeasurePreserving (f0 ∘ g) P ρG.toMeasure :=
    (show MeasurePreserving f0 Mg.P.toMeasure ρG.toMeasure from ⟨hf0, rfl⟩).comp mpG
  have hG0 : IsCentredGaussianProcess qicm_shellCoord ρG.toMeasure := by
    refine ⟨⟨fun I ↦ ?_⟩, fun s ↦ ?_⟩
    · let F : ShellField d → (I → ℝ) := fun j ↦ I.restrict (qicm_shellCoord · j)
      have hF : Measurable F := Measurable.of_eval fun s ↦ ShellField.measurable_eval_entry _ _ _
      refine ⟨hF.aemeasurable, ?_⟩
      change IsGaussian (ρG.toMeasure.map F)
      rw [← mpG0.map_eq, Measure.map_map hF mpG0.measurable]
      have h := hGauss.1.comp_right (fun (s : Vec d × Fin d × Fin d) ↦ ((0 : ℤ), s))
      exact (h.hasGaussianLaw I).isGaussian_map
    · have hmeas : Measurable (qicm_shellCoord s) := ShellField.measurable_eval_entry _ _ _
      rw [← mpG0.map_eq, integral_map mpG0.aemeasurable hmeas.aestronglyMeasurable]
      exact hGauss.2 (0, s)
  let a := Real.sqrt (cG / cstar)
  let Y : Ω → ℝ := fun ω ↦ axialStrain cstar hcstar.1 (j ω 0)
  let G₀ : Ω → ℝ := fun ω ↦ axialStrain cG hcG (g ω 0)
  let G : Ω → ℝ := fun ω ↦ axialStrain cstar hcstar.1 (g ω 0)
  let R : Ω → ℝ := fun ω ↦ axialStrain cstar hcstar.1 (r ω 0)
  let v : ℝ := Real.log 3 / (d + 2)
  have hv : 0 < v := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have ha : a ^ 2 = cG / cstar := Real.sq_sqrt (div_nonneg hcG.le hcstar.1.le)
  have hGfactor : G = fun ω ↦ a * G₀ ω := by
    funext ω
    have e : a * cG ^ (-(1 / 2 : ℝ)) = cstar ^ (-(1 / 2 : ℝ)) := by
      dsimp only [a]
      rw [Real.sqrt_eq_rpow, Real.div_rpow hcG.le hcstar.1.le, Real.rpow_neg hcG.le,
        Real.rpow_neg hcstar.1.le, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀
          (Real.rpow_pos_of_pos hcG _).ne', one_mul]
    change _ = a * (cG ^ (-(1 / 2 : ℝ)) * _)
    rw [← mul_assoc, e]
    rfl
  have hG₀ : HasLaw G₀ (gaussianReal 0 v.toNNReal) P :=
    (hasLaw_axialStrain_gaussian Mg γ cG hcG hMg hRotg hG0).comp
      ⟨mpG0.aemeasurable, mpG0.map_eq⟩
  have hGmgf (s : ℝ) : mgf G P s = Real.exp (v * (a * s) ^ 2 / 2) := by
    rw [hGfactor, mgf_const_mul, mgf_gaussianReal hG₀, Real.coe_toNNReal _ hv.le, zero_mul, zero_add]
  have hGi (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * G ω)) P :=
    mgf_pos_iff.1 (hGmgf s ▸ Real.exp_pos _)
  have hX := measurable_axialStrain (d := d) cstar hcstar.1
  have hYi (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * Y ω)) P :=
    mpJ0.integrable_comp_of_integrable (axialStrain_exp_integrable cstar ρ hρ s)
  have hYmgf (s : ℝ) : Real.logb 3 (mgf Y P s) = strainProfile cstar ρ hρ s := by
    change Real.logb 3 (∫ ω, Real.exp (s * Y ω) ∂P) = _
    unfold strainProfile
    rw [← mpJ0.map_eq, integral_map mpJ0.aemeasurable (hX.const_mul s).exp.aestronglyMeasurable]
    rfl
  have hYeven (s : ℝ) : mgf Y P (-s) = mgf Y P s := by
    apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 3)).injOn
      (mgf_pos (hYi (-s))) (mgf_pos (hYi s))
    rw [hYmgf, hYmgf]
    exact (strainProfile_analytic_properties cstar ρ hρ).2.2.1 s
  have hsum' : Y =ᵐ[P] (G + R) :=
    ae_axialStrain_add_of_coupling hcstar.1 hM hMg mpJ mpG fun ω x ↦ hsum ω 0 x
  have hRmem : Measurable R := hX.comp (hf0.comp hr)
  have hRi (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * R ω)) P := by
    refine ((hYi (2 * s)).add (hGi (-2 * s))).div_const 2 |>.mono'
      (hRmem.const_mul s).exp.aestronglyMeasurable ?_
    filter_upwards [hsum'] with ω h
    change Y ω = G ω + R ω at h
    have e : s * R ω = s * Y ω + -(s * G ω) := by rw [h]; ring
    have e₁ : 2 * s * Y ω = s * Y ω + s * Y ω := by ring
    have e₂ : -2 * s * G ω = -(s * G ω) + -(s * G ω) := by ring
    simp only [Pi.add_apply, e, e₁, e₂, Real.exp_add]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
    nlinarith only [sq_nonneg (Real.exp (s * Y ω) - Real.exp (-(s * G ω)))]
  have hind' : IndepFun G R P := hind.comp (hX.comp hf0) (hX.comp hf0)
  have hmul (s : ℝ) : mgf Y P s = mgf G P s * mgf R P s :=
    (mgf_congr hsum').trans (hind'.mgf_add (hGi s).aestronglyMeasurable (hRi s).aestronglyMeasurable)
  have hrEven : mgf R P (-t) = mgf R P t := by
    apply mul_left_cancel₀ (mgf_pos (hGi t)).ne'
    rw [← hmul t, ← hYeven t, hmul, hGmgf, hGmgf]
    rw [mul_neg, neg_sq]
  have hRge : 1 ≤ mgf R P t := by
    have hneg : Integrable (fun ω ↦ Real.exp (-(t * R ω))) P :=
      by simpa only [neg_mul] using hRi (-t)
    have hcosh : Integrable (fun ω ↦ Real.cosh (t * R ω)) P := by
      simpa only [Real.cosh_eq, Pi.add_apply] using ((hRi t).add hneg).div_const 2
    have h := integral_mono (integrable_const (1 : ℝ)) hcosh (fun ω ↦ Real.one_le_cosh (t * R ω))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.cosh_eq,
      integral_div] at h
    have hsplit : (∫ ω, Real.exp (t * R ω) + Real.exp (-(t * R ω)) ∂P) =
        mgf R P t + mgf R P (-t) :=
      (integral_add (hRi t) hneg).trans (by simp only [mgf, neg_mul])
    rw [hsplit, hrEven] at h
    linarith only [h]
  have hle : mgf G P t ≤ mgf Y P t := by
    rw [hmul]
    exact le_mul_of_one_le_right (mgf_pos (hGi t)).le hRge
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (mgf_pos (hGi t)) hle
  rw [hGmgf, hYmgf, Real.logb, Real.log_exp, mul_pow, ha] at hlog
  have hlog₀ : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change _ ≤ strainProfile cstar ρ hρ t
  convert hlog using 1
  dsimp only [v]
  field_simp

omit [NeZero d] in
/-- Step 1(i) of the proof of Theorem 3.19 (`12-order.tex:12–30`): the strain of one shell. There is
`C` (depending only on `d, c*`) such that for every law as in Definition 2.1: `𝖷` is measurable;
every exponential moment `E e^{λ𝖷}` is finite and positive; `𝖷²` is integrable; `𝖷` and `−𝖷` have
the same law; `E e^{𝖷²/C} ≤ 2` (with integrability); `E𝖷² = log 3/(d+2)`; `Υ'' > 0` (the variance
identity, `12-order.tex:20`); `Υ` is even, smooth and strictly convex;
`Υ(λ) ≥ log₃(1 + log 3·λ²/(2(d+2)))`; with a Gaussian component of strength `c_G`,
`Υ(λ) ≥ (c_G/c*)λ²/(2(d+2))`; and for centred Gaussian `𝐣₀`, `Υ(λ) = λ²/(2(d+2))`. -/
theorem axialStrain_properties (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      let X : ShellField d → ℝ := axialStrain cstar hcstar.1
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let Υ : ℝ → ℝ := strainProfile cstar ρ hρ
      Measurable X ∧
      (∀ t : ℝ, Integrable (fun j ↦ Real.exp (t * X j)) ρ.toMeasure) ∧
      (∀ t : ℝ, 0 < ∫ j, Real.exp (t * X j) ∂ρ.toMeasure) ∧
      Integrable (fun j ↦ X j ^ 2) ρ.toMeasure ∧
      ρ.toMeasure.map X = ρ.toMeasure.map (fun j ↦ -X j) ∧
      Integrable (fun j ↦ Real.exp (X j ^ 2 / C)) ρ.toMeasure ∧
      ∫ j, Real.exp (X j ^ 2 / C) ∂ρ.toMeasure ≤ 2 ∧
      ∫ j, X j ^ 2 ∂ρ.toMeasure = Real.log 3 / (d + 2) ∧
      (∀ t : ℝ, 0 < deriv (deriv Υ) t) ∧
      (∀ t : ℝ, Υ (-t) = Υ t) ∧ ContDiff ℝ (⊤ : ℕ∞) Υ ∧ StrictConvexOn ℝ Set.univ Υ ∧
      (∀ t : ℝ, Real.logb 3 (1 + Real.log 3 / (2 * (d + 2)) * t ^ 2) ≤ Υ t) ∧
      (∀ cG : ℝ, 0 < cG → HasGaussianComponent M γ cG →
        ∀ t : ℝ, cG / cstar * (t ^ 2 / (2 * (d + 2))) ≤ Υ t) ∧
      (IsCentredGaussianProcess qicm_shellCoord ρ.toMeasure →
        ∀ t : ℝ, Υ t = t ^ 2 / (2 * (d + 2))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, htail⟩ := exists_axialStrain_exp_sq_bound d cstar hcstar.1
  refine ⟨C, hC, fun γ _ _ M hM hRot ↦ ?_⟩
  let ρ := ShellField.zeroShellLaw M.P
  have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
  obtain ⟨hSq, hSqBound⟩ := htail M γ hM
  obtain ⟨-, hVar, hEven, hDiff, hConvex, hLower⟩ := strainProfile_analytic_properties cstar ρ hρ
  have hExp := axialStrain_exp_integrable cstar ρ hρ
  refine ⟨measurable_axialStrain cstar hcstar.1, hExp, fun t ↦ mgf_pos (hExp t),
    (memLp_axialStrain M γ cstar hcstar.1 hM).integrable_sq,
    map_axialStrain_neg M γ cstar hcstar.1 hM, hSq, hSqBound,
    integral_axialStrain_sq M γ cstar hcstar.1 hM hRot, hVar, hEven, hDiff, hConvex, hLower,
    qiStrain_gaussian_component_bound hcstar hM hRot, fun hG t ↦ ?_⟩
  have hLaw := hasLaw_axialStrain_gaussian M γ cstar hcstar.1 hM hRot hG
  change Real.logb 3 (mgf (axialStrain cstar hcstar.1) ρ.toMeasure t) = _
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [mgf_gaussianReal hLaw, Real.coe_toNNReal _ (by positivity), zero_mul, zero_add,
    Real.logb, Real.log_exp]
  field_simp

end QuenchedIntermittency
