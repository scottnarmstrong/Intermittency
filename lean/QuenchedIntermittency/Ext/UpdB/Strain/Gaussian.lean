module

public import QuenchedIntermittency.Ext.UpdB.Strain.Profile
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import Mathlib.Probability.Distributions.Gaussian.Real
import QuenchedIntermittency.Separation.DirField.Rstar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The strain of a centred Gaussian shell

Gaussianity passes from the model's zero shell to the other shells by dilation
and independence. The bounded-domain strains belong to the Gaussian space,
which is closed under the stationary limit in `L²`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open QuenchedIntermittency.Separation
open scoped ENNReal NNReal RealInnerProductSpace

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem qiStrain_gaussian_sequence (M : ABKModel d)
    (hG : IsCentredGaussianProcess qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure) :
    IsCentredGaussianProcess qicm_coord M.P.toMeasure := by
  classical
  let μ := (ShellField.zeroShellLaw M.P).toMeasure
  let P := M.P.toMeasure
  let S := ShellField.triadicScale (d := d) M.gamma
  have hscale (k : ℤ) : P.map (fun ω : ℤ → ShellField d ↦ ω k) = μ.map (S k) :=
    congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  have he (k : ℤ) (x : Vec d) (i j : Fin d) (g : ShellField d) :
      qicm_shellCoord (x, i, j) (S k g) = (3 : ℝ) ^ (M.gamma * k) *
        qicm_shellCoord (((3 : ℝ) ^ k)⁻¹ • x, i, j) g := rfl
  constructor
  · refine ⟨?_⟩
    intro I
    let K := I.image Prod.fst
    let Y (k : K) (ω : ℤ → ShellField d) (t : I) := qicm_shellCoord t.1.2 (ω k)
    have hYm (k : K) : Measurable (fun g : ShellField d ↦ fun t : I ↦ qicm_shellCoord t.1.2 g) :=
      Measurable.of_eval fun t ↦ ShellField.measurable_eval_entry t.1.2.1 t.1.2.2.1 t.1.2.2.2
    have hind : iIndepFun Y P :=
      (M.shellPrefix.independent.precomp Subtype.val_injective).comp _ hYm
    have hsmall (k : K) : HasGaussianLaw (Y k) P := by
      let F (g : ShellField d) (t : I) := qicm_shellCoord t.1.2 g
      have hF : Measurable F := hYm k
      let J : Finset I := Finset.univ
      have hproc := ((hG.1.comp_right fun (t : I) ↦
        (((3 : ℝ) ^ (k : ℤ))⁻¹ • t.1.2.1, t.1.2.2)).smul
          (fun _ ↦ (3 : ℝ) ^ (M.gamma * (k : ℤ)))).hasGaussianLaw J
      let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
        ContinuousLinearMap.pi fun t ↦ ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : J ↦ ℝ) ⟨t, Finset.mem_univ _⟩
      have hFg : HasGaussianLaw (F ∘ S k) μ := by
        convert hproc.map L using 1
        funext g t
        exact he k t.1.2.1 t.1.2.2.1 t.1.2.2.2 g
      refine ⟨(hF.comp (measurable_pi_apply (k : ℤ))).aemeasurable, ?_⟩
      change IsGaussian (P.map (F ∘ fun ω : ℤ → ShellField d ↦ ω k))
      rw [← Measure.map_map hF (measurable_pi_apply (k : ℤ)), hscale,
        Measure.map_map hF (ShellField.measurable_triadicScale _ _)]
      exact hFg.isGaussian_map
    let L : (K → I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ I → ℝ)
          ⟨t.1.1, Finset.mem_image_of_mem Prod.fst t.2⟩)
    exact (hind.hasGaussianLaw hsmall).map L
  · intro t
    let F := qicm_shellCoord t.2
    have hF : Measurable F := ShellField.measurable_eval_entry t.2.1 t.2.2.1 t.2.2.2
    have hm : Measurable (S t.1) := ShellField.measurable_triadicScale _ _
    change (∫ ω, F (ω t.1) ∂P) = 0
    rw [← integral_map (measurable_pi_apply t.1).aemeasurable hF.aestronglyMeasurable,
      hscale, integral_map hm.aemeasurable hF.aestronglyMeasurable]
    simp only [F, he, integral_const_mul]
    rw [show (∫ g, qicm_shellCoord (((3 : ℝ) ^ t.1)⁻¹ • t.2.1, t.2.2) g ∂μ) = 0 from hG.2 _, mul_zero]

/-- For a centred Gaussian zero shell, the axial strain has its Gaussian
law with variance given by the AZ covariance identity. -/
theorem hasLaw_axialStrain_gaussian (M : ABKModel d) (γ cstar : ℝ) (hcstar : 0 < cstar)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (hG : IsCentredGaussianProcess qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure) :
    HasLaw (axialStrain cstar hcstar)
      (gaussianReal 0 (Real.log 3 / (d + 2)).toNNReal) (ShellField.zeroShellLaw M.P).toMeasure := by
  let ρ := (ShellField.zeroShellLaw M.P).toMeasure
  let a := cstar ^ (-(1 / 2 : ℝ))
  let X := axialStrain (d := d) cstar hcstar
  let hX := memLp_axialStrain M γ cstar hcstar hM
  let Z := hX.toLp X
  let V := qicm_gaussianSpace qicm_shellCoord ρ
  have hfull := qiStrain_gaussian_sequence M hG
  choose hY hYv _ using fun n : ℕ ↦ qidirB_mem_gaussianSpace M hM hfull (n : ℤ)
  let Y (n : ℕ) (g : ShellField d) := a * qidirB_X (n : ℤ) g
  let hY' (n : ℕ) : MemLp (Y n) 2 ρ := (hY n).const_mul a
  have hmem (n : ℕ) : (hY' n).toLp (Y n) ∈ V := by
    rw [show (hY' n).toLp (Y n) = a • (hY n).toLp _ from ((hY n).toLp_const_smul a).symm]
    exact Submodule.smul_mem _ _ (hYv n)
  obtain ⟨C, -, htail⟩ := qidirB_stationary_bounds d
  have hbound (n : ℕ) : ‖(hY' n).toLp (Y n) - Z‖ ^ 2 ≤ a ^ 2 * C * ((3 : ℝ) ^ n)⁻¹ ^ d := by
    have hΔ := (hY' n).sub hX
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ g, ⟪hΔ.toLp _ g, hΔ.toLp _ g⟫ ∂ρ =
        ∫ g, (Y n g - X g) ^ 2 ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hΔ.coeFn_toLp] with g hg
      simp only [hg, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, X]
    rw [heq]
    change (∫ g, (Y n g - X g) ^ 2 ∂M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0)) ≤ _
    rw [integral_map (measurable_pi_apply 0).aemeasurable (hΔ.aestronglyMeasurable.pow 2)]
    change (∫ ω, (a * qidirB_X (n : ℤ) (ω 0) - a * oneShellStationary 0 (ω 0) 0 0) ^ 2
      ∂M.P.toMeasure) ≤ _
    simp only [← mul_sub, mul_pow, integral_const_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [zpow_natCast] using
      ((htail M γ cstar hM).2 (n : ℤ)).2) (sq_nonneg _)
  have hz : Tendsto (fun n ↦ (hY' n).toLp (Y n)) atTop (𝓝 Z) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((3 : ℝ) ^ n)⁻¹ ^ d) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_pow (NeZero.ne d)] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))).pow d
    have hlim := hpow.const_mul (a ^ 2 * C)
    rw [mul_zero] at hlim
    have hn : Tendsto (fun n ↦ ‖(hY' n).toLp (Y n) - Z‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hbound hlim
    have hs := (Real.continuous_sqrt.tendsto 0).comp hn
    rw [Real.sqrt_zero] at hs
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact hs.congr fun n ↦ Real.sqrt_sq (norm_nonneg ((hY' n).toLp (Y n) - Z))
  have hZ : Z ∈ V := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hz (.of_forall hmem)
  have hLaw := qicm_hasLaw_of_mem_gaussianSpace hG.1 hG.2 hZ
  have hv : (‖Z‖₊ ^ 2 : ℝ≥0) = (Real.log 3 / (d + 2)).toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity)]
    rw [← integral_axialStrain_sq M γ cstar hcstar hM hRot, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((hX.coeFn_toLp (f := X)).mono fun g hg ↦ by
      change ⟪Z g, Z g⟫ = X g ^ 2
      change Z g = X g at hg
      rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  refine ⟨(measurable_axialStrain cstar hcstar).aemeasurable, ?_⟩
  rw [← hv, ← hLaw.map_eq]
  exact Measure.map_congr hX.coeFn_toLp.symm

end QuenchedIntermittency
