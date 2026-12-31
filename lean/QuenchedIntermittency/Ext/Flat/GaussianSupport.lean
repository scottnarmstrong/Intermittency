module

public import QuenchedIntermittency.Ext.Flat.Quotient
public import QuenchedIntermittency.Gaussian.Density.Approximation
public import QuenchedIntermittency.Flat.Banach.Measurable
public import QuenchedIntermittency.Flat.AN.Gaussian.Sum
import QuenchedIntermittency.Flat.AN.Gaussian.Functional
import QuenchedIntermittency.Flat.AN.Gaussian.Law
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Gaussian.Density.Fields
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import QuenchedIntermittency.Gaussian.Support.Homotopy
import QuenchedIntermittency.Gaussian.Support.SmoothWitness
import IntermittentField.Second.Difference.Weak

/-! # Top Gaussian shell support in the divergence quotient

The radial homotopy turns the approximation of the divergence by Gaussian
support fields into approximation in quotient norm (`07-flat.tex:148–152`).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField TopologicalSpace Filter Topology
open scoped NNReal
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Flat

instance (d : ℕ) : MeasurableSpace (DivergenceQuotient d) := borel _
instance (d : ℕ) : BorelSpace (DivergenceQuotient d) := ⟨rfl⟩
instance (d : ℕ) : SeparableSpace (DivergenceQuotient d) :=
  (divergenceKernel d).isQuotientMap_mkQL.separableSpace

variable {d : ℕ}

private theorem qiflat_divFun_restrictShell (f : ShellField d) (x : qiholder_Dbar d)
    (j : Fin d) : qiflatA_divFun (restrictShell f) j x = sopathDiv f.val.1 x j := by
  rw [Gaussian.sopathDiv_shell_apply]
  rfl

/-- The restriction of a smooth compactly supported skew field belongs to the
closure of the projected shell-zero support. -/
theorem qiflat_mem_quotient_support_of_smooth_compact (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG)
    (Mg : ABKModel d) (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    (hgauss : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    (h : ShellField d) (hh : ContDiff ℝ (⊤ : ℕ∞) h.val.1) (hhc : HasCompactSupport h.val.1) :
    (divergenceKernel d).mkQL (restrictShell h) ∈
      closure ((fun s ↦ (divergenceKernel d).mkQL (restrictShell s)) ''
        (ShellField.zeroShellLaw Mg.P).toMeasure.support) := by
  let : NeZero d := ⟨by omega⟩
  let π := (divergenceKernel d).mkQL
  let μ := (ShellField.zeroShellLaw Mg.P).toMeasure
  let F : ShellField d → DivergenceQuotient d := π ∘ restrictShell
  change F h ∈ closure (F '' μ.support)
  refine (Metric.mem_closure_iff (s := F '' μ.support) (a := F h)).2 ?_
  intro ε hε
  obtain ⟨s, hs, hss, hsc, δ, hδ, hδε, hclose⟩ :=
    gaussianSupport_div_approx_unitCube_lib d hd γ cG hcG Mg hMg hRg hgauss
      h.val.1 hh hhc h.skew_entry (ε / 5) (by positivity)
  let w : Vec d → Vec d := fun y ↦ sopathDiv s.val.1 y - sopathDiv h.val.1 y
  have hsmooth := (Gaussian.sopathDiv_smooth_compact hss hsc).1
  have hhsmooth := (Gaussian.sopathDiv_smooth_compact hh hhc).1
  have hw : ContDiff ℝ 2 w := (hsmooth.sub hhsmooth).of_le (by simp)
  have hwdiv (x : Vec d) (_ : x ∈ Metric.closedBall (0 : Vec d) (1 / 2)) :
      ∑ i, fderiv ℝ (fun y ↦ w y i) x (Pi.single i 1) = 0 := by
    have hc (i : Fin d) :
        fderiv ℝ (fun y ↦ w y i) x (Pi.single i 1) =
          fderiv ℝ (fun y ↦ sopathDiv s.val.1 y i) x (Pi.single i 1) -
          fderiv ℝ (fun y ↦ sopathDiv h.val.1 y i) x (Pi.single i 1) := by
      have hp (f : Vec d → Vec d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
          DifferentiableAt ℝ (fun y ↦ f y i) x :=
        ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).differentiableAt.comp x
          (hf.differentiable (by simp) x))
      change fderiv ℝ ((fun y ↦ sopathDiv s.val.1 y i) - (fun y ↦ sopathDiv h.val.1 y i))
        x (Pi.single i 1) = _
      rw [fderiv_sub (hp _ hsmooth) (hp _ hhsmooth)]
      rfl
    simp only [hc, Finset.sum_sub_distrib,
      sdiff_div_div s.contDiff_two s.skew x, sdiff_div_div h.contDiff_two h.skew x, sub_self]
  obtain ⟨H, _, hH, hHnorm⟩ := Gaussian.exists_radialHomotopyShell d hd w hw hwdiv
  have hnorm := hHnorm δ hδ.le fun k hk x hx ↦ hclose k hk x (by
    rwa [qiflatS1_closure_cube])
  have hdH : qiflatA_div d (restrictShell s - restrictShell h - restrictShell H) = 0 := by
    let D : SkewC2 d →ₗ[ℝ] (Fin d → qiLittleHolder d) := (qiflatA_div d).toLinearMap
    change D (_ - _ - _) = 0
    rw [D.map_sub, D.map_sub]
    funext j
    apply qiflatA_ext
    intro x
    change qiflatA_divFun (restrictShell s) j x - qiflatA_divFun (restrictShell h) j x -
      qiflatA_divFun (restrictShell H) j x = 0
    simp only [qiflat_divFun_restrictShell, hH x x.2, w, Pi.sub_apply, sub_self]
  let P := (divergenceKernel d).mkQ
  have hπ : P (restrictShell s - restrictShell h - restrictShell H) = 0 :=
    (Submodule.Quotient.mk_eq_zero (p := divergenceKernel d)).2 hdH
  have he : F s - F h = π (restrictShell H) := by
    change P (restrictShell s) - P (restrictShell h) = P (restrictShell H)
    rw [P.map_sub, P.map_sub] at hπ
    exact sub_eq_zero.1 hπ
  refine ⟨F s, ⟨s, hs, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, he]
  exact ((Submodule.Quotient.norm_mk_le _ _).trans hnorm).trans_lt
    ((mul_lt_mul_of_pos_left hδε (by norm_num)).trans_eq (by ring))


private theorem qiflat_topShell_centered (Mg : ABKModel d)
    (hg : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    (L : ℕ) :
    let μ := Mg.P.toMeasure.map (topShellSum L)
    IsGaussian μ ∧ (∫ x, x ∂μ) = 0 := by
  intro μ
  let P := Mg.P.toMeasure
  let Y : Fin L → (ℤ → ShellField d) → SkewC2 d := fun n ω ↦ restrictShell (ω (-(n : ℤ)))
  have hm (n : Fin L) : Measurable (Y n) :=
    qibanach_measurable_restrictShell.comp (measurable_pi_apply _)
  have hc (n : Fin L) (ℓ : StrongDual ℝ (SkewC2 d)) :
      QianGCGauss P (fun ω ↦ ℓ (Y n ω)) :=
    qianG_functional_cgauss (measurable_pi_apply (-(n : ℤ)))
      ⟨hg.1.comp_right fun t : Vec d × Fin d × Fin d ↦ (-(n : ℤ), t),
        fun t ↦ hg.2 (-(n : ℤ), t)⟩ ℓ
  have hs : topShellSum L = fun ω ↦ ∑ i, Y i ω := funext (qianG_topShellSum_eq L)
  have : IsProbabilityMeasure μ := inferInstance
  refine qianG_isGaussian_of_cgauss μ fun ℓ ↦ ?_
  change ∃ v : ℝ≥0, (P.map (topShellSum L)).map ℓ = gaussianReal 0 v
  rw [hs]
  exact qianG_sum_cgauss hm (qianG_iIndepFun_shells Mg L) hc ℓ

private theorem qiflat_projected_topShell_centered (Mg : ABKModel d)
    (hg : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    (L : ℕ) :
    let π := (divergenceKernel d).mkQL
    let μ := Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))
    IsGaussian μ ∧ (∫ x, x ∂μ) = 0 := by
  intro π μ
  let μB := Mg.P.toMeasure.map (topShellSum L)
  obtain ⟨hGB, hcenter⟩ := qiflat_topShell_centered Mg hg L
  let : IsGaussian μB := hGB
  have hπm : Measurable π := π.continuous.measurable
  have hμ : μ = μB.map π := (Measure.map_map hπm (qibanach_measurable_topShellSum L)).symm
  change IsGaussian μ ∧ (∫ x, x ∂μ) = 0
  rw [hμ]
  have hGaussian : IsGaussian (μB.map π) := isGaussian_map_of_measurable hπm
  refine ⟨hGaussian, ?_⟩
  have hstrong : AEStronglyMeasurable (fun x : DivergenceQuotient d ↦ x) (μB.map π) :=
    (IsGaussian.integrable_id (μ := μB.map π)).aestronglyMeasurable
  rw [integral_map hπm.aemeasurable hstrong]
  change ∫ x, π x ∂μB = 0
  exact (ContinuousLinearMap.integral_comp_comm (E := SkewC2 d) (Fₗ := DivergenceQuotient d) (𝕜 := ℝ)
    π (IsGaussian.integrable_id (μ := μB))).trans (by
      change π (∫ x, x ∂Mg.P.toMeasure.map (topShellSum L)) = 0
      rw [hcenter]
      exact π.map_zero)

/-- The projected finite Gaussian top-shell sum is centred, and its support contains
the quotient of every smooth compactly supported skew field. -/
theorem qiflat_projected_topShell_gaussian (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG)
    (Mg : ABKModel d) (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    (hg : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    {L : ℕ} (hL : 0 < L) :
    let π := (divergenceKernel d).mkQL
    let μ := Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))
    IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      ∀ h : ShellField d, ContDiff ℝ (⊤ : ℕ∞) h.val.1 → HasCompactSupport h.val.1 →
        π (restrictShell h) ∈ μ.support := by
  intro π μ
  have hcenter := qiflat_projected_topShell_centered Mg hg L
  refine ⟨hcenter.1, hcenter.2, ?_⟩
  let P := Mg.P.toMeasure
  let Y : Fin L → (ℤ → ShellField d) → SkewC2 d := fun n ω ↦ restrictShell (ω (-(n : ℤ)))
  have hm (n : Fin L) : Measurable (Y n) :=
    qibanach_measurable_restrictShell.comp (measurable_pi_apply _)
  let G := fun a : Fin L → SkewC2 d ↦ ∑ i, a i
  have hGc : Continuous G := continuous_finsetSum _ fun i _ ↦ continuous_apply i
  have hs : topShellSum L = fun ω ↦ ∑ i, Y i ω := funext (qianG_topShellSum_eq L)
  have hπm : Measurable π := π.continuous.measurable
  let ρ (i : Fin L) := P.map (Y i)
  have hp (i : Fin L) : IsProbabilityMeasure (ρ i) := inferInstance
  have hsig (i : Fin L) : SigmaFinite (ρ i) := IsFiniteMeasure.toSigmaFinite (ρ i)
  have hz (i : Fin L) : (0 : SkewC2 d) ∈ (ρ i).support := by
    obtain ⟨hGi, hi⟩ := qianG_isGaussian_of_cgauss (ρ i) fun ℓ ↦ by
      rw [show (ρ i).map ℓ = P.map (fun ω ↦ ℓ (Y i ω)) from
        Measure.map_map ℓ.continuous.measurable (hm i)]
      exact qianG_functional_cgauss (measurable_pi_apply (-(i : ℤ)))
        ⟨hg.1.comp_right fun t : Vec d × Fin d × Fin d ↦ (-(i : ℤ), t),
          fun t ↦ hg.2 (-(i : ℤ), t)⟩ ℓ
    exact qianG_zero_mem_support (ρ i) hi
  intro h hh hhc
  let i₀ : Fin L := ⟨0, hL⟩
  let s (t : ShellField d) : Fin L → SkewC2 d := Pi.single i₀ (restrictShell t)
  have hsum (t : ShellField d) : G (s t) = restrictShell t := by simp [G, s]
  have hmap : μ = (Measure.pi ρ).map (fun a ↦ π (G a)) := by
    have hY : Measurable (fun ω i ↦ Y i ω) := Measurable.of_eval hm
    have hind := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)).1
      (qianG_iIndepFun_shells Mg L)
    change μ = (Measure.pi ρ).map (π ∘ G)
    rw [← hind, Measure.map_map (hπm.comp hGc.measurable) hY]
    change P.map (fun ω ↦ π (topShellSum L ω)) = _
    rw [hs]
    rfl
  have H := qiflat_mem_quotient_support_of_smooth_compact hd γ cG hcG Mg hMg hRg hg h hh hhc
  let F : ShellField d → DivergenceQuotient d := π ∘ restrictShell
  let μ₀ := (ShellField.zeroShellLaw Mg.P).toMeasure
  have hsupp : F '' μ₀.support ⊆ μ.support := by
    rintro _ ⟨t, ht, rfl⟩
    have hsi (i : Fin L) : s t i ∈ (ρ i).support := by
      by_cases hi : i = i₀
      · subst i
        have ht' := qianG_support_map qibanach_continuous_restrictShell
          qibanach_measurable_restrictShell ht
        have h0m : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply (0 : ℤ)
        change restrictShell t ∈ ((P.map (fun ω ↦ ω 0)).map restrictShell).support at ht'
        rw [Measure.map_map qibanach_measurable_restrictShell h0m] at ht'
        change restrictShell t ∈ (P.map (fun ω : ℤ → ShellField d ↦ restrictShell (ω 0))).support at ht'
        simpa only [s, Pi.single_eq_same, ρ, Y, i₀, Fin.val_zero, Nat.cast_zero, neg_zero] using ht'
      · simpa only [s, Pi.single_eq_of_ne hi] using hz i
    rw [hmap]
    have := qianG_support_map (π.continuous.comp hGc) (hπm.comp hGc.measurable)
      (qianG_support_pi hsi)
    change π (G (s t)) ∈ ((Measure.pi ρ).map (fun a ↦ π (G a))).support at this
    rwa [hsum] at this
  exact closure_minimal hsupp Measure.isClosed_support H

end QuenchedIntermittency.Flat
