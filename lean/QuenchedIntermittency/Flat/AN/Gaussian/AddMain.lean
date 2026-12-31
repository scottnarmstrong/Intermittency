module

public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import Mathlib.MeasureTheory.Measure.Support
import QuenchedIntermittency.Flat.AN.Gaussian.Add
import QuenchedIntermittency.Flat.AN.Gaussian.Convolve
import QuenchedIntermittency.Flat.AN.Gaussian.Couple
import QuenchedIntermittency.Flat.AN.Gaussian.Functional
import QuenchedIntermittency.Flat.AN.Gaussian.Law
import QuenchedIntermittency.Flat.AN.Gaussian.Scaled
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Banach.Measurable
import AnomalousScaling.Exports.ShellPolish

/-! # Property (AN) for a Gaussian shell plus an independent summand (Proposition 3.6(b))

`𝐊_L` has the law of `𝐆 + 𝐑`, where `𝐆 = Σ_n ρ_n 𝐠^{(n)}` and `𝐑 = Σ_n ρ_n 𝐫^{(n)}` are built from
independent copies of the coupling `(𝐠_0, 𝐫_0)`; they are independent (`qianG_pi_sum_law`), `𝐆` is a
centred Gaussian element of `𝓑`, and `-𝐑` lies a.s. in the support of `𝐆` (the supports of the
shell laws are symmetric and the continuous maps `ρ_n` carry supports into supports).
Then `qianG_prod_null` applies.
Source: `sections/01-statements.tex:176-178,180`, `sections/07-flat.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open scoped NNReal

namespace QuenchedIntermittency

variable {d : ℕ}

theorem qianG_hasPropertyAN_of_gaussian_add (M : ABKModel d) (Ω' : Type) [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] (j g r : Ω' → ShellField d) (hj : Measurable j)
    (hg : Measurable g) (hr : Measurable r)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hsum : ∀ ω' x, (j ω').val.1 x = (g ω').val.1 x + (r ω').val.1 x)
    (hindep : IndepFun g r P')
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P')
    (hsupp : (P'.map r).support ⊆ (P'.map g).support) : HasPropertyAN M := by
  intro L hL f hf hf0
  let Ψ : Fin L → ShellField d → SkewC2 d := fun n s ↦
    restrictShell (ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) s)
  have hΨc (n : Fin L) : Continuous (Ψ n) :=
    qibanach_continuous_restrictShell.comp (ShellField.continuous_triadicScale _ _)
  have hΨ (n : Fin L) : Measurable (Ψ n) := (hΨc n).measurable
  let α : Fin L → Measure (SkewC2 d) := fun n ↦ (P'.map g).map (Ψ n)
  let β : Fin L → Measure (SkewC2 d) := fun n ↦ (P'.map r).map (Ψ n)
  have hαp (n : Fin L) : IsProbabilityMeasure (α n) := by
    have : IsProbabilityMeasure (P'.map g) := inferInstance
    exact inferInstance
  have hβp (n : Fin L) : IsProbabilityMeasure (β n) := by
    have : IsProbabilityMeasure (P'.map r) := inferInstance
    exact inferInstance
  have hα (n : Fin L) (ℓ : StrongDual ℝ (SkewC2 d)) : ∃ v : ℝ≥0, (α n).map ℓ = gaussianReal 0 v := by
    obtain ⟨v, hv⟩ := qianG_functional_cgauss (P := P')
      (Y := fun ω' ↦ ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) (g ω'))
      ((ShellField.measurable_triadicScale _ _).comp hg) (qianG_gaussian_triadicScale hG _ _) ℓ
    refine ⟨v, ?_⟩
    rw [← hv]
    show ((P'.map g).map (Ψ n)).map ℓ = _
    rw [Measure.map_map (hΨ n) hg, Measure.map_map ℓ.continuous.measurable ((hΨ n).comp hg)]
    rfl
  have hβ (n : Fin L) : ∀ᵐ y ∂(β n), y ∈ (α n).support := by
    refine (ae_map_iff (hΨ n).aemeasurable (Measure.isClosed_support).measurableSet).2 ?_
    filter_upwards [Measure.support_mem_ae (μ := P'.map r)] with s hs
    exact qianG_support_map (hΨc n) (hΨ n) (hsupp hs)
  have hcore := qianG_prod_null α β hα hβ hf hf0
  have hsig : ∀ n, SigmaFinite (α n) := fun n ↦ IsFiniteMeasure.toSigmaFinite (α n)
  have hsig' : ∀ n, SigmaFinite (β n) := fun n ↦ IsFiniteMeasure.toSigmaFinite (β n)
  have hrs : Measurable (restrictShell : ShellField d → SkewC2 d) :=
    qibanach_measurable_restrictShell
  have hadd : Measurable fun p : SkewC2 d × SkewC2 d ↦ p.1 + p.2 := measurable_add
  have hsumM : Measurable fun a : Fin L → SkewC2 d ↦ ∑ n, a n :=
    Finset.measurable_sum _ fun n _ ↦ measurable_pi_apply n
  -- the law of the `n`-th summand
  have hμn (n : Fin L) : M.P.toMeasure.map (fun ω ↦ restrictShell (ω (-((n : ℕ) : ℤ)))) =
      ((α n).prod (β n)).map (fun p ↦ p.1 + p.2) := by
    have hS : Measurable (ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) :
        ShellField d → ShellField d) := ShellField.measurable_triadicScale _ _
    have e1 : M.P.toMeasure.map (fun ω ↦ restrictShell (ω (-((n : ℕ) : ℤ)))) =
        P'.map (fun ω' ↦ Ψ n (j ω')) := by
      calc M.P.toMeasure.map (fun ω ↦ restrictShell (ω (-((n : ℕ) : ℤ))))
          = (M.P.toMeasure.map (fun ω ↦ ω (-((n : ℕ) : ℤ)))).map restrictShell :=
            (Measure.map_map hrs (measurable_pi_apply (-((n : ℕ) : ℤ)))).symm
        _ = ((P'.map j).map (ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)))).map
            restrictShell := by rw [qianG_marginal_law, hlaw]
        _ = P'.map (fun ω' ↦ Ψ n (j ω')) := by
            rw [Measure.map_map hS hj, Measure.map_map hrs (hS.comp hj)]; rfl
    have hI : IndepFun (fun ω' ↦ Ψ n (g ω')) (fun ω' ↦ Ψ n (r ω')) P' :=
      hindep.comp (hΨ n) (hΨ n)
    have hαe : α n = P'.map (fun ω' ↦ Ψ n (g ω')) := Measure.map_map (hΨ n) hg
    have hβe : β n = P'.map (fun ω' ↦ Ψ n (r ω')) := Measure.map_map (hΨ n) hr
    have e2 : P'.map (fun ω' ↦ (Ψ n (g ω'), Ψ n (r ω'))) = (α n).prod (β n) := by
      rw [hαe, hβe]
      exact (indepFun_iff_map_prod_eq_prod_map_map'
        (show AEMeasurable (fun ω' ↦ Ψ n (g ω')) P' from ((hΨ n).comp hg).aemeasurable)
        (show AEMeasurable (fun ω' ↦ Ψ n (r ω')) P' from ((hΨ n).comp hr).aemeasurable)
        (by rw [← hαe]; exact hsig n) (by rw [← hβe]; exact hsig' n)).1 hI
    have hpair : Measurable fun ω' ↦ (Ψ n (g ω'), Ψ n (r ω')) :=
      ((hΨ n).comp hg).prodMk ((hΨ n).comp hr)
    rw [e1, ← e2, Measure.map_map hadd hpair]
    congr 1
    funext ω'
    exact qianG_restrictShell_triadicScale_add _ _ _ _ _ (hsum ω')
  have hlaw' := qianG_pi_sum_law α β (fun n ↦ M.P.toMeasure.map
    (fun ω ↦ restrictShell (ω (-((n : ℕ) : ℤ))))) hμn
  have hYm : ∀ n : Fin L, AEMeasurable
      (fun ω : ℤ → ShellField d ↦ restrictShell (ω (-((n : ℕ) : ℤ)))) M.P.toMeasure :=
    fun n ↦ (hrs.comp (measurable_pi_apply (-((n : ℕ) : ℤ)))).aemeasurable
  have hpi : M.P.toMeasure.map (fun ω (n : Fin L) ↦ restrictShell (ω (-((n : ℕ) : ℤ)))) =
      Measure.pi (fun n : Fin L ↦ M.P.toMeasure.map
        (fun ω ↦ restrictShell (ω (-((n : ℕ) : ℤ))))) :=
    (iIndepFun_iff_map_fun_eq_pi_map hYm).1 (qianG_iIndepFun_shells M L)
  have hZ : MeasurableSet {x : SkewC2 d | f x = 0} :=
    (isClosed_eq (qianalytic_continuous hf) continuous_const).measurableSet
  have hmap : M.P.toMeasure.map (topShellSum L) = (((Measure.pi α).map fun a ↦ ∑ n, a n).prod
      ((Measure.pi β).map fun b ↦ ∑ n, b n)).map (fun p ↦ p.1 + p.2) := by
    have hYv : Measurable fun (ω : ℤ → ShellField d) (n : Fin L) ↦
        restrictShell (ω (-((n : ℕ) : ℤ))) :=
      Measurable.of_eval fun n ↦ hrs.comp (measurable_pi_apply (-((n : ℕ) : ℤ)))
    have e4 := Measure.map_map hsumM hYv (μ := M.P.toMeasure)
    rw [← hlaw', ← hpi]
    refine Eq.trans ?_ e4.symm
    congr 1
    funext ω
    exact qianG_topShellSum_eq L ω
  rw [show {ω | f (topShellSum L ω) = 0} = topShellSum L ⁻¹' {x | f x = 0} from rfl,
    ← Measure.map_apply (qibanach_measurable_topShellSum L) hZ, hmap,
    Measure.map_apply hadd hZ]
  exact hcore

end QuenchedIntermittency
