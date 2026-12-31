module

public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
import QuenchedIntermittency.Flat.AN.Gaussian.Functional
import QuenchedIntermittency.Flat.AN.Gaussian.Scaled
import QuenchedIntermittency.Flat.AN.Gaussian.Sum
import QuenchedIntermittency.Flat.AN.Gaussian.Law
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Analytic.Real.Line
import QuenchedIntermittency.Gauss.Null.Null
import AnomalousScaling.Exports.ShellPolish

/-! # Property (AN) for a centred Gaussian shell (Proposition 3.6(a))

`𝐊_L = Σ_{n<L} 𝐣_{-n}|_{D̄}` is a sum of independent elements of `𝓑`, the `n`-th having the law of the
restriction of the scaled shell `triadicScale γ (-n) 𝐣_0`, centred Gaussian by `qianG_functional_cgauss`.
So the law of `𝐊_L` is a centred Gaussian measure on the separable Banach space `𝓑`
(`qianG_isGaussian_sum`) with `0` in its support, and `qigaussB_null` applies.
Source: `sections/01-statements.tex:176-179`, `sections/07-flat.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3

namespace QuenchedIntermittency

variable {d : ℕ}

theorem qianG_hasPropertyAN_of_gaussian (M : ABKModel d)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦ (ω 0).val.1 t.1 t.2.1 t.2.2)
      M.P.toMeasure) : HasPropertyAN M := by
  intro L hL f hf hf0
  set P := M.P.toMeasure with hP
  let Y : Fin L → (ℤ → ShellField d) → SkewC2 d := fun n ω ↦ restrictShell (ω (-((n : ℕ) : ℤ)))
  have hm (n : Fin L) : Measurable (Y n) :=
    qibanach_measurable_restrictShell.comp (measurable_pi_apply _)
  have hGy (n : Fin L) (ℓ : StrongDual ℝ (SkewC2 d)) : QianGCGauss P (fun ω ↦ ℓ (Y n ω)) := by
    have hSm : Measurable fun ω : ℤ → ShellField d ↦
        ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) (ω 0) :=
      (ShellField.measurable_triadicScale _ _).comp (measurable_pi_apply 0)
    obtain ⟨v, hv⟩ := qianG_functional_cgauss (P := P) hSm (qianG_gaussian_triadicScale hG _ _) ℓ
    refine ⟨v, ?_⟩
    have h1 : Measurable fun x : ShellField d ↦ ℓ (restrictShell x) :=
      ℓ.continuous.measurable.comp qibanach_measurable_restrictShell
    have e1 : P.map (fun ω ↦ ℓ (Y n ω)) =
        (P.map fun ω ↦ ω (-((n : ℕ) : ℤ))).map (fun x : ShellField d ↦ ℓ (restrictShell x)) :=
      (Measure.map_map h1 (measurable_pi_apply (-((n : ℕ) : ℤ)))).symm
    have e2 : (P.map fun ω ↦ ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) (ω 0)).map
        (fun x : ShellField d ↦ ℓ (restrictShell x)) = P.map (fun ω ↦ ℓ (restrictShell
          (ShellField.triadicScale M.gamma (-((n : ℕ) : ℤ)) (ω 0)))) := Measure.map_map h1 hSm
    have e3 : (M.P.toMeasure.map fun ω ↦ ω 0).map (ShellField.triadicScale M.gamma
        (-((n : ℕ) : ℤ))) = M.P.toMeasure.map (fun ω ↦ ShellField.triadicScale M.gamma
          (-((n : ℕ) : ℤ)) (ω 0)) := Measure.map_map (ShellField.measurable_triadicScale _ _)
      (measurable_pi_apply 0)
    rw [← hv, e1, qianG_marginal_law, e3]
    exact e2
  have hS : Measurable fun ω ↦ ∑ n, Y n ω := Finset.measurable_sum _ fun n _ ↦ hm n
  obtain ⟨hGauss, hmean⟩ := qianG_isGaussian_of_cgauss (P.map fun ω ↦ ∑ n, Y n ω)
    (qianG_sum_cgauss hm (qianG_iIndepFun_shells M L) hGy)
  have hnull := Gauss.qigaussB_null (P.map fun ω ↦ ∑ n, Y n ω) hmean f (qianalytic_continuous hf)
    (fun x v ↦ qianalytic_line hf x v) 0 (qianG_zero_mem_support _ hmean) hf0
  have hZ : MeasurableSet {x | f x = 0} :=
    (isClosed_eq (qianalytic_continuous hf) continuous_const).measurableSet
  have e : (fun ω ↦ topShellSum L ω) = fun ω ↦ ∑ n, Y n ω := funext (qianG_topShellSum_eq L)
  have : {ω | f (topShellSum L ω) = 0} = (fun ω ↦ ∑ n, Y n ω) ⁻¹' {x | f x = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, e]
  rw [this, ← Measure.map_apply hS hZ]
  exact hnull

end QuenchedIntermittency
