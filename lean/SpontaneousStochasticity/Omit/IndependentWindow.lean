module

public import SpontaneousStochasticity.Grad.Realization
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import SpontaneousStochasticity.Shell.Actions

/-! # Integrating an independent slope and stationary basis product -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory Grad

private theorem omission_shift_integral {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ℝ} (hf : AEStronglyMeasurable f P.toMeasure) (x : Vec d) :
    (∫ ω, shellRealization f ω x ∂P.toMeasure) = ∫ ω, f ω ∂P.toMeasure := by
  let T := ShellField.translateSequence x
  have hT := Shell.measurePreserving_translate hP x
  have hm : AEStronglyMeasurable f (Measure.map T P.toMeasure) := hT.map_eq.symm ▸ hf
  have h := integral_map hT.measurable.aemeasurable hm
  rw [hT.map_eq] at h
  exact h.symm

/-- Independence at each spatial point permits Fubini for the product.
The weight may be any bounded measurable test, including the expansion
weight of average one-half. -/
theorem omission_integrate_independent_stationary_window {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    {a b : ShellSequence d → ℝ} (ha : Integrable a P.toMeasure) (hb : Integrable b P.toMeasure)
    (hind : ∀ x : Vec d, IndepFun a (fun ω => shellRealization b ω x) P.toMeasure)
    (χ : Vec d → ℝ) (hχ : Measurable χ) {C : ℝ} (hc : ∀ x, ‖χ x‖ ≤ C) :
    let f := fun ω x => χ x * (a ω * shellRealization b ω x)
    Integrable (Function.uncurry f) (P.toMeasure.prod η) ∧
      (∫ ω, ∫ x, f ω x ∂η ∂P.toMeasure) =
        (∫ x, χ x ∂η) * (∫ ω, a ω ∂P.toMeasure) * (∫ ω, b ω ∂P.toMeasure) := by
  intro f
  let μ := P.toMeasure
  have hBx (x : Vec d) : Integrable (fun ω => shellRealization b ω x) μ :=
    (Shell.measurePreserving_translate hP x).integrable_comp_of_integrable hb
  let g := fun t : ShellSequence d × Vec d => a t.1 * shellRealization b t.1 t.2
  have hB := memLp_shellRealization (memLp_one_iff_integrable.mpr hb) hP η
  have hg : AEStronglyMeasurable g (μ.prod η) :=
    (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_fst (ν := η)).quasiMeasurePreserving).mul
      hB.aestronglyMeasurable
  have hnorm (x : Vec d) : (∫ ω, ‖g (ω, x)‖ ∂μ) =
      (∫ ω, ‖a ω‖ ∂μ) * ∫ ω, ‖b ω‖ ∂μ := by
    have H := (hind x).comp measurable_norm measurable_norm
    change (∫ ω, ‖a ω * shellRealization b ω x‖ ∂μ) = _
    simp only [norm_mul]
    have h := H.integral_fun_mul_eq_mul_integral ha.norm.aestronglyMeasurable (hBx x).norm.aestronglyMeasurable
    simp only [Function.comp_apply] at h
    rw [h]
    rw [show (∫ ω, ‖shellRealization b ω x‖ ∂μ) = ∫ ω, ‖b ω‖ ∂μ from
      omission_shift_integral hP hb.norm.aestronglyMeasurable x]
  have hig : Integrable g (μ.prod η) := (integrable_prod_iff' hg).mpr
    ⟨ae_of_all _ fun x => (hind x).integrable_mul ha (hBx x), by simp_rw [hnorm]; exact integrable_const _⟩
  have hf : Integrable (Function.uncurry f) (μ.prod η) :=
    hig.bdd_mul (hχ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun t => hc t.2)
  refine ⟨hf, ?_⟩
  have he (x : Vec d) : (∫ ω, f ω x ∂μ) =
      χ x * ((∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ)) := by
    change (∫ ω, χ x * (a ω * shellRealization b ω x) ∂μ) = _
    rw [integral_const_mul,
      (hind x).integral_fun_mul_eq_mul_integral ha.aestronglyMeasurable (hBx x).aestronglyMeasurable,
      omission_shift_integral hP hb.aestronglyMeasurable x]
  calc
    _ = ∫ x, ∫ ω, f ω x ∂μ ∂η := (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)
    _ = _ := by simp_rw [he, integral_mul_const]; ring

end SpontaneousStochasticity.Omit
