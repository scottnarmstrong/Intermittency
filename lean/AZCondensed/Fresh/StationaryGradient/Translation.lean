module

public import AZCondensed.Frozen.Defs.IsShellModel
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # Joint measurability and almost-sure equality under shell translations -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

theorem measurable_shell_translate_joint :
    Measurable (fun q : Vec d × ShellField d ↦ ShellField.translate q.1 q.2) := by
  have ht : Continuous (ShellField.translateMap (d := d)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  have h₀ : Continuous (fun q : Vec d × ShellField d ↦
      q.2.1.1.comp (ShellField.translateMap q.1)) :=
    (continuous_subtype_val.comp continuous_snd).fst.compCM (ht.comp continuous_fst)
  have h₁ : Continuous (fun q : Vec d × ShellField d ↦
      q.2.1.2.1.comp (ShellField.translateMap q.1)) :=
    (continuous_subtype_val.comp continuous_snd).snd.fst.compCM (ht.comp continuous_fst)
  have h₂ : Continuous (fun q : Vec d × ShellField d ↦
      q.2.1.2.2.comp (ShellField.translateMap q.1)) :=
    (continuous_subtype_val.comp continuous_snd).snd.snd.compCM (ht.comp continuous_fst)
  apply Continuous.measurable
  change @Continuous _ _ _ (TopologicalSpace.induced (fun j : ShellField d ↦ j.1)
    inferInstance) _
  exact continuous_induced_rng.mpr (h₀.prodMk (h₁.prodMk h₂))

/-- For a stationary shell law, equality at the origin is equivalent to equality
for almost every shell and almost every spatial translate. -/
theorem shell_ae_eq_iff_ae_ae_translate {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (P : ProbabilityMeasure (ℤ → ShellField d)) (hJ1 : ShellLawJ1 d P)
    {f g : ShellField d → E} (hf : Measurable f) (hg : Measurable g) :
    f =ᵐ[(ShellField.zeroShellLaw P).toMeasure] g ↔
      ∀ᵐ j ∂(ShellField.zeroShellLaw P).toMeasure,
        (fun x ↦ f (ShellField.translate x j)) =ᵐ[volume] fun x ↦ g (ShellField.translate x j) := by
  let μ := (ShellField.zeroShellLaw P).toMeasure
  have hm := measurableSet_eq_fun hf hg
  have hx (x : Vec d) : f =ᵐ[μ] g ↔
      ∀ᵐ j ∂μ, f (ShellField.translate x j) = g (ShellField.translate x j) := by
    conv_lhs => rw [← show Measure.map (ShellField.translate x) μ = μ from hJ1.stationary x]
    exact ae_map_iff (ShellField.measurable_translate x).aemeasurable hm
  have hprod := measurableSet_eq_fun (hf.comp measurable_shell_translate_joint)
    (hg.comp measurable_shell_translate_joint)
  constructor
  · intro h
    have hab : ∀ᵐ z ∂(volume : Measure (Vec d)).prod μ,
        f (ShellField.translate z.1 z.2) = g (ShellField.translate z.1 z.2) :=
      (Measure.ae_prod_iff_ae_ae hprod).mpr (Filter.Eventually.of_forall fun x ↦ (hx x).mp h)
    exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μ)
      (ν := volume)).quasiMeasurePreserving.ae hab)
  · intro h
    have hab : ∀ᵐ z ∂μ.prod (volume : Measure (Vec d)),
        f (ShellField.translate z.2 z.1) = g (ShellField.translate z.2 z.1) :=
      (Measure.ae_prod_iff_ae_ae (measurable_swap hprod)).mpr h
    obtain ⟨x, h⟩ := (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume) (ν := μ)).quasiMeasurePreserving.ae hab)).exists
    exact (hx x).mpr h

end AZCondensed
