module

public import AnomalousScaling.Root.Algebra.Expansion
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Probability.Independence.InfinitePi

/-! # Transport of root expansions to independent shell copies

For AZ 07:185, identical shell marginals and joint independence give the
original law. Transport then preserves the norm of the chosen expansion.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra

/-- A shell family with independent coordinates and the original coordinate laws
has the law of the original independent shell family. -/
theorem measurePreserving_shellCopy {Ω Ω' K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Shell : K → Type*} [∀ k, MeasurableSpace (Shell k)] {μ : Measure Ω} {ν : Measure Ω'}
    {original : ∀ k, Ω → Shell k} {copy : ∀ k, Ω' → Shell k}
    (hOriginal : ∀ k, Measurable (original k)) (hCopy : ∀ k, Measurable (copy k))
    (hIndepOriginal : iIndepFun original μ) (hIndepCopy : iIndepFun copy ν)
    (hLaw : ∀ k, ν.map (copy k) = μ.map (original k)) :
    MeasurePreserving (fun ω k => copy k ω) ν (μ.map (fun ω k => original k ω)) where
  measurable := measurable_pi_iff.mpr hCopy
  map_eq := by
    rw [hIndepCopy.map_fun_eq_infinitePi_map hCopy, hIndepOriginal.map_fun_eq_infinitePi_map hOriginal]
    simp only [hLaw]

namespace Expansion

variable {Ω Ω' Atom ι : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [Countable ι]
  {μ : @Measure Ω m} {ν : @Measure Ω' m'} {outside : MeasurableSpace Ω} {outside' : MeasurableSpace Ω'}
  {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
  {countExp' : Ω' → ℝ≥0∞} {error' : Atom × ℕ → Ω' → ℝ≥0∞} {f : Ω' → Ω}

/-- Pull an expansion back along a law-preserving map. The target pure factors
can be expressed using the count and errors common to the original and copied
fields. -/
@[expose] def comap (E : Expansion ι μ outside countExp error Y)
    (hf : @MeasurePreserving Ω' Ω m' m f ν μ) (hout : outside.comap f ≤ outside')
    (hcount : countExp' = countExp ∘ f) (herror : ∀ j, error' j = error j ∘ f) :
    Expansion ι ν outside' countExp' error' (Y ∘ f) where
  coeff i := E.coeff i ∘ f
  measurable_coeff i := ((E.measurable_coeff i).comp (comap_measurable f)).mono hout le_rfl
  index := E.index
  dominates := by
    have hp := @Measure.QuasiMeasurePreserving.ae Ω' Ω m' m ν μ f
      (@MeasurePreserving.quasiMeasurePreserving Ω' Ω m' m ν μ f hf) _ E.dominates
    filter_upwards [hp] with ω hω
    simpa only [PureIndex.eval, hcount, herror, Function.comp_apply] using hω

end Expansion
end AnomalousScaling.Root.Algebra
