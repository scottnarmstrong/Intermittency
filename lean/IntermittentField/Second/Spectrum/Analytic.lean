module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Real analyticity of the Fourier transform of a compactly supported continuous function

`p ↦ ∫ cos(p·z) κ(z) dz` is `Re Λ(exp(L p))`, with `L p = i p·` valued in the Banach algebra
`C(supp κ, ℂ)` and `Λ` the integral against `κ`, so it is real analytic on all of `ℝ^d`.
-/

public section

open MeasureTheory Complex

namespace IntermittentField

variable {d : ℕ}

/-- The cosine transform of a continuous compactly supported function is real analytic. -/
theorem sospec_analytic_fourier {κ : (Fin d → ℝ) → ℝ} (hκ : Continuous κ)
    (hs : HasCompactSupport κ) :
    AnalyticOnNhd ℝ (fun p : Fin d → ℝ ↦ ∫ z, Real.cos (p ⬝ᵥ z) * κ z) Set.univ := by
  set S : Set (Fin d → ℝ) := tsupport κ with hS
  have hSc : IsCompact S := hs
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  set ν : Measure S := volume.comap (Subtype.val : S → Fin d → ℝ) with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, comap_subtype_coe_apply hSc.measurableSet, Set.image_univ, Subtype.range_coe]
    exact hSc.measure_lt_top⟩
  have hκS : Continuous fun z : S ↦ κ z := hκ.comp continuous_subtype_val
  have hint : ∀ f : C(S, ℂ), Integrable (fun z : S ↦ (f z).re * κ z) ν := fun f ↦
    ((Complex.continuous_re.comp f.continuous).mul hκS).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Λ₀ : C(S, ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ z, (f z).re * κ z ∂ν
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply, Complex.add_re, add_mul]
        exact integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, Complex.smul_re, smul_eq_mul, RingHom.id_apply,
          mul_assoc]
        exact integral_const_mul _ _ }
  let Λ : C(S, ℂ) →L[ℝ] ℝ := Λ₀.mkContinuous (∫ z : S, ‖κ z‖ ∂ν) fun f ↦ by
    have hκi : Integrable (fun z : S ↦ ‖κ z‖) ν :=
      (hκS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
    rw [mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hκi.const_mul _) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm z)
  let L₀ : (Fin d → ℝ) →ₗ[ℝ] C(S, ℂ) :=
    { toFun := fun p ↦ ⟨fun z ↦ ((p ⬝ᵥ z.1 : ℝ) : ℂ) * I, by
        have : Continuous fun z : S ↦ p ⬝ᵥ z.1 :=
          continuous_const.dotProduct continuous_subtype_val
        exact (Complex.continuous_ofReal.comp this).mul continuous_const⟩
      map_add' := fun p q ↦ by
        ext z
        simp [add_dotProduct, add_mul]
      map_smul' := fun c p ↦ by
        ext z
        simp [smul_dotProduct, mul_assoc] }
  let L : (Fin d → ℝ) →L[ℝ] C(S, ℂ) := L₀.toContinuousLinearMap
  have heq : (fun p : Fin d → ℝ ↦ ∫ z, Real.cos (p ⬝ᵥ z) * κ z) =
      fun p ↦ Λ (NormedSpace.exp (L p)) := by
    funext p
    have hexp : ∀ z : S, (NormedSpace.exp (L p) : C(S, ℂ)) z =
        cexp (((p ⬝ᵥ z.1 : ℝ) : ℂ) * I) := by
      intro z
      have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
        (continuous_eval_const z) (L p)
      rw [Complex.exp_eq_exp_ℂ]
      exact h
    change _ = ∫ z, ((NormedSpace.exp (L p) : C(S, ℂ)) z).re * κ z ∂ν
    simp only [hexp, Complex.exp_ofReal_mul_I_re]
    rw [hν, integral_subtype_comap hSc.measurableSet (fun z ↦ Real.cos (p ⬝ᵥ z) * κ z),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [heq]
  intro p _
  exact (Λ.analyticAt _).comp ((NormedSpace.exp_analytic _).comp (L.analyticAt p))

end IntermittentField
