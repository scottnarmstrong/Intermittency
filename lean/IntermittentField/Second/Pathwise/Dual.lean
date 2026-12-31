module

public import IntermittentField.Second.Frac.Field
import IntermittentField.Second.Pathwise.Tools
import IntermittentField.Inviscid.Negative.Cells

/-!
# The dual functional `Φ ↦ ∫ 𝟙_D f · Φ e`

Additivity in `f ∈ L²(D)`, invariance under a.e. changes of `f` in `D`, and the `L²` bound in the form
`≤ ofReal ‖f‖_{L²(D)}` (`sections/10-second.tex:11`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal Matrix

variable {d : ℕ}

/-- The functional of `sobolevNegNorm` attached to `f` and `e`. -/
@[expose] noncomputable def sopathFunctional (f : Vec d → Vec d) (e : Vec d) :
    (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) →
      ℝ :=
  fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
    (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)

/-- The integrand of the functional is integrable for `f ∈ L²(D)`. -/
theorem sopath_functional_integrable {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0))) (e : Vec d)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) := by
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, ∑ j, Φ i j x *
      Matrix.vecMulVec ((cube (0 : Vec d) 0).indicator f (WithLp.ofLp x)) e i j) := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hφ : MemLp (⇑(Φ i j)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (Φ i j).continuous.memLp_of_hasCompactSupport (Φ i j).hasCompactSupport
    exact hφ.integrable_mul (sofrac_field_memLp hf e i j)
  refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, testMatrix, Matrix.of_apply, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of the functional in `f ∈ L²(D)`. -/
theorem sopath_functional_add {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) 0))) (e : Vec d) :
    sopathFunctional (fun y ↦ f y + g y) e = sopathFunctional f e + sopathFunctional g e := by
  funext Φ
  simp only [sopathFunctional, Pi.add_apply]
  rw [← integral_add (sopath_functional_integrable hf e Φ) (sopath_functional_integrable hg e Φ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;>
    simp [hx, add_dotProduct]

/-- The functional only depends on `f` up to null sets of `D`. -/
theorem sopath_functional_congr {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict (cube (0 : Vec d) 0)] g) (e : Vec d) :
    sopathFunctional f e = sopathFunctional g e := by
  funext Φ
  simp only [sopathFunctional]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ cube (0 : Vec d) 0 → f y = g y :=
    (ae_restrict_iff' ivneg_measurableSet_cube).1 h
  have h2 := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx
  by_cases hm : WithLp.ofLp x ∈ cube (0 : Vec d) 0
  · simp [Set.indicator_of_mem hm, hx hm]
  · simp [Set.indicator_of_notMem hm]

/-- `L²(D) ⊂ (H^{1/4}(D))^*`: `‖𝟙_D f‖ ≤ ofReal ‖f‖_{L²(D)}`. -/
theorem sopath_negNorm_le {f : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
    {e : Vec d} (he : e ⬝ᵥ e = 1) :
    sobolevNegNorm (1 / 4) (sopathFunctional f e) ≤
      ENNReal.ofReal (Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (f x))) := by
  refine (sofrac_le_L2 hf he).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (sopath_integrable_normSq hf)
    (Filter.Eventually.of_forall fun x ↦ vecNormSq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ vecNormSq_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow]

end IntermittentField
