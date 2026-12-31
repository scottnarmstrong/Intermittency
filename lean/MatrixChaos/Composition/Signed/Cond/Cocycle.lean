module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Frozen.ae_compFlow_comp
import MatrixChaos.Frozen.ae_det_jacobian_compFlow
import MatrixChaos.Frozen.funPairing_compE_eq_neg_integral
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The pairing `⟨Φ, M_t⟩` through the cocycle

`sections/07-pf-composition.tex:28`: from `φ_{0,t} = φ_{s,t} ∘ φ_{0,s}`, `det Dφ_{0,s} = 1` and the
substitution `x = φ_{0,s}(y)` in (e.comp.ibp), `⟨Φ, M_t⟩ = -∫ (div Φ)(φ_{s,t}(y)) · Y_s(y) dy`.
-/

public section

open MeasureTheory Matrix Set Function
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The substitution `x = f(y)` for a `C¹` bijection with Jacobian determinant one. -/
theorem integral_comp_of_det_eq_one {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hbij : Bijective f)
    (hdet : ∀ x, (jacobian (fun y => (f y : Fin d → ℝ)) x).det = 1)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ x, F (f x) = ∫ y, F y := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (s := univ) MeasurableSet.univ (f := f) (f' := fun x => fderiv ℝ f x)
    (fun x _ => ((hf.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    hbij.injective.injOn F
  rw [image_univ, hbij.surjective.range_eq, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →L[ℝ] _).det = 1 := by
    have := hdet x
    rw [jacobian_eq_toMatrix_fderiv, LinearMap.det_toMatrix] at this
    exact this
  simp [hd]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Almost surely, for all `s ≤ t` and `Φ`, `⟨Φ, M_t⟩ = -∫ Y_s(y) · (div Φ)(φ_{s,t}(y)) dy`. -/
theorem ae_funPairing_compE_eq_neg_integral (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      funPairing (testMatrix Φ) (compE φ 0 t ω) =
        -∫ y, ∑ j, compInvFlow φ 0 s ω y j *
          (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace := by
  filter_upwards [(funPairing_compE_eq_neg_integral hd hQ hW hγ hφ).mono fun _ h => h.1,
    ae_compFlow_comp hd hQ hW continuous_const hφ,
    ae_det_jacobian_compFlow hd hQ hW continuous_const hφ] with ω h1 h2 h3 s t hst
  rw [h1 t Φ]
  congr 1
  obtain ⟨hf, hb, -⟩ := hφ.diffeo 0 s zero_le ω
  rw [← integral_comp_of_det_eq_one hf hb (h3 0 s zero_le) fun w => ∑ j, compInvFlow φ 0 s ω w j *
    (jacobian (fun z i => Φ i j z) (φ s t ω w)).trace]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have hY : compInvFlow φ 0 s ω (φ 0 s ω x) = x := Function.leftInverse_invFun hb.1 x
  rw [hY, h2 0 s t zero_le hst]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end MatrixChaos
