module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Driver.Drift

/-! # The two drift identities for the negated reversed noise

`V = -revNoise W t` has increments `V_{v'} - V_v = -(W_{t-v} - W_{t-v'})`, and the two second-order
drift identities of `Driver/Drift.lean` are even in the increment
(`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The drift identities for `V = -revNoise W t`. -/
theorem jacHalf_drift (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {t u u' : ℝ≥0}
    (huu' : u ≤ u') (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    ((∀ m, Integrable (fun ω => (-revNoise W t u' ω x - -revNoise W t u ω x) m *
        fderiv ℝ (fderiv ℝ (fun y => (-revNoise W t u' ω y - -revNoise W t u ω y) b)) x
          (EuclideanSpace.single m 1) (EuclideanSpace.single a 1)) P) ∧
      ∑ m, ∫ ω, (-revNoise W t u' ω x - -revNoise W t u ω x) m *
        fderiv ℝ (fderiv ℝ (fun y => (-revNoise W t u' ω y - -revNoise W t u ω y) b)) x
          (EuclideanSpace.single m 1) (EuclideanSpace.single a 1) ∂P = 0) ∧
    ((∀ m, Integrable (fun ω => fderiv ℝ (fun y => (-revNoise W t u' ω y - -revNoise W t u ω y) m) x
        (EuclideanSpace.single a 1) * fderiv ℝ (fun y => (-revNoise W t u' ω y -
          -revNoise W t u ω y) b) x (EuclideanSpace.single m 1)) P) ∧
      ∑ m, ∫ ω, fderiv ℝ (fun y => (-revNoise W t u' ω y - -revNoise W t u ω y) m) x
        (EuclideanSpace.single a 1) * fderiv ℝ (fun y => (-revNoise W t u' ω y -
          -revNoise W t u ω y) b) x (EuclideanSpace.single m 1) ∂P = 0) := by
  have h1 := hW.sum_integral_mul_fderiv_fderiv hQ (u := t - u') (u' := t - u)
    (tsub_le_tsub_left huu' t) x a b
  have h2 := hW.sum_integral_fderiv_mul_fderiv hQ (u := t - u') (u' := t - u)
    (tsub_le_tsub_left huu' t) x a b
  have hf : ∀ ω y, -revNoise W t u' ω y - -revNoise W t u ω y =
      -(W (t - u) ω y - W (t - u') ω y) := fun ω y => by
    simp only [revNoise]; abel
  have e1 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := fun f => funext fun y => fderiv_fun_neg
  have e2 : ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := fun f => funext fun y => fderiv_fun_neg
  simp only [hf, PiLp.neg_apply, e1, e2, _root_.neg_apply, neg_mul, mul_neg, neg_neg]
  exact ⟨h1, h2⟩

end MatrixChaos
