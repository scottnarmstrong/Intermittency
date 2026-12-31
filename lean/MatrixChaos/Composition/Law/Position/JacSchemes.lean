module

public import MatrixChaos.Composition.Law.Position.JacMean
public import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Law.Position.Schemes

/-! # The Jacobian of the backward Euler composition has mean `Id`

(`sections/07-pf-composition.tex:3`.) The factors of the Jacobian product are centred at the adapted
position, since the Jacobian of a noise increment is a centred Gaussian vector.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
/-- The Jacobian of a time increment of the noise is centred. -/
theorem IsCompNoise.integral_jacEntry_fderiv_increment (hW : IsCompNoise P W Q) (u u' : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin d)) (i c : Fin d) :
    ∫ ω, jacEntry i c (fderiv ℝ (fun y => W u' ω y - W u ω y) z) ∂P = 0 := by
  have h := (hW.gaussian_iteratedFDeriv_increment u u' 1 i z (fun _ => EuclideanSpace.single c 1)).2
  rw [← h]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hd : Differentiable ℝ (fun y => W u' ω y - W u ω y) :=
    ((hW.smooth u' ω).sub (hW.smooth u ω)).differentiable (by simp)
  have e : fderiv ℝ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘
      fun y => W u' ω y - W u ω y) z =
      (EuclideanSpace.proj i).comp (fderiv ℝ (fun y => W u' ω y - W u ω y) z) :=
    ((EuclideanSpace.proj i).hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
  beta_reduce
  rw [iteratedFDeriv_one_apply]
  exact (congrArg (fun L => L (EuclideanSpace.single c 1)) e).symm

/-- The Jacobian of the backward Euler composition has mean `Id`, entrywise. -/
theorem IsCompNoise.integral_jacEntry_compEulerBack (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun ω => jacEntry i j (fderiv ℝ (compEulerBack W (fun _ => γ) s t N ω) x)) P ∧
      ∫ ω, jacEntry i j (fderiv ℝ (compEulerBack W (fun _ => γ) s t N ω) x) ∂P =
        if i = j then 1 else 0 := by
  have hV (v : ℝ≥0) (ω : Ω) : Differentiable ℝ (revNoise W t v ω) :=
    ((hW.smooth t ω).sub (hW.smooth (t - v) ω)).differentiable (by simp)
  have e (ω : Ω) : fderiv ℝ (compEulerBack W (fun _ => γ) s t N ω) x =
      eulerJac (revNoise W t) (fun _ _ => Real.sqrt γ) (gridPt 0 (t - s) N) x ω N := by
    rw [compEulerBack_eq_flowEuler _ _ hst _ hN, gridOn_eq_map_gridPt]
    exact fderiv_flowEuler_map_range hV ω N
  simp only [e]
  refine (hW.isFlowDriver_rev hd hQ t).integral_jacEntry_eulerJac (b := fun _ _ => Real.sqrt γ)
    (y := x) (fun v v' z _ _ _ i c => ?_) (monotone_gridPt 0 (t - s) N) bot_le
    (fun k => (gridPt_le bot_le hN k).trans tsub_le_self) N i j
  have e2 (ω : Ω) : (fun y => revNoise W t v' ω y - revNoise W t v ω y) =
      fun y => W (t - v) ω y - W (t - v') ω y := by
    funext y
    simp only [revNoise]
    abel
  simp only [e2]
  exact hW.integral_jacEntry_fderiv_increment (t - v') (t - v) z i c

end MatrixChaos
