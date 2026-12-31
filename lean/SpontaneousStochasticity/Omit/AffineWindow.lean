module

public import SpontaneousStochasticity.Omit.IndependentWindow
import SpontaneousStochasticity.Omit.PairingFactorization

/-! # The finite sum in the weighted affine pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory Grad
open scoped InnerProductSpace

/-- The expected test-weighted affine pairing, expanded in the finite
basis. The stationary scalar pairing on the diagonal determines the
coefficient of the product of the two slopes. -/
theorem omission_affine_window {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (θ : Measure (Vec d)) [IsProbabilityMeasure θ]
    (p q : ShellSequence d → Vec d) (u v : Fin d → ShellSequence d → HilbertVec d)
    (a : ℝ) (χ : Vec d → ℝ) (hm : Measurable χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    (hpq : ∀ i j, Integrable (fun ω => p ω i * q ω j) P.toMeasure)
    (huv : ∀ i j, Integrable (fun ω => ⟪u i ω, v j ω⟫_ℝ) P.toMeasure)
    (hscalar : ∀ i j, (∫ ω, ⟪u i ω, v j ω⟫_ℝ ∂P.toMeasure) = if i = j then a else 0)
    (hind : ∀ i j x, IndepFun (fun ω => p ω i * q ω j)
      (fun ω => ⟪shellRealization (u i) ω x, shellRealization (v j) ω x⟫_ℝ) P.toMeasure) :
    let f ω x := χ x * vecDot
      (∑ i, p ω i • (shellRealization (u i) ω x).toVec)
      (∑ i, q ω i • (shellRealization (v i) ω x).toVec)
    Integrable (Function.uncurry f) (P.toMeasure.prod θ) ∧
      (∫ ω, ∫ x, f ω x ∂θ ∂P.toMeasure) =
        (∫ x, χ x ∂θ) * a * ∫ ω, vecDot (p ω) (q ω) ∂P.toMeasure := by
  intro f
  let μ := P.toMeasure
  let b (i j : Fin d) (ω : ShellSequence d) := p ω i * q ω j
  let c (i j : Fin d) (ω : ShellSequence d) := ⟪u i ω, v j ω⟫_ℝ
  let g (i j : Fin d) (ω : ShellSequence d) (x : Vec d) := χ x * (b i j ω * shellRealization (c i j) ω x)
  have hg (i j : Fin d) := omission_integrate_independent_stationary_window hP θ
    (a := b i j) (b := c i j) (hpq i j) (huv i j) (hind i j) χ hm hC
  have hfun (ω x) : f ω x = ∑ i, ∑ j, g i j ω x := by
    dsimp only [f]
    rw [omission_affine_dot_expand]
    simp only [Finset.mul_sum, g, b, c, shellRealization, HilbertVec.inner_def]
  have hunc : Function.uncurry f = fun t => ∑ i, ∑ j, Function.uncurry (g i j) t :=
    funext fun t => hfun t.1 t.2
  have hf : Integrable (Function.uncurry f) (μ.prod θ) := by
    rw [hunc]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hg i j).1
  refine ⟨hf, ?_⟩
  have H (i j : Fin d) :
      (∫ t, Function.uncurry (g i j) t ∂(μ.prod θ)) =
        (∫ x, χ x ∂θ) * (∫ ω, b i j ω ∂μ) * (∫ ω, c i j ω ∂μ) :=
    (integral_prod _ (hg i j).1).trans (hg i j).2
  have HC (i j : Fin d) : (∫ ω, c i j ω ∂μ) = if i = j then a else 0 := hscalar i j
  have hFub := integral_prod _ hf
  change (∫ t, Function.uncurry f t ∂(μ.prod θ)) = ∫ ω, ∫ x, f ω x ∂θ ∂μ at hFub
  rw [← hFub, hunc, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (hg i j).1)]
  have hsum (i : Fin d) : (∫ t, ∑ j, Function.uncurry (g i j) t ∂(μ.prod θ)) =
      (∫ x, χ x ∂θ) * (∫ ω, b i i ω ∂μ) * a := by
    calc
      _ = ∑ j, ∫ t, Function.uncurry (g i j) t ∂(μ.prod θ) :=
        integral_finsetSum _ (fun j _ => (hg i j).1)
      _ = ∑ j, ((∫ x, χ x ∂θ) * ∫ ω, b i j ω ∂μ) * (if i = j then a else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (H i j).trans (congrArg (fun z : ℝ => (_ : ℝ) * z) (HC i j))
      _ = _ := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ i, (∫ x, χ x ∂θ) * (∫ ω, b i i ω ∂μ) * a :=
      Finset.sum_congr rfl (fun i _ => hsum i)
    _ = _ := by
      unfold vecDot
      rw [integral_finsetSum _ (fun i _ => hpq i i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end SpontaneousStochasticity.Omit
