module

public import LagrangianIntermittency.Paths.Rotation.Law.Map
public import SpontaneousStochasticity.Pathtest.Laplace
public import SpontaneousStochasticity.Viscous.Tests.Basic

/-!
# The one-time marginals of the rotated diffusion (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

If the one-time Laplace functionals of `L'` at `y` and of `L` at `R y` agree up to the rotation
`Rᵗ` of the data, then `Pathtest.pathTest_observation_eq_of_integer_tests` (`k = 1`) and the
uniqueness of finite measures give `(L' y).map (eval t) = (L (R y)).map (Rᵗ ∘ eval t)`.
-/

public section

open MeasureTheory Homogenization MarkovProcess MarkovProcess.Semigroup SpontaneousStochasticity
  Pathtest
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- The one-time marginals of `L' y` and of `L (R y)` agree up to the rotation `Rᵗ`, given the
one-time Laplace functionals `hres` (the output of B1.4). -/
theorem lirotB2_marginal {R : Mat d} {L L' : Vec d → PathLaw d}
    (hres : ∀ (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (y : Vec d),
      ∫ w, pathTest ![(lam : ℝ)] ![g] w ∂(L' y).toMeasure =
        ∫ w, pathTest ![(lam : ℝ)] ![g.compContinuous (rotVecMap R)] w
          ∂(L (matVecMul R y)).toMeasure)
    (y : Vec d) (t : NNReal) :
    (L' y).toMeasure.map (ContinuousPath.eval t) =
      (L (matVecMul R y)).toMeasure.map (fun w => matVecMul (matTranspose R) (w t)) := by
  let Q₂ : PathLaw d := (L (matVecMul R y)).map (rotPath R)
  have hQ₂ (F : ContinuousPath (Vec d) → ℝ) (hF : Continuous F) :
      ∫ w, F w ∂Q₂.toMeasure = ∫ w, F (rotPath R w) ∂(L (matVecMul R y)).toMeasure :=
    integral_map (measurable_rotPath R).aemeasurable hF.aestronglyMeasurable
  have h1 (g : Vec d →ᵇ ℝ) (n : Fin 1 → ℕ+) :
      ∫ w, pathTest (fun i => ((n i : ℕ) : ℝ)) ![g] w ∂(L' y).toMeasure =
        ∫ w, pathTest (fun i => ((n i : ℕ) : ℝ)) ![g] w ∂Q₂.toMeasure := by
    have hpos : 0 < ((n 0 : ℕ) : ℝ) := Nat.cast_pos.2 (n 0).pos
    have hn : (fun i : Fin 1 => ((n i : ℕ) : ℝ)) = ![((n 0 : ℕ) : ℝ)] :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hn, hQ₂ _ (continuous_pathTest _ (fun i => by
      rw [Subsingleton.elim i 0]; exact hpos) _)]
    exact hres ⟨((n 0 : ℕ) : ℝ), hpos⟩ g y
  have hc : Continuous (fun w : ContinuousPath (Vec d) => w t) := continuous_eval_const t
  have hc' : Continuous (fun w : ContinuousPath (Vec d) => matVecMul (matTranspose R) (w t)) :=
    (rotVecMap R).continuous.comp hc
  have hobs (g : Vec d →ᵇ ℝ) :
      ∫ w, g (w t) ∂(L' y).toMeasure = ∫ w, g (matVecMul (matTranspose R) (w t))
        ∂(L (matVecMul R y)).toMeasure := by
    have hs : (![(t : ℝ)] : Fin 1 → ℝ) ∈ Set.Ici 0 := fun i => by simp
    have h : ∫ w, pathTestProduct ![g] w ![(t : ℝ)] ∂(L' y).toMeasure =
        ∫ w, pathTestProduct ![g] w ![(t : ℝ)] ∂Q₂.toMeasure :=
      pathTest_observation_eq_of_integer_tests (L' y) Q₂ 1 ![g] (h1 g) ![(t : ℝ)] hs
    have e1 (w : ContinuousPath (Vec d)) :
        pathTestProduct ![g] w ![(t : ℝ)] = g (w t) := by
      simp [pathTestProduct, pathTestTime, ContinuousPath.coordinateProcess]
    simp only [e1] at h
    rw [h]
    exact hQ₂ (fun w => g (w t)) (g.continuous.comp hc)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [show ContinuousPath.eval t = fun w : ContinuousPath (Vec d) => w t from rfl,
    integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hc'.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact hobs g

/-- Expectations of bounded measurable functions of the time-`t` position transfer through the
marginal identity of `lirotB2_marginal`. -/
theorem lirotB2_integral_eval {R : Mat d} {μ ν : Measure (ContinuousPath (Vec d))} {t : NNReal}
    (hmarg : μ.map (ContinuousPath.eval t) =
      ν.map (fun w => matVecMul (matTranspose R) (w t))) {h : Vec d → ℝ} (hh : Measurable h) :
    ∫ w, h (w t) ∂μ = ∫ w, h (matVecMul (matTranspose R) (w t)) ∂ν := by
  have hc : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
    (continuous_eval_const t).measurable
  have hc' : Measurable (fun w : ContinuousPath (Vec d) => matVecMul (matTranspose R) (w t)) :=
    ((rotVecMap R).continuous.comp (continuous_eval_const t)).measurable
  rw [← integral_map hc.aemeasurable hh.aestronglyMeasurable,
    ← integral_map hc'.aemeasurable hh.aestronglyMeasurable]
  exact congrArg (fun m => ∫ x, h x ∂m) hmarg

end LagrangianIntermittency.Paths
