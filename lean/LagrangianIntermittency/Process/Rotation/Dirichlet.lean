module

public import LagrangianIntermittency.Process.Rotation.Path
public import AnomalousScaling.Exports.LagrangianP2Rot
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Pullback.Environment
import LagrangianIntermittency.Paths.Rotation.Sandwich.Weak

/-!
# Rotation of the Dirichlet problem with boundary datum (*Lagrangian intermittency*, Lemma 10.1 and 07:32)

For `R` orthogonal and `U = matVecMul R '' V`: a solution of `−∇·a_m(ω)∇w = f` in `g + H¹₀(U)`
gives the solution `w(R·)` of the problem for `ω^R` in `g(R·) + H¹₀(V)`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
  LagrangianIntermittency.Paths Algsuperdiff.Frozen.Assumptions
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Process

variable {d : ℕ} {R : Mat d}

/-- 07:32: the data of `−∇·a_m(ω)∇w = f` in `RV`, `w ∈ g + H¹₀(RV)`, moved to `V`: the function
`w(R·)` lies in `g(R·) + H¹₀(V)` and solves the problem for `ω^R` with right side `f(R·)`. -/
theorem ljrot_dirichlet_data (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (V : Set (Vec d))
    (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (f : ↥(matVecMul R '' V) →ᵇ ℝ) (g : Vec d → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (w : H1Function (matVecMul R '' V))
    (hw0 : ∃ v : H10Function (matVecMul R '' V),
      ∀ᵐ x ∂volume.restrict (matVecMul R '' V), w.toFun x = g x + v.toH1Function.toFun x)
    [∀ x, Decidable (x ∈ matVecMul R '' V)] [∀ x, Decidable (x ∈ V)]
    (hw : IsScalarForcedWeakSolution (coeffField ν m ω).toFun (matVecMul R '' V)
      (fun x ↦ if hx : x ∈ matVecMul R '' V then f ⟨x, hx⟩ else 0) w) :
    ∃ (f' : V →ᵇ ℝ) (w' : H1Function V),
      (∀ x : V, f' x = f ⟨matVecMul R x, Set.mem_image_of_mem _ x.2⟩) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g (matVecMul R x)) ∧
      (∀ x, w'.toFun x = w.toFun (matVecMul R x)) ∧
      (∃ v' : H10Function V,
        ∀ᵐ x ∂volume.restrict V, w'.toFun x = g (matVecMul R x) + v'.toH1Function.toFun x) ∧
      IsScalarForcedWeakSolution (coeffField ν m (envPull R 0 ω)).toFun V
        (fun x ↦ if hx : x ∈ V then f' ⟨x, hx⟩ else 0) w' := by
  have hinj : Function.Injective (matVecMul R) :=
    Function.LeftInverse.injective (matVecMul_transpose_matVecMul hR)
  have hV : V = matVecMul R ⁻¹' (matVecMul R '' V) := (Set.preimage_image_eq V hinj).symm
  have hc : Continuous (matVecMul R) := (Matrix.mulVecLin R).continuous_of_finiteDimensional
  obtain ⟨v, hv⟩ := hw0
  refine ⟨f.compContinuous ⟨fun x : V ↦ ⟨matVecMul R x, Set.mem_image_of_mem _ x.2⟩,
      (hc.comp continuous_subtype_val).subtype_mk _⟩,
    H1Function.rotatePull hR hV w, fun _ ↦ rfl,
    hg.comp (Matrix.mulVecLin R).toContinuousLinearMap.contDiff,
    fun x ↦ H1Function.rotatePull_toFun hR hV w x,
    ⟨H10Function.rotatePull hR hV v, ?_⟩, ?_⟩
  · filter_upwards [(ljrot_ae_image hR V _).1 hv] with x hx
    rw [H1Function.rotatePull_toFun, lirotB1_rotatePull_toFun]
    exact hx
  have ha : (fun x ↦ matTranspose R * (coeffField ν m ω).toFun (matVecMul R x) * R) =
      (coeffField ν m (envPull R 0 ω)).toFun := by
    rw [← rigidPull_coeffField hR 0 ν m ω]
    funext x
    change _ = matTranspose R * (coeffField ν m ω).toFun (matVecMul R (x + 0)) * R
    rw [add_zero]
  have h := (lirotB1_isScalarForcedWeakSolution_iff hR hV _ _ w (H1Function.rotatePull hR hV w)
    (fun x ↦ H1Function.rotatePull_grad hR hV w x)).2 hw
  rw [ha] at h
  refine h.congr_datum (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ V
  · simp only [hx, hinj.mem_set_image, dite_true]
    rfl
  · simp only [hx, hinj.mem_set_image, dite_false]

end LagrangianIntermittency.Process
