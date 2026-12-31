module

public import IntermittentField.Inviscid.Derivative.Defs
import IntermittentField.Inviscid.Derivative.Shift
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability

/-! # The resolvent `L_t^{-1}` of 07:71 on `H¹₀(D)`

For `t > 0` the map `f ↦ ∇`-solution of `L_t z = ∇·f` (zero datum, forcing `f ∈ L²(D;ℝ^d)`) is the
linear operator `ivderiv_R`, with `‖∇ ivderiv_R f‖ ≤ ‖f‖ / t` (the bound `‖L_t^{-1}‖ ≤ t^{-1}`), and
the solution at viscosity `s` is obtained from the one at `t` by the identity
`L_s - L_t = (s - t) Δ`, i.e. `ivderiv_shift`. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ}

/-- The unit cube has finite Lebesgue measure. -/
instance ivderiv_finite [NeZero d] : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) 0)) :=
  isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne

/-- The constant vector field `e` as an element of `L²(D; ℝ^d)`. -/
@[expose] noncomputable def ivderiv_X [NeZero d] (e : Vec d) : HilbertVectorL2 (cube (0 : Vec d) 0) :=
  Lp.const 2 (volumeMeasureOn (cube (0 : Vec d) 0)) (HilbertVec.ofVec e)

/-- The `H¹₀`-solution at viscosity `t > 0` with datum `ξ` and forcing `g`. -/
@[expose] noncomputable def ivderiv_S [NeZero d] (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) (ξ : Vec d)
    (g : VectorL2 (cube (0 : Vec d) 0)) : ZeroTraceSobolev (cube (0 : Vec d) 0) :=
  solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField t 0 ω)
    (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1) ξ g

/-- `ivderiv_w` is `ivderiv_S` with datum `e` and zero forcing, at positive viscosity. -/
theorem ivderiv_w_eq_S [NeZero d] (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ivderiv_w e ω t = ivderiv_S ω ht e 0 := by
  simp [ivderiv_w, ivderiv_S, ht]

private theorem ivderiv_ell [NeZero d] {t : ℝ} (ω : ℤ → ShellField d) (x ζ : Vec d) :
    vecDot ζ (matVecMul (coeffField t 0 ω x) ζ) = t * vecNormSq ζ := by
  have hm : matVecMul (t • (1 : Mat d)) ζ = t • ζ :=
    (Matrix.smul_mulVec t 1 ζ).trans (by rw [Matrix.one_mulVec])
  rw [← vecDot_matVecMul_symmPart, FirstOrder.osa_symmPart_coeffField, hm]
  exact dotProduct_smul t ζ ζ

private theorem ivderiv_S_zero [NeZero d] {t : ℝ} (ω : ℤ → ShellField d) (ht : 0 < t) :
    ivderiv_S ω ht 0 0 = 0 := by
  have h := Model.solutionZeroTrace_smul_add (cube_isDomain (0 : Vec d) 0)
    (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain (0 : Vec d) 0).2.1) 1 0 0 0 0
  simpa [ivderiv_S] using h

/-- The linear operator `f ↦ L_t^{-1} ∇·f` on `L²(D; ℝ^d)` (zero datum). -/
@[expose] noncomputable def ivderiv_R [NeZero d] (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    HilbertVectorL2 (cube (0 : Vec d) 0) →ₗ[ℝ] ZeroTraceSobolev (cube (0 : Vec d) 0) where
  toFun f := ivderiv_S ω ht 0 (hilbertVectorL2ToVectorL2 f)
  map_add' f g := by
    simpa [ivderiv_S] using Model.solutionZeroTrace_smul_add (cube_isDomain (0 : Vec d) 0)
      (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain (0 : Vec d) 0).2.1) 1 0 0
      (hilbertVectorL2ToVectorL2 f) (hilbertVectorL2ToVectorL2 g)
  map_smul' c f := by
    have h := Model.solutionZeroTrace_smul_add (cube_isDomain (0 : Vec d) 0)
      (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain (0 : Vec d) 0).2.1) c 0 0
      (hilbertVectorL2ToVectorL2 f) 0
    have h0 := ivderiv_S_zero ω ht
    simp only [ivderiv_S] at h0 h ⊢
    simpa [h0] using h

/-- `‖L_t^{-1}‖ ≤ t^{-1}` (07:71): the gradient of `ivderiv_R` has norm at most `‖f‖ / t`. -/
theorem ivderiv_R_energy [NeZero d] (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t)
    (f : HilbertVectorL2 (cube (0 : Vec d) 0)) :
    ‖ZeroTraceSobolev.gradient (ivderiv_R ω ht f)‖ ≤ ‖f‖ / t :=
  norm_gradient_le_of_weakSolution (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1)
    ht (Filter.Eventually.of_forall fun x ζ ↦ (ivderiv_ell ω x ζ).ge)
    ((eq_solution_iff _ (cube_isDomain 0 0) _
      (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1) 0 _ _).1 rfl)

/-- The resolvent identity `L_s - L_t = (s - t) Δ` (07:71): the solution at viscosity `s` is the
solution at viscosity `t` with the forcing shifted by `(s - t)(ξ + ∇w)`. -/
theorem ivderiv_S_shift [NeZero d] (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ : Vec d) (g : VectorL2 (cube (0 : Vec d) 0)) :
    ivderiv_S ω hs ξ g = ivderiv_S ω ht ξ (g + (s - t) • hilbertVectorL2ToVectorL2
      (ivderiv_X ξ + ZeroTraceSobolev.gradient (ivderiv_S ω hs ξ g))) :=
  (eq_solution_iff _ (cube_isDomain 0 0) _
    (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1) ξ _ _).2
    (ivderiv_shift (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1).1 (s - t)
      (fun x ↦ by simp only [ivbridge_coeffField_split s 0 ω x, ivbridge_coeffField_split t 0 ω x,
        sub_smul]; abel)
      ((eq_solution_iff _ (cube_isDomain 0 0) _
        (coeffField_isUniformlyElliptic hs 0 ω (cube_isDomain 0 0).2.1) ξ _ _).1 rfl))

end IntermittentField
