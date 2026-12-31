module

public import QuenchedIntermittency.Frozen.Defs.restrictShell
public import QuenchedIntermittency.Flat.AN.Gaussian.Limit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Derivative entries of a shell are limits of difference quotients of its values

If the point values of a random shell span (in `Ω → ℝ`) a space `H`, the entries of `∂j` at a point
lie in the sequential pointwise closure of `H`, and the entries of `∂²j` in its second closure
(`qianG_entry1_mem`, `qianG_entry2_mem`): the stored derivatives are derivatives of the values
(difference quotients along `e_l`, `x + (m+1)⁻¹ e_l`).
Source: *Quenched intermittency*, `sections/07-flat.tex:98-100` (the shells are Gaussian in `𝒥`). -/

public section

open Filter Topology Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ} {Ω : Type*}

/-- The point values `(x, i, k) ↦ j(x)_{ik}` of a random shell. -/
@[expose] def qianGVal (Y : Ω → ShellField d) (t : Vec d × Fin d × Fin d) : Ω → ℝ :=
  fun ω ↦ (Y ω).val.1 t.1 t.2.1 t.2.2

private theorem qianG_slope {F : Vec d → Mat d} {F' : Vec d →L[ℝ] Mat d} {x : Vec d}
    (h : HasFDerivAt F F' x) (v : Vec d) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) • (F (x + ((m : ℝ) + 1)⁻¹ • v) - F x)) atTop (𝓝 (F' v)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (F' v) 0 := by
    have h' : HasFDerivAt F F' (x + (0 : ℝ) • v) := by simpa using h
    exact h'.comp_hasDerivAt (0 : ℝ) hd
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop), Eventually.of_forall fun m ↦ by simp; positivity⟩
  refine (h2.comp h3).congr fun m ↦ ?_
  simp

variable (Y : Ω → ShellField d)

/-- The entries `∂_l j(x)_{ik}` lie in the sequential pointwise closure of the span of the values. -/
theorem qianG_entry1_mem (x : Vec d) (l i k : Fin d) :
    (fun ω ↦ ((Y ω).val.2.1 x (Pi.single l 1)) i k) ∈
      qianGClos (Submodule.span ℝ (Set.range (qianGVal Y))) := by
  refine ⟨fun m ↦ ((m : ℝ) + 1) • (qianGVal Y (x + ((m : ℝ) + 1)⁻¹ • Pi.single l 1, i, k) -
    qianGVal Y (x, i, k)), fun m ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)), fun ω ↦ ?_⟩
  have := ((continuous_id.matrix_elem i k).tendsto _).comp
    (qianG_slope ((Y ω).property.1 x) (Pi.single l 1))
  refine this.congr fun m ↦ ?_
  simp [qianGVal, Matrix.smul_apply, Matrix.sub_apply]

/-- The entries `∂_m ∂_l j(x)_{ik}` lie in the second sequential pointwise closure of the span of the
values. -/
theorem qianG_entry2_mem (x : Vec d) (m l i k : Fin d) :
    (fun ω ↦ ((Y ω).val.2.2 x (Pi.single m 1) (Pi.single l 1)) i k) ∈
      qianGClos (qianGClos (Submodule.span ℝ (Set.range (qianGVal Y)))) := by
  refine ⟨fun n ↦ ((n : ℝ) + 1) • ((fun ω ↦ ((Y ω).val.2.1 (x + ((n : ℝ) + 1)⁻¹ • Pi.single m 1)
    (Pi.single l 1)) i k) - fun ω ↦ ((Y ω).val.2.1 x (Pi.single l 1)) i k),
    fun n ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _ (qianG_entry1_mem Y _ l i k)
      (qianG_entry1_mem Y x l i k)), fun ω ↦ ?_⟩
  have hF : HasFDerivAt (fun y ↦ (Y ω).val.2.1 y (Pi.single l 1))
      ((ContinuousLinearMap.apply ℝ (Mat d) (Pi.single l 1)).comp ((Y ω).val.2.2 x)) x :=
    HasFDerivAt.comp x (g := fun L : Vec d →L[ℝ] Mat d ↦ L (Pi.single l 1))
      (ContinuousLinearMap.apply ℝ (Mat d) (Pi.single l 1)).hasFDerivAt ((Y ω).property.2.1 x)
  have := ((continuous_id.matrix_elem i k).tendsto _).comp (qianG_slope hF (Pi.single m 1))
  refine this.congr fun n ↦ ?_
  simp [Matrix.smul_apply, Matrix.sub_apply]

end QuenchedIntermittency
