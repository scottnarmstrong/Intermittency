module

public import IntermittentField.Signed.DR.Func
import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Inviscid.Balance.Lp.Div

/-!
# Sums of the functionals `T_{a,l}`, and `∇ · j_a = 0`

`sections/07-inviscid.tex:195-198, 211-215`. For `h_l ∈ H^{s₀}(ℝ^d)` with compact support in `D`,
`∑_l T_{a,l} h_l = ⟨j_a, (h_l)_l⟩` (`sgdr_T_sum`), the flux of the field with components `h_l`. With `h_l = ∂_l f` and
`ivbal_div_free` this gives `∑_l T_{a,l} ∂_l f = 0` for test functions `f` in `D` (`sgdr_T_div_free`).
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∑_l ⟨j_a, h_l e_l⟩ = ⟨j_a, (h_l)_l⟩`, and the field `(h_l)_l` is admissible. -/
theorem sgdr_T_sum [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) (h : Fin d → E → ℝ)
    (hh : ∀ l, SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) (h l)) :
    ivbalAdmissible M.gamma (sgfluxVec fun y i ↦ h i y) ∧
      ∑ l, sgdrT M σ₀ ω a l (h l) = ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (sgfluxVec fun y i ↦ h i y) := by
  have e : (sgfluxVec fun y i ↦ h i y) =
      fun x ↦ ∑ l ∈ Finset.univ, sgfluxVec (fun y ↦ h l y • (Pi.single l 1 : Vec d)) x := by
    funext x i
    simp [sgfluxVec, Finset.sum_apply, Pi.single_apply]
  have := sgdr_flux_sum M hγ σ₀ hω (Pi.single a 1) (fun l ↦ sgfluxVec fun y ↦ h l y • (Pi.single l 1 : Vec d))
    (fun l ↦ sgdr_admissible (hh l) l) Finset.univ
  rw [e]
  exact ⟨this.1, this.2.symm⟩

/-- **`∇ · j_a = 0`** (07:211-215) for the functionals `T_{a,l}`. -/
theorem sgdr_T_div_free [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) {f : E → ℝ}
    (hf : f ∈ SgmolTest (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0)) :
    ∑ l, sgdrT M σ₀ ω a l (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) = 0 := by
  have hd l : SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0)
      (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) := by
    refine .of_test ⟨(hf.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const, hf.2.1.fderiv_apply ℝ _,
      (tsupport_fderiv_apply_subset ℝ _).trans hf.2.2⟩
  rw [(sgdr_T_sum M hγ σ₀ hω a _ hd).2]
  have hφ := sgflux_ivposTest hf.1 hf.2.1 hf.2.2
  refine Eq.trans (congrArg _ ?_) (ivbal_div_free M hγ σ₀ hω (Pi.single a 1) hφ.1 hφ.2.1 hφ.2.2)
  funext y i
  exact (sgflux_fderiv_toLp f (hf.1.differentiable (by simp)) y i).symm

end IntermittentField
