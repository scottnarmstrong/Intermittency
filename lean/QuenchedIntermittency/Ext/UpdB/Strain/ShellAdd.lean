module

public import QuenchedIntermittency.Ext.UpdB.Strain.Moments
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import AnomalousScaling.Prelim.Shell.Solution

/-! # Additivity of the stationary strain under a shell coupling

Dirichlet gradients add on each approximating ball. When two of the shell
sequences have model laws, their almost sure convergence gives convergence
of the third by subtraction, without imposing a model assumption on its law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open Homogenization.Book.Ch02

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qiStrain_shellMatrix_add {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (j g r : ShellField d)
    (hadd : ∀ x, j x = g x + r x) {x : Vec d} (hx : x ∈ U) :
    oneShellMatrix hU j x = oneShellMatrix hU g x + oneShellMatrix hU r x := by
  obtain ⟨T, -, hT⟩ :=
    AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
      (isUniformlyElliptic_one U)
  have he (ξ : Vec d) :
      oneShellForcing hU.2.1 j ξ = oneShellForcing hU.2.1 g ξ + oneShellForcing hU.2.1 r ξ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_oneShellForcing hU.2.1 j ξ, coeFn_oneShellForcing hU.2.1 g ξ,
      coeFn_oneShellForcing hU.2.1 r ξ,
      Lp.coeFn_add (oneShellForcing hU.2.1 g ξ) (oneShellForcing hU.2.1 r ξ)] with y hj hg hr hgr
    rw [hj, hgr, Pi.add_apply, hg, hr, hadd]
    change HilbertVec.ofVecL d ((g y + r y).mulVec ξ) =
      HilbertVec.ofVecL d ((g y).mulVec ξ) + HilbertVec.ofVecL d ((r y).mulVec ξ)
    rw [Matrix.add_mulVec, map_add]
  have hg (ξ : Vec d) :
      oneShellGrad hU j ξ = oneShellGrad hU g ξ + oneShellGrad hU r ξ := by
    have e (k : ShellField d) : oneShellGrad hU k ξ = T (oneShellForcing hU.2.1 k ξ) :=
      (hT _).symm
    rw [e, e, e, he, map_add]
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  let ξ : Vec d := Pi.single k 1
  have hc : ContinuousOn (fun y ↦ matVecMul (oneShellMatrix hU g y) ξ +
      matVecMul (oneShellMatrix hU r y) ξ) U :=
    (continuousOn_oneShellMatrix_mulVec hU g ξ).add (continuousOn_oneShellMatrix_mulVec hU r ξ)
  have hrep : (fun y ↦ matVecMul (oneShellMatrix hU g y) ξ +
      matVecMul (oneShellMatrix hU r y) ξ) =ᵐ[volume.restrict U]
        fun y ↦ (oneShellGrad hU j ξ y).toVec := by
    rw [hg]
    filter_upwards [oneShellMatrix_mulVec_ae hU g ξ, oneShellMatrix_mulVec_ae hU r ξ,
      Lp.coeFn_add (oneShellGrad hU g ξ) (oneShellGrad hU r ξ)] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  have h := oneShellMatrix_mulVec_eqOn hU j ξ hc hrep hx
  exact h.trans (Matrix.add_mulVec _ _ _).symm

/-- Under a shell coupling, addition passes to the stationary axial strain
when the total field and one of the summands have model laws. -/
theorem ae_axialStrain_add_of_coupling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M Mg : ABKModel d} {γ cstar cG : ℝ} (hcstar : 0 < cstar)
    (hM : IsShellModel M γ cstar) (hMg : IsShellModel Mg γ cG)
    {j g r : Ω → ℤ → ShellField d}
    (hj : MeasurePreserving j P M.P.toMeasure) (hg : MeasurePreserving g P Mg.P.toMeasure)
    (hadd : ∀ ω x, j ω 0 x = g ω 0 x + r ω 0 x) :
    ∀ᵐ ω ∂P, axialStrain cstar hcstar (j ω 0) =
      axialStrain cstar hcstar (g ω 0) + axialStrain cstar hcstar (r ω 0) := by
  have hjlim := hj.quasiMeasurePreserving.ae (ae_tendsto_oneShellStationary M γ cstar hM 0 0)
  have hglim := hg.quasiMeasurePreserving.ae (ae_tendsto_oneShellStationary Mg γ cG hMg 0 0)
  filter_upwards [hjlim, hglim] with ω hjω hgω
  have h := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hjω 0) 0).sub
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hgω 0) 0)
  have hball (n : ℕ) :
      oneShellBallSeq 0 (j ω 0) n 0 0 =
        oneShellBallSeq 0 (g ω 0) n 0 0 + oneShellBallSeq 0 (r ω 0) n 0 0 := by
    have hr : 0 < (3 : ℝ) ^ n := by positivity
    exact congrArg (fun A : Mat d ↦ A 0 0)
      (qiStrain_shellMatrix_add (isDomain_oneShellBall 0 hr) _ _ _ (hadd ω)
        (center_mem_euclideanBall 0 hr))
  have hr : Tendsto (fun n ↦ oneShellBallSeq 0 (r ω 0) n 0 0) atTop
      (𝓝 (oneShellStationary 0 (j ω 0) 0 0 - oneShellStationary 0 (g ω 0) 0 0)) :=
    h.congr fun n ↦ by rw [hball, add_sub_cancel_left]
  have hr' : oneShellStationary 0 (r ω 0) 0 0 = _ := hr.limUnder_eq
  simp only [axialStrain, hr', mul_sub]
  ring

end QuenchedIntermittency
