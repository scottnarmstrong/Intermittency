module

public import IntermittentField.Inviscid.PreA.Adjoint
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution

/-! # Dirichlet solutions on the unit cube driven by the Newtonian lift of a bounded load -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The zero-trace solution on the unit cube with datum the Newtonian lift `G` of a bounded load
has an `H¹₀` representative satisfying `-∇·(a∇v) = ∇·G` in the weak sense of ABK. -/
theorem ivpre_dirichlet [NeZero d] (hd : 2 ≤ d) {g : Vec d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) :
    ∃ v : H10Function (cube (0 : Vec d) 0),
      ZeroTraceSobolev.ofH10Function v = solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) a ha 0
        (toVectorL2 (ivpre_newton_memL2 hd hg)) ∧
      IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) v.toH1Function
        (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) := by
  have hD : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) 0 0
  let G₂ := toVectorL2 (ivpre_newton_memL2 hd hg)
  let w := solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) a ha 0 G₂
  have hw : IsWeakSolution (cube 0 0) a 0 G₂ w :=
    (eq_solution_iff (cube 0 0) (cube_isDomain 0 0) a ha 0 G₂ w).1 rfl
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hD w
  have hrep : ZeroTraceSobolev.ofH10Function v = w := ZeroTraceSobolev.ext hval hgrad
  refine ⟨v, hrep, fun φ ↦ ?_⟩
  have hc (z : H10Function (cube (0 : Vec d) 0)) :
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function z))
        =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z.toH1Function.grad := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 z.toH1Function.gradToHilbertVectorL2,
      z.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    rfl
  rw [← hrep] at hw
  have he := hw (ZeroTraceSobolev.ofH10Function φ)
  have hG : G₂ =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ WithLp.ofLp (newtonField 0 1 g x) :=
    (ivpre_newton_memL2 hd hg).coeFn_toLp
  simp only [zero_add] at he
  refine ((integral_congr_ae ?_).trans he).trans ?_
  · filter_upwards [hc v, hc φ] with x hx hy
    rw [hx, hy]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [hG, hc φ] with x hx hy
    rw [hx, hy]

end IntermittentField
