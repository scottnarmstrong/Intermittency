module

public import AZCondensed.Frozen.Defs.solutionZeroTrace
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.neZero_of_model
public import AZCondensed.Model.Basic.Domains
public import Algsuperdiff.Section3.Provider.Stream.ShellSum

/-! # `freshSolutionZeroTrace` (Section 4)

Transcription of the paper's Dirichlet solution, using the zero-trace carrier. The finite sum is the
version required in Section 2.1. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The zero-trace part `v_{Q,g,e} - ℓ_e` of the fresh-shell Dirichlet solution
`v_{Q,g,e} = F(Q,e,(k_m - k_L)e, σ̄_L I)`, for `Q = z + □_m` and `L = m - g`. -/
def freshSolutionZeroTrace (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (e : Vec d) : ZeroTraceSobolev (cube z m) :=
  haveI := neZero_of_model M
  have hQ : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let σ := sigmaBar M (m - g)
  have hσ : IsUniformlyElliptic (cube z m) (fun _ ↦ σ • (1 : Mat d)) := by
    refine ⟨fun i j ↦ memLp_top_const ((σ • (1 : Mat d)) i j),
      σ, (Annealed.sigmaBar M (m - g)).2, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
    have h : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
    rw [smul_matVecMul, h, vecDot_smul_right, vecNormSq]
  let K := ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω
  let f := fun y : Vec d ↦ matVecMul (K y) e
  have hF : MemLp f 2 (volume.restrict (cube z m)) := by
    have : IsFiniteMeasure (volume.restrict (cube z m)) :=
      isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
    have hc : Continuous f := by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun y ↦ ∑ j, K y i j * e j)
      exact continuous_finsetSum _ fun j _ ↦
        (((continuous_apply j).comp ((continuous_apply i).comp
          K.1.1.continuous)).mul continuous_const)
    obtain ⟨C, hC⟩ := hQ.2.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  solutionZeroTrace (cube z m) hQ (fun _ ↦ σ • (1 : Mat d)) hσ e
    (hF.toLp f)

end

end AZCondensed
