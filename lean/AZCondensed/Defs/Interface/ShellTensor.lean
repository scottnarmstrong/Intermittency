module

public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.solutionZeroTrace
public import Homogenization.CoarseGraining.Definitions
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! The single-shell Dirichlet field introduced in Section 4. -/

@[expose] public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The spatial weak-gradient representative of `V_Q^(k)` for the supplied
shell `j = j_k`, given by `∇F(Q,0,j e,I)` on the coordinate vectors. -/
def oneShellTensor (z : Vec d) (m : ℤ) (j : ShellField d) : Vec d → Mat d :=
  have hQ : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(isOpen_openCubeSet _).vadd z, (isBounded_openCubeSet _).vadd z⟩
  have hI : IsUniformlyElliptic (cube z m) (fun _ ↦ (1 : Mat d)) := by
    refine ⟨fun i k ↦ memLp_top_const ((1 : Mat d) i k),
      1, one_pos, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
    have h : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
    rw [h, one_mul, vecNormSq]
  fun x i k ↦
    let f : Vec d → Vec d := fun y ↦ matVecMul (j y) (Pi.single k 1)
    have hf : MemLp f 2 (volume.restrict (cube z m)) := by
      have : IsFiniteMeasure (volume.restrict (cube z m)) :=
        isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
      have hc : Continuous f := by
        refine continuous_pi fun i ↦ ?_
        change Continuous (fun y ↦ ∑ l, j y i l * (Pi.single k 1 : Vec d) l)
        exact continuous_finsetSum _ fun l _ ↦
          (((continuous_apply l).comp ((continuous_apply i).comp
            j.1.1.continuous)).mul continuous_const)
      obtain ⟨C, hC⟩ := hQ.2.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable C
        (ae_restrict_of_ae_restrict_of_subset subset_closure
          (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
    hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (solutionZeroTrace (cube z m) hQ
        (fun _ ↦ 1) hI 0 (hf.toLp f))) x i

/-- The pointwise single-shell field on the open cube, recovered by limits of
shrinking spatial averages of the weak gradient. -/
def oneShellTensorAt (z : Vec d) (m : ℤ) (j : ShellField d)
    (x : cube z m) : Mat d :=
  fun i k ↦ shrinkingAverageLimit (fun y ↦ oneShellTensor z m j y i k) x.1

end

end AZCondensed
