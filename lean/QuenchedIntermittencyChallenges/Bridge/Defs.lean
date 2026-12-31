module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import AnomalousScaling.Frozen.as_upper
public import AnomalousScaling.Frozen.fixed_p_growth
public import AnomalousScaling.Frozen.existsUnique_isWeakSolution
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Exports.CutoffP3
public import AnomalousScaling.Exports.AlmostMonotone

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

/-! ### B1. The carriers: `Shell d ≃ᵐ ShellField d`, `Env d ≃ᵐ (ℤ → ShellField d)` -/

/-- A compact shell as a library shell: the stored derivatives are the Fréchet derivatives. -/
def toShellField (j : Shell d) : ShellField d :=
  have h1 : ContDiff ℝ 1 (fderiv ℝ j.1) := j.contDiff.fderiv_right (by norm_num)
  ⟨(⟨j.1, j.contDiff.continuous⟩, ⟨fderiv ℝ j.1, h1.continuous⟩,
      ⟨fderiv ℝ (fderiv ℝ j.1), h1.continuous_fderiv (by norm_num)⟩),
    fun x ↦ (j.contDiff.differentiable (by norm_num) x).hasFDerivAt,
    fun x ↦ (h1.differentiable (by norm_num) x).hasFDerivAt,
    fun x i k ↦ congrFun (congrFun (j.skew x) k) i⟩

/-! ### B4. The coefficient field -/

open Algsuperdiff.Section3

/-- The entries of the cutoff series are summable, as in `Cutoff.summable_cutoff_entry` of the
library. -/
theorem summable_entry (ω : Cutoff.CutoffSample d) (m : ℤ) (x : Vec d) (i k : Fin d) :
    Summable fun r : ℕ ↦ ω.1 (m - r) x i k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (by norm_num : (1 : ℝ) < 3)
  have hx : x ∈ Homogenization.openCubeSet (Homogenization.originCube d (n : ℤ)) := by
    rw [Homogenization.mem_openCubeSet_originCube_iff]
    intro l
    have h := (abs_le.1 (norm_le_pi_norm x l))
    rw [zpow_natCast]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine (Cutoff.lowerTailGood_summable ω.2 n m).of_norm_bounded fun r ↦ ?_
  simpa only [Real.norm_eq_abs] using Cutoff.abs_entry_le_localCubeControl n (ω.1 (m - (r : ℤ))) hx i k

/-! ### B6. The observables -/

theorem cube_eq (x : Vec d) (l : ℤ) : cube x l = AnomalousScaling.cube x l := by
  ext y
  simp only [cube, AnomalousScaling.cube, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem,
    Homogenization.mem_openCubeSet_originCube_iff, vadd_eq_add, Pi.add_apply, Pi.neg_apply, abs_lt]
  exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem rotCube_eq (R : Mat d) (x : Vec d) (l : ℤ) :
    rotCube R x l = AnomalousScaling.rotCube R x l := by
  unfold rotCube AnomalousScaling.rotCube
  rw [cube_eq]; rfl

theorem cells_eq (n k : ℤ) : cells d n k = AnomalousScaling.cellIndex d n k := by
  ext z
  simp only [cells, AnomalousScaling.cellIndex, cube, Set.mem_ofPred_eq,
    Homogenization.mem_openCubeSet_originCube_iff, Pi.zero_apply, sub_zero, abs_lt]
  exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith! [h.1], by linarith! [h.2]⟩,
    fun h ↦ ⟨by linarith! [h.1], by linarith! [h.2]⟩⟩

theorem haarO_eq : haarO d = AnomalousScaling.haarO d := rfl

theorem normalization_eq (e' : Vec d) (p : ℝ) :
    normalization e' p = AnomalousScaling.normalization e' p := rfl

end Bridge

end
end IntermittencyChallenge
end
