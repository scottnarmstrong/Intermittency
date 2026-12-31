module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
import AnomalousScaling.Model.BlockLinear.Linearity
public import Algsuperdiff.Section3.Cutoff.Control
import Algsuperdiff.Section3.Cutoff.Summability

/-!
# Resolving the two-level response into shell forcings

The band data are finite sums on the good lower-tail event. By linearity of
the solution in the forcing, the same expansion holds for the zero-trace corrections, including
`ψ = ∑_{L<k≤m} ψ_k` at AZ 09:500.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Shell forcing `j F` belongs to `L²` on a bounded cube for each `L²` vector field `F`. -/
theorem memLp_twoLevel_shell_mulVec {z : Vec d} {m : ℤ} (j : ShellField d)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (cube z m))) :
    MemLp (fun x ↦ matVecMul (j x) (F x)) 2 (volume.restrict (cube z m)) := by
  have hdom := cube_isDomain z m
  have : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have hj (i j' : Fin d) : MemLp (fun x ↦ j x i j') ⊤ (volume.restrict (cube z m)) := by
    have hc : Continuous (fun x ↦ j x i j') :=
      (continuous_apply j').comp ((continuous_apply i).comp j.contDiff_two.continuous)
    obtain ⟨C, hC⟩ := hdom.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hdom.1.measurableSet fun x hx ↦ hC x (subset_closure hx))
  refine memLp_pi_iff.2 fun i ↦ ?_
  exact memLp_finsetSum _ fun j' _ ↦
    (hj i j').fun_mul (r := 2) (memLp_pi_iff.1 hF j')

/-- Resolving the weak solution with a shell band as a finite sum of its single-shell responses. -/
theorem solutionZeroTrace_bandData_eq_shell_sum [NeZero d] (z : Vec d) (m : ℤ)
    {a : CoeffField d} (ha : IsUniformlyElliptic (cube z m) a)
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) {lo hi : ℤ} (hlo : lo ≤ hi)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (cube z m))) :
    solutionZeroTrace (cube z m) (cube_isDomain z m) a ha 0 (bandData ω lo hi z m hF) =
      ∑ k ∈ Finset.Ioc lo hi, solutionZeroTrace (cube z m) (cube_isDomain z m) a ha 0
        ((memLp_twoLevel_shell_mulVec (ω k) hF).toLp _) := by
  classical
  let f (k : ℤ) := (memLp_twoLevel_shell_mulVec (ω k) hF).toLp _
  have hband (x : Vec d) : shellBand ω lo hi x = ∑ k ∈ Finset.Ioc lo hi, ω k x := by
    simp only [shellBand, cutoffSum, dite_eq_left hω]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hlo,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hf : bandData ω lo hi z m hF = ∑ k ∈ Finset.Ioc lo hi, f k := by
    apply Lp.ext
    have hcoe : ∀ᵐ x ∂volume.restrict (cube z m), ∀ k, f k x = matVecMul (ω k x) (F x) :=
      ae_all_iff.2 fun k ↦ (memLp_twoLevel_shell_mulVec (ω k) hF).coeFn_toLp
    filter_upwards [MemLp.coeFn_toLp (memLp_shellBand_mulVec ω lo hi
      (cube_isDomain z m).2.1 (cube_isDomain z m).1.measurableSet hF),
      Lp.coeFn_fun_finsetSum (Finset.Ioc lo hi) f, hcoe] with x hx hsum hfk
    change bandData ω lo hi z m hF x = _ at hx
    rw [hx, hsum, hband]
    funext j
    simp only [matVecMul, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul, hfk]
    exact Finset.sum_comm
  rw [hf]
  exact map_sum (AddMonoidHom.mk' (solutionZeroTrace (cube z m) (cube_isDomain z m) a ha 0)
    fun g h ↦ by simpa only [one_smul, add_zero] using
      Model.solutionZeroTrace_smul_add (cube_isDomain z m) ha 1 0 0 g h) f _

/-- The upper-band expansion of `ψ` from AZ 09:500, almost surely. -/
theorem twoPsi_ae_eq_shell_sum (M : ABKModel d) (n L m : ℤ) (hLm : L ≤ m) (ξ : Vec d) :
    letI := neZero_of_model M
    let z := latticePt n (0 : Fin d → ℤ)
    let U := cube z m
    let a : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
    let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
    ∀ᵐ ω ∂M.P.toMeasure, twoPsi M n L m ω ξ =
      ∑ k ∈ Finset.Ioc L m, solutionZeroTrace U (cube_isDomain z m) a ha 0
        ((memLp_twoLevel_shell_mulVec (ω k) (memLp_two_const_cube z m ξ)).toLp _) := by
  intro z U a ha
  have := neZero_of_model M
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
  exact solutionZeroTrace_bandData_eq_shell_sum z m ha ω hω hLm (memLp_two_const_cube z m ξ)

end AnomalousScaling.TwoLevel
