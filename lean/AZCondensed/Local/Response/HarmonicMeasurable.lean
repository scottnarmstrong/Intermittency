module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Local.Response.GradientRepresentative
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Solution.SlopeLinearity
import Algsuperdiff.Section3.Cutoff.Limit

/-! Joint measurability of the continuous harmonic representative with random loading. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

theorem measurable_coeffField_sample (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    convert Cutoff.measurable_coefficientCutoff (d := d) ν m using 1
    funext ω
    exact dite_eq_left ω.property
  · convert measurable_const (a := RegCoeffField.constRegCoeffField (ν • (1 : Mat d))) using 1
    funext ω
    exact dite_eq_right ω.property

/-- The jointly measurable interior representative of the harmonic Dirichlet
solution, allowing the affine slope to be measurable in the shells. -/
theorem harmCube_measurable_shrinkingAverageLimit (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ξ : (ℤ → ShellField d) → Vec d) (hξ : Measurable ξ) :
    Measurable (fun p : (ℤ → ShellField d) × cube z m ↦
      shrinkingAverageLimit (harmonicCubeFun M z m p.1 (ξ p.1)) p.2.1) := by
  let := neZero_of_model M
  let U := cube z m
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let a (ω : ℤ → ShellField d) : CoeffField d := coeffField M.nu m ω
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (a ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) (ξ ω) 0
  have hw : StronglyMeasurable w := Model.stronglyMeasurable_solutionZeroTrace_continuous
    M.nu_pos hU a (fun ω ↦ ((Model.shell_series_ae M).2 ω m).1)
    (fun ω ↦ ((Model.shell_series_ae M).2 ω m).2)
    (fun x _ ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_apply_entry x i j).comp (measurable_coeffField_sample M.nu m))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) ξ hξ
  let e (i : Fin d) : ScalarL2 U := (vecDot_memLp_cube (Pi.single i 1) z m).toLp _
  let A (ω : ℤ → ShellField d) : ScalarL2 U := ∑ i, ξ ω i • e i
  have hA : StronglyMeasurable A := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hξ).stronglyMeasurable.smul stronglyMeasurable_const
  let f (ω : ℤ → ShellField d) := A ω + ZeroTraceSobolev.toL2 (w ω)
  have hf : StronglyMeasurable f := hA.add (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)
  have he (ω : ℤ → ShellField d) : f ω =ᵐ[volume.restrict U] harmonicCubeFun M z m ω (ξ ω) := by
    have hb (i : Fin d) : e i =ᵐ[volume.restrict U] fun x ↦ x i := by
      simpa only [e, vecDot_single_left] using (vecDot_memLp_cube (Pi.single i 1) z m).coeFn_toLp
    have hAe := (Lp.coeFn_finsetSum Finset.univ (fun i ↦ ξ ω i • e i)).trans
      (eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul (ξ ω i) (e i))
    filter_upwards [Lp.coeFn_add (A ω) (ZeroTraceSobolev.toL2 (w ω)), hAe,
      ae_all_iff.2 hb] with x hx hAx hbx
    change f ω x = _ at hx ⊢
    rw [hx, Pi.add_apply]
    change A ω x = _ at hAx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hAx
    rw [hAx]
    simp only [hbx, harmonicCubeFun, solutionFun, w, a, vecDot]
    rfl
  convert measurable_shrinkingAverageLimit_L2 hU.1 f hf using 1
  funext p
  exact shrinkingAverageLimit_congr_ae_on hU.1 p.2.2 (he p.1).symm

end AZCondensed.Local.Response
