module

public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.harmonicCubeFun
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Series.Dirichlet
import Algsuperdiff.Section3.Cutoff.Limit

/-! Measurable L² representatives of the harmonic comparison fields. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem comparison_coeff_measurable (ν : ℝ) (m : ℤ) (x : Vec d) :
    Measurable (fun ω : ℤ → ShellField d ↦ coeffField ν m ω x) := by
  have ha : Measurable (coeffField (d := d) ν m) := by
    apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
    · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
      have he : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
          Cutoff.coefficientCutoff ν m := funext fun ω ↦ dite_eq_left ω.property
      rw [he]
      exact Cutoff.measurable_coefficientCutoff ν m
    · change Measurable (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField ν m ω.val)
      have he : (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField ν m ω.val) =
          fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) := by
        funext ω
        exact dite_eq_right ω.property
      rw [he]
      exact measurable_const
  exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
    (measurable_apply_entry x i j).comp ha

theorem harmonicCube_measurable_l2_representatives (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ξ : (ℤ → ShellField d) → Vec d) (hξ : Measurable ξ) :
    ∃ (F : (ℤ → ShellField d) → ScalarL2 (cube z m))
        (G : (ℤ → ShellField d) → VectorL2 (cube z m)),
      StronglyMeasurable F ∧ StronglyMeasurable G ∧ ∀ ω,
        (F ω : Vec d → ℝ) =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω (ξ ω) ∧
        (G ω : Vec d → Vec d) =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω (ξ ω) := by
  let := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let a := coeffField (d := d) M.nu m
  let he (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (a ω) (he ω) (ξ ω) 0
  have hc := (Model.shell_series_ae M).2
  have hw : StronglyMeasurable w := Model.stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos hU
    (fun ω ↦ a ω) (fun ω ↦ (hc ω m).1) (fun ω ↦ (hc ω m).2)
    (fun x _ ↦ comparison_coeff_measurable M.nu m x) he ξ hξ
  let B (i : Fin d) : ScalarL2 U := (Model.dirichletAffine hU (Pi.single i 1)).toScalarL2
  let A (ω : ℤ → ShellField d) := ∑ i, ξ ω i • B i
  have hB (i : Fin d) : (B i : Vec d → ℝ) =ᵐ[volume.restrict U] fun x ↦ x i := by
    filter_upwards [(Model.dirichletAffine hU (Pi.single i 1)).coeFn_toScalarL2] with x hx
    rw [hx]
    simp [Model.dirichletAffine, Pi.single_apply]
  have hA (ω : ℤ → ShellField d) : (A ω : Vec d → ℝ) =ᵐ[volume.restrict U] fun x ↦ vecDot (ξ ω) x := by
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun i ↦ ξ ω i • B i),
      ae_all_iff.2 hB, ae_all_iff.2 (fun i ↦ Lp.coeFn_smul (ξ ω i) (B i))]
      with x hx hBx hsmul
    rw [show A ω x = _ from hx]
    simp only [Finset.sum_apply, hsmul, Pi.smul_apply, smul_eq_mul, hBx, vecDot]
  let F (ω : ℤ → ShellField d) := A ω + ZeroTraceSobolev.toL2 (w ω)
  let G (ω : ℤ → ShellField d) := Lp.const 2 (volumeMeasureOn U) (ξ ω) +
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω))
  refine ⟨F, G, ?_, ?_, fun ω ↦ ⟨?_, ?_⟩⟩
  · have hm : StronglyMeasurable A := by
      apply Finset.stronglyMeasurable_fun_sum
      intro i _
      exact ((measurable_pi_apply i).comp hξ).stronglyMeasurable.smul
        (stronglyMeasurable_const (b := B i))
    exact hm.add (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)
  · exact ((Lp.constL 2 (volumeMeasureOn U) ℝ).continuous.comp_stronglyMeasurable
      hξ.stronglyMeasurable).add (hilbertVectorL2ToVectorL2.continuous.comp_stronglyMeasurable
        (ZeroTraceSobolev.gradient.continuous.comp_stronglyMeasurable hw))
  · filter_upwards [Lp.coeFn_add (A ω) (ZeroTraceSobolev.toL2 (w ω)), hA ω] with x hx ha
    change F ω x = vecDot (ξ ω) x + ZeroTraceSobolev.toL2 (w ω) x
    rw [show F ω x = _ from hx, Pi.add_apply, ha]
  · filter_upwards [Lp.coeFn_add (Lp.const 2 (volumeMeasureOn U) (ξ ω))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω))),
      Lp.coeFn_const 2 (volumeMeasureOn U) (ξ ω)] with x hx hconst
    change G ω x = ξ ω + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) x
    rw [show G ω x = _ from hx, Pi.add_apply, hconst]
    rfl

/-- Restricting a strongly measurable field in L² preserves its representatives. -/
theorem exists_measurable_restricted_l2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set (Vec d)} (hVU : V ⊆ U)
    (F : Ω → Lp E 2 (volumeMeasureOn U)) (hF : StronglyMeasurable F) :
    ∃ G : Ω → Lp E 2 (volumeMeasureOn V), StronglyMeasurable G ∧
      ∀ ω, (G ω : Vec d → E) =ᵐ[volumeMeasureOn V] F ω := by
  have hle : volumeMeasureOn V ≤ (1 : ℝ≥0∞) • volumeMeasureOn U := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hVU
  let R : Lp E 2 (volumeMeasureOn U) →L[ℝ] Lp E 2 (volumeMeasureOn V) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  exact ⟨fun ω ↦ R (F ω), R.continuous.comp_stronglyMeasurable hF,
    fun ω ↦ Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (F ω)⟩

end AZCondensed.Slopes
