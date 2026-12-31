module

public import AZCondensed.Defs.Interface.FreshTensorAt
import AZCondensed.Local.Response.GradientRepresentative
import AZCondensed.Local.Response.GradientDifferentiation
import AZCondensed.Local.Response.FreshMeasurable

/-! The pointwise version of the fresh tensor, with product measurability and
agreement with the weak gradient. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

namespace Local.Response

private noncomputable def freshGradientEntryL2 (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) (ω : ℤ → ShellField d) (i j : Fin d) : ScalarL2 (cube z m) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2
      (volumeMeasureOn (cube z m))) (hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m g ω (Pi.single j 1))))

theorem freshTensor_entry_memLp (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) (ω : ℤ → ShellField d) (i j : Fin d) :
    MemLp (fun x ↦ freshTensor M z m g ω x i j) 2 (volumeMeasureOn (cube z m)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m g ω (Pi.single j 1)))))

private theorem stronglyMeasurable_freshGradientEntryL2 (M : ABKModel d) (m : ℤ)
    (g : ℕ) (i j : Fin d) : StronglyMeasurable (fun ω ↦ freshGradientEntryL2 M 0 m g ω i j) :=
  (ContinuousLinearMap.continuous _).comp_stronglyMeasurable
    (hilbertVectorL2ToVectorL2.continuous.comp_stronglyMeasurable
      (ZeroTraceSobolev.gradient.continuous.comp_stronglyMeasurable
        (stronglyMeasurable_freshSolutionZeroTrace_centered M m g (Pi.single j 1))))

private theorem freshGradientEntryL2_ae (M : ABKModel d) (m : ℤ)
    (g : ℕ) (i j : Fin d) (ω : ℤ → ShellField d) :
    freshGradientEntryL2 M 0 m g ω i j =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      (fun x ↦ freshTensor M 0 m g ω x i j) :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem measurable_freshTensorAt_entry (M : ABKModel d) (m : ℤ) (g : ℕ) (i j : Fin d) :
    Measurable (fun p : (ℤ → ShellField d) × cube (0 : Vec d) m ↦ freshTensorAt M 0 m g p.1 p.2 i j) := by
  let Q := cube (0 : Vec d) m
  have hQ : IsOpen Q := (Model.cube_isDomain 0 m).1
  have : IsFiniteMeasure (volumeMeasureOn Q) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain 0 m).2.1.measure_lt_top.ne
  let f (ω : ℤ → ShellField d) := freshGradientEntryL2 M 0 m g ω i j
  have he (p : (ℤ → ShellField d) × Q) :
      freshTensorAt M 0 m g p.1 p.2 i j = shrinkingAverageLimit (f p.1) p.2.1 :=
    shrinkingAverageLimit_congr_ae_on hQ p.2.2 (freshGradientEntryL2_ae M m g i j p.1).symm
  simp_rw [he]
  exact measurable_shrinkingAverageLimit_L2 hQ f (stronglyMeasurable_freshGradientEntryL2 M m g i j)

/-- The pointwise fresh tensor is jointly measurable in the environment and
the observation point. -/
theorem measurable_freshTensorAt_centered (M : ABKModel d) (m : ℤ) (g : ℕ) :
    Measurable (fun p : (ℤ → ShellField d) × cube (0 : Vec d) m ↦ freshTensorAt M 0 m g p.1 p.2) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_freshTensorAt_entry M m g i j

/-- On the cube the pointwise fresh tensor represents the same weak gradient
as the field. -/
theorem freshTensorAt_ae_eq (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d) :
    ∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x := by
  have hU := Model.cube_isDomain z m
  have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have h := ae_all_iff.2 fun i : Fin d ↦ ae_all_iff.2 fun j : Fin d ↦
    shrinkingAverageLimit_ae_eq_on hU.1 ((freshTensor_entry_memLp M z m g ω i j).integrable one_le_two)
  filter_upwards [h] with x hx hU
  exact Matrix.ext fun i j ↦ hx i j

end Local.Response
end AZCondensed
