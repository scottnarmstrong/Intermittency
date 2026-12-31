module

public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
public import Mathlib.MeasureTheory.Function.EssSup
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability and derivatives of centered shell fields -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Provider.BadEvents
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem measurable_essSup_of_uncurry {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : Ω × X → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω ↦ essSup (fun x ↦ F (ω, x)) μ) := by
  apply measurable_of_Iic
  intro r
  let S := {p : Ω × X | r < F p}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hF
  have heq : (fun ω ↦ essSup (fun x ↦ F (ω, x)) μ) ⁻¹' Set.Iic r =
      (fun ω ↦ μ (Prod.mk ω ⁻¹' S)) ⁻¹' {0} := by
    ext ω
    change essSup (fun x ↦ F (ω, x)) μ ≤ r ↔ μ (Prod.mk ω ⁻¹' S) = 0
    rw [← show (∀ᵐ x ∂μ, F (ω, x) ≤ r) ↔ μ (Prod.mk ω ⁻¹' S) = 0 by
      simp only [ae_iff, not_le, S, Set.preimage_ofPred_eq]]
    exact ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans h,
      essSup_le_of_ae_le r⟩
  rw [heq]
  exact (measurable_measure_prodMk_left hS) (measurableSet_singleton 0)

/-- Centering subtracts a spatial constant, so the two derivatives are the
derivatives of the finite shell increment. -/
theorem centered_finiteShellIncrement_fderiv (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) :
    let H := fun x ↦ Cutoff.finiteShellIncrement ω m L x - coarseShellAverage z m L ω
    fderiv ℝ H = ShellField.deriv (shellIncrement ω m L) ∧
    fderiv ℝ (fderiv ℝ H) = ShellField.secondDeriv (shellIncrement ω m L) := by
  intro H
  have hH : fderiv ℝ H = ShellField.deriv (shellIncrement ω m L) := by
    funext x
    have hg := ((shellIncrement ω m L).hasFDerivAt x).sub_const (coarseShellAverage z m L ω)
    exact (show HasFDerivAt H _ x by simp only [H, ← shellIncrement_apply]; exact hg).fderiv
  refine ⟨hH, ?_⟩
  rw [hH]
  funext x
  exact ((shellIncrement ω m L).deriv_hasFDerivAt x).fderiv

private theorem measurable_shell_value_at (m L : ℤ) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      finiteShellIncrement p.1 m L p.2) := by
  let : SecondCountableTopology (Vec d) := by
    change SecondCountableTopology (Fin d → ℝ)
    infer_instance
  let : OpensMeasurableSpace (Vec d) := by
    change @OpensMeasurableSpace (Fin d → ℝ) inferInstance MeasurableSpace.pi
    infer_instance
  have h : Continuous (fun p : ShellField d × Vec d ↦ p.1 p.2) :=
    ContinuousEval.continuous_eval.comp
      (((continuous_subtype_val.comp continuous_fst).fst).prodMk continuous_snd)
  have he : (fun p : (ℤ → ShellField d) × Vec d ↦ finiteShellIncrement p.1 m L p.2) =
      fun p ↦ (shellIncrement p.1 m L) p.2 :=
    funext fun p ↦ (shellIncrement_apply p.1 m L p.2).symm
  rw [he]
  exact h.measurable.comp (((measurable_shellIncrement m L).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_centered_shell_field_at (z : Vec d) (m L : ℤ) (hmL : m ≤ L) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      finiteShellIncrement p.1 m L p.2 - coarseShellAverage z m L p.1) := by
  have hG := measurable_shell_value_at (d := d) m L
  have hGij (i j : Fin d) : Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      finiteShellIncrement p.1 m L p.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)
  have hA (i j : Fin d) : Measurable (fun ω : ℤ → ShellField d ↦ coarseShellAverage z m L ω i j) := by
    simp only [coarseShellAverage, min_eq_left hmL, volumeAverageMat, volumeAverage]
    exact ((hGij i j).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cube z m))).measurable.const_mul _
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.sub_apply]
  exact (hGij i j).sub ((hA i j).comp measurable_fst)

private theorem measurable_shell_path_at {E : Type*} [TopologicalSpace E] (m L : ℤ)
    {G : ShellField d → C(Vec d, E)} (hG : Continuous G)
    {N : E → ℝ≥0∞} (hN : Continuous N) :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦ N (G (shellIncrement p.1 m L) p.2)) := by
  let : SecondCountableTopology (Vec d) := by
    change SecondCountableTopology (Fin d → ℝ)
    infer_instance
  let : OpensMeasurableSpace (Vec d) := by
    change @OpensMeasurableSpace (Fin d → ℝ) inferInstance MeasurableSpace.pi
    infer_instance
  let : LocallyCompactSpace (Vec d) := by
    change LocallyCompactSpace (Fin d → ℝ)
    infer_instance
  let P (p : (ℤ → ShellField d) × Vec d) := (shellIncrement p.1 m L, p.2)
  have hP : Measurable P := ((measurable_shellIncrement m L).comp measurable_fst).prodMk measurable_snd
  have hpath : Continuous (fun p : ShellField d × Vec d ↦ G p.1 p.2) :=
    ContinuousEval.continuous_eval.comp ((hG.comp continuous_fst).prodMk continuous_snd)
  exact (hN.comp hpath).measurable.comp hP

private theorem measurable_cutoff_essSup (z : Vec d) (m : ℤ)
    (F : (ℤ → ShellField d) × Vec d → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun ω ↦ essSup (fun x ↦ F (ω, x)) (volume.restrict (cube z m))) := by
  have h : 0 < (volume (cube z m)).toReal := by rw [Prelim.volume_cube_toReal]; positivity
  let μ : Measure (Vec d) := volume.restrict (cube z m)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.1 h).2.ne
  exact @measurable_essSup_of_uncurry (ℤ → ShellField d) (Vec d) _ _ μ inferInstance F hF

/-- The spatial essential supremum of the centered cutoff is measurable. -/
theorem measurable_centered_shell_value_sup (z : Vec d) (m L : ℤ) (hmL : m ≤ L) :
    Measurable (fun ω : ℤ → ShellField d ↦ essSup (fun x ↦ ENNReal.ofReal
      (matrixOperatorNorm (finiteShellIncrement ω m L x - coarseShellAverage z m L ω)))
        (volume.restrict (cube z m))) := by
  let N := fun A : Mat d ↦ ENNReal.ofReal (matrixOperatorNorm A)
  have hN : Measurable N := (ENNReal.continuous_ofReal.comp
    ShellField.continuous_matrixOperatorNorm).measurable
  let F (p : (ℤ → ShellField d) × Vec d) :=
    N (finiteShellIncrement p.1 m L p.2 - coarseShellAverage z m L p.1)
  have hF : Measurable F := hN.comp (measurable_centered_shell_field_at z m L hmL)
  exact measurable_cutoff_essSup z m F hF

/-- The first-derivative essential supremum of the finite shell increment is measurable. -/
theorem measurable_centered_shell_derivative_sup (z : Vec d) (m L : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixDerivativeNorm ((shellIncrement ω m L).deriv x)))
        (volume.restrict (cube z m))) := by
  let F (p : (ℤ → ShellField d) × Vec d) := ENNReal.ofReal
    (ShellField.matrixDerivativeNorm ((shellIncrement p.1 m L).deriv p.2))
  have hF : Measurable F := measurable_shell_path_at m L (G := fun g : ShellField d ↦ g.deriv)
    continuous_subtype_val.snd.fst
    (ENNReal.continuous_ofReal.comp ShellField.matrixDerivativeNorm_continuous)
  exact measurable_cutoff_essSup z m F hF

/-- The second-derivative essential supremum of the finite shell increment is measurable. -/
theorem measurable_centered_shell_secondDerivative_sup (z : Vec d) (m L : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixSecondDerivativeNorm ((shellIncrement ω m L).secondDeriv x)))
        (volume.restrict (cube z m))) := by
  let F (p : (ℤ → ShellField d) × Vec d) := ENNReal.ofReal
    (ShellField.matrixSecondDerivativeNorm ((shellIncrement p.1 m L).secondDeriv p.2))
  have hF : Measurable F := measurable_shell_path_at m L (G := fun g : ShellField d ↦ g.secondDeriv)
    continuous_subtype_val.snd.snd
    (ENNReal.continuous_ofReal.comp ShellField.matrixSecondDerivativeNorm_continuous)
  exact measurable_cutoff_essSup z m F hF

end AZCondensed
