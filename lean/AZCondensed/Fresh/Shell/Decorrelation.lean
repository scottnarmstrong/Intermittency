module

public import AZCondensed.Frozen.Defs.PointRangeDependence
public import AZCondensed.Frozen.Defs.cube
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import AZCondensed.Fresh.Shell.Colouring
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-! # Finite-volume decorrelation of conditional shell expectations. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace AZCondensed.Fresh.Shell

variable {d : ℕ}

private theorem shellPointSigma_le (U : Set (Vec d)) :
    (⨆ y ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance)
      ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) := by
  refine iSup₂_le fun y _ ↦ Measurable.comap_le ?_
  exact (ShellField.continuous_eval y).measurable.comp (measurable_pi_apply 0)

private theorem measurable_translate_points (x : Vec d) (m : ℤ) :
    Measurable[
      (⨆ y ∈ cube x m, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance),
      (⨆ y ∈ cube 0 m, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance)]
      (ShellField.translateSequence x) := by
  apply Measurable.of_comap_le
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun y hy ↦ ?_
  have hy' : y + x ∈ cube x m := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem] at hy ⊢
    simpa [vadd_eq_add, add_comm y x, ← add_assoc] using hy
  have he : (fun ω : ℤ → ShellField d ↦ ω 0 y) ∘ ShellField.translateSequence x =
      fun ω ↦ ω 0 (y + x) := by
    funext ω
    rw [Function.comp_apply, ShellField.translateSequence_apply, ShellField.translate_apply]
  rw [he]
  exact le_iSup₂ (f := fun z (_ : z ∈ cube x m) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 z) inferInstance) (y + x) hy'

/-- Lemma 4.3 (local decorrelation). Centred square-integrable functions of the zero shell have
decorrelated finite-volume conditional expectations at the specified separation. -/
theorem integral_condExp_mul_translate_eq_zero (M : ABKModel d) (hrange : PointRangeDependence M)
    (f g : ShellField d → ℝ)
    (hf : MemLp (fun ω : ℤ → ShellField d ↦ f (ω 0)) 2 M.P.toMeasure)
    (hg : MemLp (fun ω : ℤ → ShellField d ↦ g (ω 0)) 2 M.P.toMeasure)
    (hf₀ : ∫ ω, f (ω 0) ∂M.P.toMeasure = 0) (hg₀ : ∫ ω, g (ω 0) ∂M.P.toMeasure = 0)
    (m : ℕ) (x : Vec d) (hx : (3 : ℝ) ^ m + Real.sqrt d ≤ ‖x‖) :
    let G := fun U : Set (Vec d) ↦ ⨆ y ∈ U,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance
    let fm := M.P.toMeasure[fun ω ↦ f (ω 0) | G (cube 0 (m : ℤ))]
    let gm := M.P.toMeasure[fun ω ↦ g (ω 0) | G (cube 0 (m : ℤ))]
    Integrable (fun ω ↦ fm ω * gm (ShellField.translateSequence x ω)) M.P.toMeasure ∧
      (∫ ω, fm ω * gm (ShellField.translateSequence x ω) ∂M.P.toMeasure) =
        (∫ ω, fm ω ∂M.P.toMeasure) * (∫ ω, gm ω ∂M.P.toMeasure) ∧
      (∫ ω, fm ω * gm (ShellField.translateSequence x ω) ∂M.P.toMeasure) = 0 := by
  intro G fm gm
  have hG : G (cube 0 (m : ℤ)) ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) :=
    shellPointSigma_le _
  have hsep : ∀ u ∈ cube (0 : Vec d) (m : ℤ), ∀ v ∈ cube x (m : ℤ),
      Real.sqrt d ≤ Book.Ch02.vecNorm (u - v) := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, (3 : ℝ) ^ m + Real.sqrt d ≤ |x i| := by
      by_contra! h
      exact (not_lt_of_ge hx) ((pi_norm_lt_iff (by positivity)).2
        fun i ↦ by simpa only [Real.norm_eq_abs] using h i)
    intro u hu v hv
    have hgap := cube_coord_gap hu hv i
    simp only [Pi.zero_apply, zero_sub, abs_neg, zpow_natCast] at hgap
    exact (by linarith only [hi, hgap] : Real.sqrt d ≤ |u i - v i|).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 (u - v)) i)
  have hopen (z : Vec d) : MeasurableSet (cube z (m : ℤ)) :=
    ((isOpen_openCubeSet _).vadd z).measurableSet
  have hind : Indep (G (cube 0 (m : ℤ))) (G (cube x (m : ℤ))) M.P.toMeasure := hrange _ _ (hopen 0) (hopen x) hsep
  have hfG : Measurable[G (cube 0 (m : ℤ))] fm := stronglyMeasurable_condExp.measurable
  have hgG : Measurable[G (cube 0 (m : ℤ))] gm := stronglyMeasurable_condExp.measurable
  have hgt : Measurable[G (cube x (m : ℤ))] (gm ∘ ShellField.translateSequence x) :=
    hgG.comp (measurable_translate_points x (m : ℤ))
  have hind' : IndepFun fm (gm ∘ ShellField.translateSequence x) M.P.toMeasure :=
    indep_of_indep_of_le hind hfG.comap_le hgt.comap_le
  have hpres : MeasurePreserving (ShellField.translateSequence x) M.P.toMeasure M.P.toMeasure :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hf₂ : MemLp fm 2 M.P.toMeasure := hf.condExp (by norm_num)
  have hg₂ : MemLp gm 2 M.P.toMeasure := hg.condExp (by norm_num)
  have hgt₂ := hg₂.comp_measurePreserving hpres
  have hfmean : (∫ ω, fm ω ∂M.P.toMeasure) = 0 :=
    (integral_condExp hG).trans hf₀
  have hgmean : (∫ ω, gm ω ∂M.P.toMeasure) = 0 :=
    (integral_condExp hG).trans hg₀
  have hgtmean : (∫ ω, gm (ShellField.translateSequence x ω) ∂M.P.toMeasure) =
      (∫ ω, gm ω ∂M.P.toMeasure) := by
    have h := integral_map (f := gm) hpres.measurable.aemeasurable (by
      rw [hpres.map_eq]
      exact hg₂.aestronglyMeasurable)
    rw [hpres.map_eq] at h
    exact h.symm
  have hfactor : (∫ ω, fm ω * gm (ShellField.translateSequence x ω) ∂M.P.toMeasure) =
      (∫ ω, fm ω ∂M.P.toMeasure) * (∫ ω, gm ω ∂M.P.toMeasure) := calc
    _ = (∫ ω, fm ω ∂M.P.toMeasure) *
        (∫ ω, gm (ShellField.translateSequence x ω) ∂M.P.toMeasure) :=
      hind'.integral_fun_mul_eq_mul_integral hf₂.aestronglyMeasurable hgt₂.aestronglyMeasurable
    _ = _ := by rw [hgtmean]
  exact ⟨hf₂.integrable_mul hgt₂, hfactor, by rw [hfactor, hfmean, hgmean, zero_mul]⟩

end AZCondensed.Fresh.Shell
