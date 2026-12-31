module

public import AnomalousScaling.Weighted.BaseEvent.Events
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Separation.CameronMartin.Process
import AnomalousScaling.Exports.ShellPolish
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_addShells
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_coord

/-! # Cameron–Martin shifts of the shell sequence (`08-separation.tex:126`)

For a model `Mg` whose shell values form a centred Gaussian process and `X` in its Gaussian space,
adding the covariance sequence `F_k(x) = E[j_k(x) X]` to the shells changes the law `Mg.P` by the
density `exp (X - E[X²]/2)` (`qicm_map_addShells`).  A law with a Gaussian component is the law of
the sum of such a sequence and an independent one (`qicm_exists_gaussianComponent`). -/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

theorem qicm_addShells_apply (ω F : ℤ → ShellField d) (k : ℤ) (x : Vec d) :
    qicm_addShells ω F k x = ω k x + F k x := rfl

theorem qicm_measurable_coord (t : ℤ × Vec d × Fin d × Fin d) : Measurable (qicm_coord t) :=
  (ShellField.measurable_eval_entry _ _ _).comp (measurable_pi_apply _)

/-- Countably many point values form a measurable embedding of the shell sequences. -/
private theorem qicm_measurableEmbedding_values :
    MeasurableEmbedding fun (ω : ℤ → ShellField d) (t : ℤ × ℕ × Fin d × Fin d) ↦
      qicm_coord (t.1, denseSeq (Vec d) t.2.1, t.2.2) ω := by
  refine Measurable.measurableEmbedding (Measurable.of_eval fun t ↦ qicm_measurable_coord _)
    fun ω ω' h ↦ funext fun k ↦ ShellField.ext fun x ↦ ?_
  have : (fun y ↦ ω k y) = fun y ↦ ω' k y :=
    (denseRange_denseSeq (Vec d)).equalizer (ω k).1.1.continuous (ω' k).1.1.continuous
      (funext fun n ↦ by
        ext i j
        exact congrFun h (k, n, i, j))
  exact congrFun this x

theorem qicm_measurable_addShells :
    Measurable fun p : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ qicm_addShells p.1 p.2 := by
  refine qicm_measurableEmbedding_values.measurable_comp_iff.1 (Measurable.of_eval fun t ↦ ?_)
  exact ((qicm_measurable_coord _).comp measurable_fst).add
    ((qicm_measurable_coord _).comp measurable_snd)

/-- **Cameron–Martin for the shells.** Adding to the shells their covariances with `X` changes the
law by the density `exp (X - E[X²]/2)`. -/
theorem qicm_map_addShells (Mg : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure) {X : (ℤ → ShellField d) → ℝ}
    (hX : MemLp X 2 Mg.P.toMeasure)
    (hXg : hX.toLp X ∈ qicm_gaussianSpace qicm_coord Mg.P.toMeasure) {F : ℤ → ShellField d}
    (hF : ∀ k x i j, F k x i j = ∫ ω, ω k x i j * X ω ∂Mg.P.toMeasure) :
    Mg.P.toMeasure.map (fun ω ↦ qicm_addShells ω F)
      = Mg.P.toMeasure.withDensity (qicm_density X Mg.P.toMeasure) := by
  have h := qicm_map_add_covariance hg.1 hg.2 qicm_measurable_coord hX hXg
  have hcoord : Measurable fun (ω : ℤ → ShellField d) t ↦ qicm_coord t ω :=
    Measurable.of_eval qicm_measurable_coord
  have hadd : Measurable fun ω : ℤ → ShellField d ↦ qicm_addShells ω F :=
    qicm_measurable_addShells.comp (measurable_id.prodMk measurable_const)
  have h1 : (fun (ω : ℤ → ShellField d) (t : ℤ × Vec d × Fin d × Fin d) ↦
        qicm_coord t ω + ∫ ω', qicm_coord t ω' * X ω' ∂Mg.P.toMeasure)
      = (fun (ω : ℤ → ShellField d) (t : ℤ × Vec d × Fin d × Fin d) ↦ qicm_coord t ω)
          ∘ fun ω ↦ qicm_addShells ω F := by
    funext ω t
    change _ = ω t.1 t.2.1 t.2.2.1 t.2.2.2 + F t.1 t.2.1 t.2.2.1 t.2.2.2
    rw [hF]
    rfl
  rw [h1, ← Measure.map_map hcoord hadd] at h
  set res : (ℤ × Vec d × Fin d × Fin d → ℝ) → (ℤ × ℕ × Fin d × Fin d → ℝ) :=
    fun z t ↦ z (t.1, denseSeq (Vec d) t.2.1, t.2.2) with hresdef
  have hres : Measurable res := Measurable.of_eval fun t ↦ measurable_pi_apply _
  have h2 := congrArg (Measure.map res) h
  rw [Measure.map_map hres hcoord, Measure.map_map hres hcoord] at h2
  have hE := qicm_measurableEmbedding_values (d := d)
  rw [← hE.comap_map (Mg.P.toMeasure.map fun ω ↦ qicm_addShells ω F),
    ← hE.comap_map (Mg.P.toMeasure.withDensity (qicm_density X Mg.P.toMeasure))]
  exact congrArg _ h2

/-- The Gaussian component of `M.P` on the shell space: `M.P` is the law of `g + r` with `g`, `r`
independent, `g` of law `Mg.P`. -/
theorem qicm_exists_gaussianComponent {M : ABKModel d} {γ cG : ℝ}
    (h : HasGaussianComponent M γ cG) :
    ∃ Mg : ABKModel d, IsShellModel Mg γ cG ∧ IsRotationInvariant Mg ∧
      IsCentredGaussianProcess qicm_coord Mg.P.toMeasure ∧
      ∃ R : Measure (ℤ → ShellField d), IsProbabilityMeasure R ∧
        M.P.toMeasure = (Mg.P.toMeasure.prod R).map fun p ↦ qicm_addShells p.1 p.2 := by
  obtain ⟨Ω', _, P', _, j, g, r, -, hgm, hrm, hj, hsum, hind, hgauss, Mg, hMg, hS, hR⟩ := h
  have hcoord : ∀ I : Finset (ℤ × Vec d × Fin d × Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ I.restrict (qicm_coord · ω) := fun I ↦
    (Finset.measurable_restrict I).comp (Measurable.of_eval qicm_measurable_coord)
  have hlaw : ∀ I : Finset (ℤ × Vec d × Fin d × Fin d),
      Mg.P.toMeasure.map (fun ω ↦ I.restrict (qicm_coord · ω))
        = P'.map fun ω' ↦ I.restrict (qicm_coord · (g ω')) := fun I ↦ by
    rw [hMg, Measure.map_map (hcoord I) hgm]
    rfl
  refine ⟨Mg, hS, hR, ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩, P'.map r,
    ⟨by rw [Measure.map_apply hrm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  · refine { aemeasurable := (hcoord I).aemeasurable, isGaussian_map := ?_ }
    rw [hlaw I]
    exact (hgauss.1.hasGaussianLaw I).isGaussian_map
  · rw [hMg, integral_map hgm.aemeasurable (qicm_measurable_coord t).aestronglyMeasurable]
    exact hgauss.2 t
  · have hjg : j = fun ω' ↦ qicm_addShells (g ω') (r ω') :=
      funext fun ω' ↦ funext fun k ↦ ShellField.ext fun x ↦ hsum ω' k x
    rw [← hj, hMg, ← (indepFun_iff_map_prod_eq_prod_map_map hgm.aemeasurable
        hrm.aemeasurable).1 hind,
      Measure.map_map qicm_measurable_addShells (hgm.prodMk hrm), hjg]
    rfl

end QuenchedIntermittency.Separation
