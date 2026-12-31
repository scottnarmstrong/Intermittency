module

public import SpontaneousStochasticity.Shell.WindowIndependence
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Fourth.Average
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CoarseObservables.LocalCutoff

/-! # The bad-cell average in a separated family of translates -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions

/-- Translating the sample pulls a local observable back to the
corresponding translated window. -/
theorem localBlock_translate_lowerSigma {d : ℕ} (m : ℤ) (W : Set (Vec d)) (z : Vec d) :
    @Measurable _ _ (Shell.lowerSigma m ((fun x => x + z) '' W)) (Shell.lowerSigma m W)
      (ShellField.translateSequence z) := by
  let V := (fun x => x + z) '' W
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m V
  change @Measurable _ _ (Shell.lowerSigma m V)
    (MeasurableSpace.comap (fun (ω : ShellSequence d) (p : Set.Iic m × W) => ω p.1 p.2)
      MeasurableSpace.pi) (ShellField.translateSequence z)
  rw [measurable_comap_iff]
  apply Measurable.of_eval
  intro p
  let e (ω : ShellSequence d) (q : Set.Iic m × V) := ω q.1 q.2
  let q : Set.Iic m × V := (p.1, ⟨p.2.1 + z, ⟨p.2.1, p.2.2, rfl⟩⟩)
  have he : Measurable e := comap_measurable e
  have hh := (measurable_pi_apply (X := fun _ => Mat d) q).comp he
  exact hh

/-- The bad-cell fourth-norm estimate on one separated color class in
sections/05-contraction.tex:488–492. Locality and translation invariance
provide the joint independence and identical laws of the event-variable
pairs before the fourth-moment inequality is applied. -/
theorem localBlock_badTranslatedAverage_le {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {ι : Type*} [Fintype ι] (i₀ : ι) (m : ℤ) {R : ℝ} (hR : 0 < R) (z : ι → Vec d)
    (hsep : Pairwise fun i j =>
      ∀ ⦃x y⦄, x ∈ openCube (z i) R → y ∈ openCube (z j) R →
        Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y))
    (Y : ShellSequence d → ℝ) (G : Set (ShellSequence d))
    (hY : @Measurable _ ℝ (Shell.lowerSigma m (openCube 0 R)) _ Y)
    (hG : @MeasurableSet _ (Shell.lowerSigma m (openCube 0 R)) G)
    (h4 : MemLp Y 4 P.toMeasure) :
    let T := fun i => ShellField.translateSequence (z i)
    let Yz := fun i => Y ∘ T i
    let Gz := fun i => T i ⁻¹' G
    lpNorm (fun ω => (∑ i, (Gz i)ᶜ.indicator (Yz i) ω) / (Fintype.card ι : ℝ)) 4 P.toMeasure ≤
      ((P.toMeasure.real Gᶜ) ^ (3 / 4 : ℝ) +
        3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ)) * lpNorm Y 4 P.toMeasure := by
  intro T Yz Gz
  let W := openCube (0 : Vec d) R
  let V (i : ι) := openCube (z i) R
  have hTm (i : ι) : @Measurable _ _ (Shell.lowerSigma m (V i)) (Shell.lowerSigma m W) (T i) := by
    have hh := localBlock_translate_lowerSigma m W (z i)
    rwa [CoarseObservables.localCutoff_translate_openCube, zero_add] at hh
  let F (ω : ShellSequence d) := (Y ω, G.indicator (fun _ => (1 : ℝ)) ω)
  let Fz (i : ι) (ω : ShellSequence d) := (Yz i ω, (Gz i).indicator (fun _ => (1 : ℝ)) ω)
  have hF : @Measurable _ _ (Shell.lowerSigma m W) _ F :=
    hY.prodMk (measurable_const.indicator hG)
  have hFa : Measurable F := hF.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hEq (i : ι) : Fz i = F ∘ T i := by
    funext ω
    have h : (Gz i).indicator (fun _ => (1 : ℝ)) ω = G.indicator (fun _ => (1 : ℝ)) (T i ω) := by
      by_cases hg : T i ω ∈ G
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show ω ∈ Gz i from hg)]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (show ω ∉ Gz i from hg)]
    exact Prod.ext rfl h
  have hInd : iIndepFun Fz P.toMeasure := by
    rw [iIndepFun_iff_iIndep (fun _ => inferInstance)]
    apply iIndep_of_iIndep_of_le (m₂ := fun i => Shell.lowerSigma m (V i)) ?_ ?_
    · apply Shell.iIndep_lowerSigma_of_separated hP m V _ hsep
      intro i
      change MeasurableSet (openCube (z i) R)
      rw [Classical.openCube_eq_supBall _ hR]
      exact measurableSet_ball
    intro i
    rw [hEq i]
    exact (hF.comp (hTm i)).comap_le
  have hTp (i : ι) : MeasurePreserving (T i) P.toMeasure P.toMeasure :=
    Shell.measurePreserving_translate hP (z i)
  have hID (i : ι) : IdentDistrib (Fz i) F P.toMeasure P.toMeasure := by
    rw [hEq i]
    refine ⟨(hFa.comp (hTp i).measurable).aemeasurable, hFa.aemeasurable, ?_⟩
    rw [← Measure.map_map hFa (hTp i).measurable, (hTp i).map_eq]
  have h4z : MemLp (Yz i₀) 4 P.toMeasure := h4.comp_measurePreserving (hTp i₀)
  have hb := Fourth.iid_fourth_bad_average_le Yz Gz i₀ hInd
    (fun i => (hID i).trans (hID i₀).symm) h4z
  have hg : MeasurableSet G := Shell.restrictionSigma_le_ambient _ _ _ hG
  have hprob : P.toMeasure.real (Gz i₀)ᶜ = P.toMeasure.real Gᶜ := by
    rw [measureReal_def, measureReal_def]
    congr 1
    change P.toMeasure (T i₀ ⁻¹' Gᶜ) = _
    exact (hTp i₀).measure_preimage hg.compl.nullMeasurableSet
  have hYID : IdentDistrib (Yz i₀) Y P.toMeasure P.toMeasure :=
    (hID i₀).comp measurable_fst
  have hy := congrArg ENNReal.toReal (hYID.eLpNorm_eq (p := 4))
  rw [toReal_eLpNorm, toReal_eLpNorm] at hy
  rwa [hprob, hy] at hb

end SpontaneousStochasticity.LocalBlock
