module

public import SpontaneousStochasticity.Shell.Restrictions
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The whole-space shell observation σ-algebra -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Filter Homogenization MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

private theorem comparison_measurable_derivative_eval {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {d : ℕ}
    [MeasurableSpace (Vec d →L[ℝ] E)] [BorelSpace (Vec d →L[ℝ] E)]
    {f : Ω → Vec d → E} {D : Ω → Vec d → Vec d →L[ℝ] E}
    (hd : ∀ ω x, HasFDerivAt (f ω) (D ω x) x)
    (hm : ∀ x, Measurable fun ω => f ω x) (x : Vec d) :
    Measurable (fun ω => D ω x) := by
  let e := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin d)
  have he : Measurable (fun ω => e (D ω x)) := by
    refine Measurable.of_eval fun i => ?_
    let v : Vec d := Pi.single i 1
    change Measurable (fun ω => D ω x v)
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hne (n : ℕ) : t n ≠ 0 := by dsimp [t]; positivity
    let g (n : ℕ) (ω : Ω) : E := (t n)⁻¹ • (f ω (x + t n • v) - f ω x)
    have hg (n : ℕ) : Measurable (g n) :=
      ((hm (x + t n • v)).sub (hm x)).const_smul (t n)⁻¹
    refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun ω => ?_)
    have hinner : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have houter : HasFDerivAt (f ω) (D ω x) ((fun r : ℝ => x + r • v) 0) := by
      simpa only [zero_smul, add_zero] using hd ω x
    have hline : HasDerivAt (fun r : ℝ => f ω (x + r • v)) (D ω x v) 0 :=
      houter.comp_hasDerivAt 0 hinner
    have ht' : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hne⟩
    simpa only [Function.comp_def, slope, sub_zero, zero_smul, add_zero, vsub_eq_sub, g] using
      (hasDerivAt_iff_tendsto_slope.1 hline).comp ht'
  simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.measurable.comp he

private theorem comparison_measurable_shell_of_evals {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (j : Ω → ShellField d) (hj : ∀ x : Vec d, Measurable fun ω => j ω x) : Measurable j := by
  let D := Vec d →L[ℝ] Mat d
  let DD := Vec d →L[ℝ] D
  let : NormedAddCommGroup D := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ D := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup DD := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ DD := ContinuousLinearMap.toNormedSpace
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let bMat : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := bMat
  let mD : MeasurableSpace D := borel D
  let : MeasurableSpace D := mD
  have bD : BorelSpace D := ⟨rfl⟩
  have sD : SecondCountableTopology D :=
    (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := Mat d) (Fin d)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology D := sD
  let mDD : MeasurableSpace DD := borel DD
  let : MeasurableSpace DD := mDD
  have bDD : BorelSpace DD := ⟨rfl⟩
  have sDP : SecondCountableTopology (Fin d → D) :=
    TopologicalSpace.secondCountableTopology_iInf fun i =>
      @TopologicalSpace.secondCountableTopology_induced (Fin d → D) D _ sD (fun f => f i)
  have sDD : SecondCountableTopology DD :=
    @Homeomorph.secondCountableTopology DD (Fin d → D) _ _ sDP
      (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := D) (Fin d)).toHomeomorph
  let : SecondCountableTopology DD := sDD
  have hd : ∀ x, @Measurable _ D _ mD (fun ω => (j ω).deriv x) := by
    intro x
    exact @comparison_measurable_derivative_eval Ω (Mat d) _ _ _ _ bMat _ d mD bD _ _
      (fun ω y => (j ω).hasFDerivAt y) hj x
  have hdd : ∀ x, @Measurable _ DD _ mDD (fun ω => (j ω).secondDeriv x) := by
    intro x
    exact @comparison_measurable_derivative_eval Ω D _ _ _ mD bD sD d mDD bDD _ _
      (fun ω y => (j ω).deriv_hasFDerivAt y) hd x
  rw [BorelSpace.measurable_eq (α := ShellField d)]
  have hb : borel (ShellField d) =
      (borel (ShellAmbient d)).comap (fun x : ShellField d => x.val) := by
    exact borel_comap
  rw [hb]
  apply measurable_comap_iff.mpr
  have hm₀ : Measurable (fun ω => (j ω).val.1) :=
    ContinuousMap.measurable_iff_eval.mpr hj
  have hm₁ : Measurable (fun ω => (j ω).deriv : Ω → C(Vec d, D)) :=
    (@ContinuousMap.measurable_iff_eval (Vec d) D _ _ _ sD _ _ mD bD Ω _ _).mpr hd
  have hm₂ : Measurable (fun ω => (j ω).secondDeriv : Ω → C(Vec d, DD)) :=
    (@ContinuousMap.measurable_iff_eval (Vec d) DD _ _ _ sDD _ _ mDD bDD Ω _ _).mpr hdd
  have hm : Measurable (fun ω => ((j ω).val.1, ((j ω).deriv, (j ω).secondDeriv))) :=
    hm₀.prodMk (hm₁.prodMk hm₂)
  let : SecondCountableTopology C(Vec d, Mat d) := inferInstance
  let : SecondCountableTopology C(Vec d, D) := inferInstance
  let : SecondCountableTopology C(Vec d, DD) := inferInstance
  have hle : borel (C(Vec d, Mat d) × (C(Vec d, D) × C(Vec d, DD))) ≤ _ :=
    OpensMeasurableSpace.borel_le
  exact hm.mono le_rfl hle

/-- Whole-space evaluations determine the shell and its stored derivatives. -/
theorem comparison_restrictionSigma_univ_eq_indexSigma {d : ℕ} (I : Set ℤ) :
    Shell.restrictionSigma (d := d) I Set.univ = shellIndexSigma I := by
  apply le_antisymm
  · rw [Shell.restrictionSigma_eq_iSup]
    refine iSup_le fun n => iSup_le fun hn => iSup_le fun x => iSup_le fun _ => ?_
    exact ((ShellField.measurable_eval x).comp
      (measurable_shellCoordinate_shellIndexSigma hn)).comap_le
  · rw [shellIndexSigma, Algsuperdiff.Probability.indexSigma]
    refine iSup_le fun n => iSup_le fun hn => ?_
    let : MeasurableSpace (ShellSequence d) := Shell.restrictionSigma I Set.univ
    have h : Measurable (fun ω : ShellSequence d => ω n) := by
      apply comparison_measurable_shell_of_evals
      intro x
      exact (measurable_pi_apply (X := fun _ => Mat d) (⟨n, hn⟩, ⟨x, Set.mem_univ _⟩)).comp
        (comap_measurable (fun (ω : ShellSequence d) (q : I × (Set.univ : Set (Vec d))) =>
          ω q.1 q.2))
    exact h.comap_le

end SpontaneousStochasticity.Compare
