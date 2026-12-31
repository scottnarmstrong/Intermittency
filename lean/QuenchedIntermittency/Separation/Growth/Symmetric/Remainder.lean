module

public import AnomalousScaling.Exports.ShellPolish
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_addShells
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_coord
import QuenchedIntermittency.Separation.CameronMartin.Shift
import AnomalousScaling.Root.Defs.ShellSigma
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # The sign symmetry of the remainder shells (`08-separation.tex:123-128`)

If the law of the shells is the law of `g + r`, with `g` centred Gaussian and `r` independent of
`g`, then the law of `r` is invariant under the change of sign of all shells. The characteristic
functions of finitely many values of `g + r` and of `g` are even, and that of `g` has no zero. -/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The law of a shell sequence is determined by the joint laws of finitely many point values. -/
private theorem qigrowD_ext {μ ν : Measure (ℤ → ShellField d)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ J : Finset (ℤ × Homogenization.Vec d × Fin d × Fin d),
      μ.map (fun ω ↦ J.restrict (qicm_coord · ω)) =
        ν.map fun ω ↦ J.restrict (qicm_coord · ω)) : μ = ν := by
  let κ (ω : ℤ → ShellField d) (t : ℤ × Homogenization.Vec d × Fin d × Fin d) := qicm_coord t ω
  have hκ : Measurable κ := Measurable.of_eval qicm_measurable_coord
  have hmap : μ.map κ = ν.map κ := by
    have hμ := isProjectiveLimit_map (X := qicm_coord) (P := μ) hκ.aemeasurable
    simp_rw [h] at hμ
    exact hμ.unique (isProjectiveLimit_map (X := qicm_coord) (P := ν) hκ.aemeasurable)
  have hle : (inferInstance : MeasurableSpace (ℤ → ShellField d)) ≤
      MeasurableSpace.comap κ inferInstance := by
    refine iSup_le fun k ↦ ?_
    refine (MeasurableSpace.comap_mono Root.shellMeasurableSpace_le_iSup_comap_eval).trans ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun x ↦ ?_
    rw [MeasurableSpace.comap_comp]
    let entries (z : ℤ × Homogenization.Vec d × Fin d × Fin d → ℝ) : Homogenization.Mat d :=
      fun i j ↦ z (k, x, i, j)
    have hentries : Measurable entries :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
    change MeasurableSpace.comap (entries ∘ κ) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hentries.comap_le
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hle s hs
  rw [← Measure.map_apply hκ ht, hmap, Measure.map_apply hκ ht]

/-- An independent Gaussian summand can be cancelled from the law of a shell sequence. -/
private theorem qigrowD_cancel {P R R' : Measure (ℤ → ShellField d)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] (hP : IsGaussianProcess qicm_coord P)
    (h : (P.prod R).map (fun p ↦ qicm_addShells p.1 p.2) =
      (P.prod R').map fun p ↦ qicm_addShells p.1 p.2) : R = R' := by
  refine qigrowD_ext fun J ↦ ?_
  set π := fun ω : ℤ → ShellField d ↦ J.restrict (qicm_coord · ω) with hπ
  have hπm : Measurable π :=
    (Finset.measurable_restrict J).comp (Measurable.of_eval qicm_measurable_coord)
  have hconv (Q : Measure (ℤ → ShellField d)) [IsProbabilityMeasure Q] :
      ((P.prod Q).map fun p ↦ qicm_addShells p.1 p.2).map π = P.map π ∗ Q.map π := by
    rw [Measure.map_map hπm qicm_measurable_addShells, Measure.conv,
      Measure.map_prod_map _ _ hπm hπm,
      Measure.map_map (by fun_prop) (hπm.prodMap hπm)]
    rfl
  have : IsGaussian (P.map π) := (hP.hasGaussianLaw J).isGaussian_map
  have : IsProbabilityMeasure (R.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (R'.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hL := congrArg (fun μ ↦ charFunDual (Measure.map π μ) L) h
  simp only [hconv, charFunDual_conv] at hL
  refine mul_left_cancel₀ ?_ hL
  rw [IsGaussian.charFunDual_eq]
  exact Complex.exp_ne_zero _

/-- **The remainder is symmetric.** If `M.P` is the law of `g + r` with `g` centred Gaussian of law
`Mg.P` and `r` independent of `g` of law `R`, then `R` is invariant under the change of sign of all
shells. -/
theorem qigrowD_map_negateSequence_remainder {M Mg : ABKModel d}
    (hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure)
    {R : Measure (ℤ → ShellField d)} [IsProbabilityMeasure R]
    (hM : M.P.toMeasure = (Mg.P.toMeasure.prod R).map fun p ↦ qicm_addShells p.1 p.2) :
    R.map ShellField.negateSequence = R := by
  have hN := ShellField.measurable_negateSequence (d := d)
  have hinv (M : ABKModel d) : M.P.toMeasure.map ShellField.negateSequence = M.P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have : IsProbabilityMeasure (R.map ShellField.negateSequence) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  refine qigrowD_cancel hg.1 ?_
  rw [← hM, ← hinv M, hM, Measure.map_map hN qicm_measurable_addShells]
  conv_lhs => rw [← hinv Mg]
  rw [Measure.map_prod_map _ _ hN hN, Measure.map_map qicm_measurable_addShells (hN.prodMap hN)]
  congr 1
  funext p k
  refine ShellField.ext fun x ↦ ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, qicm_addShells_apply,
    ShellField.negateSequence_apply, ShellField.negate_apply, neg_add]

end QuenchedIntermittency.Separation
