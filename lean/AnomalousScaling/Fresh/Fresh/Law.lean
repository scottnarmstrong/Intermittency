module

public import AnomalousScaling.Fresh.Shell.Displays
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Fresh.Shell.Average
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-!
# Measurability and symmetry of the fresh field

The law assertions of Theorem 3.7(a) follow from the finite one-shell splitting
and the completion of the shell σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Fresh

/-- The fresh matrix is measurable in the completed σ-algebra of the fresh shells
and has a symmetric law. -/
theorem freshMatrix_measurable_and_map_neg {d : ℕ} [NeZero d] (M : ABKModel d)
    (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) :
    Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
      Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
        Measure.map (freshMatrix M x l g D hD) M.P.toMeasure := by
  let U := cube_isDomain x l
  let S := Finset.Ioc (l - (g : ℤ)) l
  let A (j : ShellField d) := volumeAverageMat D (oneShellMatrix U j)
  let Y (ω : ℤ → ShellField d) :=
    (sigmaBar M (l - g))⁻¹ • ∑ k ∈ S, A (ω k)
  have hYcoord {mΩ : MeasurableSpace (ℤ → ShellField d)}
      (hcoord : ∀ k ∈ S, Measurable[mΩ] fun ω : ℤ → ShellField d ↦ ω k) :
      Measurable[mΩ] Y := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦ ?_
    have h := Finset.measurable_fun_sum S fun k hk ↦
      (measurable_average_oneShellMatrix U hD.1 hD.2.1 hD.2.2 i m).comp (hcoord k hk)
    simpa only [Y, A, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Function.comp_apply] using h.const_mul _
  have hY : Measurable Y := hYcoord fun k _ ↦ measurable_pi_apply k
  have hY' : Measurable[sigmaIoc M (l - g) l] Y := by
    refine hYcoord fun k hk ↦ measurable_iff_comap_le.2 ?_
    unfold sigmaIoc completion
    exact (le_iSup₂ (f := fun k (_ : k ∈ Set.Ioc (l - (g : ℤ)) l) ↦
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      k (Finset.mem_Ioc.1 hk)).trans le_sup_left
  have hsplit : freshMatrix M x l g D hD =ᵐ[M.P.toMeasure] Y :=
    (freshMatrix_eq_sum_oneShellMatrix M).mono fun ω hω ↦ hω x l g D hD
  constructor
  · intro s hs
    have hpre := hY' hs
    have hnull (t : Set (ℤ → ShellField d)) (ht : M.P.toMeasure t = 0) :
        MeasurableSet[sigmaIoc M (l - g) l] t :=
      (le_sup_right : MeasurableSpace.generateFrom {a | M.P.toMeasure a = 0} ≤
        sigmaIoc M (l - g) l) t (MeasurableSpace.measurableSet_generateFrom (show t ∈ {a | M.P.toMeasure a = 0} from ht))
    let T := freshMatrix M x l g D hD
    have hdiff : M.P.toMeasure {ω | T ω ≠ Y ω} = 0 :=
      ae_iff.1 (show ∀ᵐ ω ∂M.P.toMeasure, T ω = Y ω from hsplit)
    have hleft : M.P.toMeasure ((T ⁻¹' s) \ (Y ⁻¹' s)) = 0 :=
      measure_mono_null (by intro ω hω he; exact hω.2 (show Y ω ∈ s from he ▸ (show T ω ∈ s from hω.1))) hdiff
    have hright : M.P.toMeasure ((Y ⁻¹' s) \ (T ⁻¹' s)) = 0 :=
      measure_mono_null (by intro ω hω he; exact hω.2 (show T ω ∈ s from he.symm ▸ (show Y ω ∈ s from hω.1))) hdiff
    rw [show T ⁻¹' s = (Y ⁻¹' s \ (Y ⁻¹' s \ T ⁻¹' s)) ∪ (T ⁻¹' s \ Y ⁻¹' s)
      by ext ω; simp; tauto]
    exact (hpre.diff (hnull _ hright)).union (hnull _ hleft)
  · have hneg : ∀ j, A (ShellField.negate j) = -A j := by
      intro j
      ext i m
      simp only [A, volumeAverageMat, volumeAverage, oneShellMatrix_negate, Matrix.neg_apply,
        integral_neg, mul_neg]
    have hodd : (fun ω ↦ -Y ω) = Y ∘ ShellField.negateSequence := by
      funext ω
      simp only [Function.comp_apply, Y, ShellField.negateSequence_apply, hneg,
        Finset.sum_neg_distrib, smul_neg]
    have hinv : Measure.map (ShellField.negateSequence (d := d)) M.P.toMeasure = M.P.toMeasure :=
      congrArg ProbabilityMeasure.toMeasure M.J3.negation
    have hae : (fun ω ↦ -freshMatrix M x l g D hD ω) =ᵐ[M.P.toMeasure] (fun ω ↦ -Y ω) :=
      hsplit.mono fun _ h ↦ congrArg Neg.neg h
    rw [Measure.map_congr hae, Measure.map_congr hsplit, hodd,
      ← Measure.map_map hY ShellField.measurable_negateSequence, hinv]

end AnomalousScaling.Fresh
