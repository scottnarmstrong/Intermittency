module

public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Model.Law.Completion
import all AZCondensed.Model.Law.Completion
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
import Algsuperdiff.Section3.Cutoff.ShellIndependence
public import Algsuperdiff.Section3.Cutoff.Control
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Independence of the fresh derivative norm from the old-shell tilt. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MeasurableSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_measurable_sum (L m : ℤ) :
    Measurable[shellIndexSigma (d := d) (Set.Ioc L m)]
      (fun ω : ℤ → ShellField d ↦ ShellField.sum (Finset.Ioc L m) ω) := by
  let extend (ω : ℤ → ShellField d) (i : ℤ) :=
    if i ∈ Finset.Ioc L m then ω i else ShellField.zero d
  have he : Measurable[shellIndexSigma (d := d) (Set.Ioc L m)] extend := by
    change @Measurable (ℤ → ShellField d) (ℤ → ShellField d)
      (shellIndexSigma (Set.Ioc L m)) MeasurableSpace.pi extend
    refine @Measurable.of_eval _ _ _ (shellIndexSigma (Set.Ioc L m)) _ _ ?_
    intro i
    by_cases hi : i ∈ Finset.Ioc L m
    · simpa only [extend, ite_eq_left hi] using
        (measurable_shellCoordinate_shellIndexSigma (d := d)
          (I := Set.Ioc L m) (by simpa only [Finset.mem_Ioc, Set.mem_Ioc] using hi))
    · simpa only [extend, ite_eq_right hi] using measurable_const (a := ShellField.zero d)
  have hs := (Algsuperdiff.Section3.Provider.BadEvents.measurable_shellFieldSum
    (d := d) (Finset.Ioc L m)).comp he
  convert hs using 1
  funext ω
  apply ShellField.ext
  intro x
  simp only [Function.comp_apply, ShellField.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [extend, ite_eq_left hi]

/-- The normalized size of the finite fresh-shell increment, with the
zeroth, first and second derivative norms on the surrounding cube (the proof of Lemma 7.1). -/
@[expose] noncomputable def freshShellDerivativeNorm (M : ABKModel d) (z : Vec d) (L m : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  let K := ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
  (sigmaBar M L)⁻¹ * (localCubeControl m K +
    (3 : ℝ) ^ L * localCubeDerivNorm m K +
    (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m K)

private theorem measurable_freshShellDerivativeNorm_block (M : ABKModel d) (z : Vec d) (L m : ℤ) :
    Measurable[shellIndexSigma (d := d) (Set.Ioc L m)] (freshShellDerivativeNorm M z L m) := by
  let K := fun ω : ℤ → ShellField d ↦ ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
  have hK : Measurable[shellIndexSigma (d := d) (Set.Ioc L m)] K :=
    (ShellField.measurable_translate z).comp (shellB_measurable_sum L m)
  exact measurable_const.mul ((((measurable_localCubeControl m).comp hK).add
    (measurable_const.mul ((measurable_localCubeDerivNorm m).comp hK))).add
    (measurable_const.mul ((measurable_localCubeSecondDerivNorm m).comp hK)))

/-- The fresh derivative norm is measurable under the ambient shell law. -/
theorem measurable_freshShellDerivativeNorm (M : ABKModel d) (z : Vec d) (L m : ℤ) :
    Measurable (freshShellDerivativeNorm M z L m) :=
  (measurable_freshShellDerivativeNorm_block M z L m).mono (shellIndexSigma_le_borel _) le_rfl

private theorem shellB_lowerShellSigma_eq (M : ABKModel d) (L : ℤ) :
    lowerShellSigma M.P.toMeasure L = shellIndexSigma (Set.Iic L) ⊔
      generateFrom {s | M.P.toMeasure s = 0} := rfl

/-- A weight measurable for the augmented lower-shell sigma-field is
almost-everywhere measurable for the ambient law. -/
theorem aemeasurable_lowerShell_weight (M : ABKModel d) (L : ℤ)
    {ζ : (ℤ → ShellField d) → ℝ≥0∞}
    (hζ : Measurable[lowerShellSigma M.P.toMeasure L] ζ) : AEMeasurable ζ M.P.toMeasure := by
  apply NullMeasurable.aemeasurable
  intro s hs
  obtain ⟨t, ht, he⟩ := (show MeasurableSet[eventuallyMeasurableSpace
    (shellIndexSigma (d := d) (Set.Iic L)) (ae M.P.toMeasure)] (ζ ⁻¹' s) from by
      rw [← ambientCompletion_eq_eventuallyMeasurableSpace, ← shellB_lowerShellSigma_eq M L]
      exact hζ hs)
  exact ⟨t, shellIndexSigma_le_borel _ _ ht, he⟩

/-- Lemma 7.1 (fresh independence). The normalized value and two derivative norms of the finite
fresh-shell increment depend only on the fresh block, so the normalized lower-shell weight leaves
their moment unchanged. The local norms are written using the ABK cube norms of the translated and
rescaled shell field. -/
theorem fresh_norm_weighted_moment_eq (M : ABKModel d) (z : Vec d) (L m : ℤ)
    (q : ℝ) (ζ : (ℤ → ShellField d) → ℝ≥0∞)
    (hζ : Measurable[lowerShellSigma M.P.toMeasure L] ζ)
    (hmass : (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1) :
    (∫⁻ ω, ζ ω * (ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)) ^ (4 * q)
        ∂M.P.toMeasure) =
      ∫⁻ ω, (ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)) ^ (4 * q) ∂M.P.toMeasure := by
  let A := freshShellDerivativeNorm M z L m
  let μ := M.P.toMeasure
  have hA : Measurable[shellIndexSigma (d := d) (Set.Ioc L m)] A :=
    measurable_freshShellDerivativeNorm_block M z L m
  have hF := hA.ennreal_ofReal.pow_const (4 * q)
  have hsep : Disjoint (Set.Iic L) (Set.Ioc L m) :=
    Set.disjoint_left.mpr fun _ h h' ↦ (not_le_of_gt h'.1) h
  have hind := indep_ambientCompletion (indep_shellIndexSigma_of_disjoint M hsep)
  have hind' : Indep (shellIndexSigma (d := d) (Set.Iic L) ⊔
      generateFrom {s | μ s = 0}) (shellIndexSigma (d := d) (Set.Ioc L m)) μ :=
    indep_of_indep_of_le_right hind le_sup_left
  have hζ' := hζ
  rw [shellB_lowerShellSigma_eq M L] at hζ'
  have hIF := (IndepFun_iff_Indep ζ (fun ω ↦ (ENNReal.ofReal (A ω)) ^ (4 * q)) μ).mpr
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind' hζ'.comap_le) hF.comap_le)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (aemeasurable_lowerShell_weight M L hζ)
    (hF.mono (shellIndexSigma_le_borel _) le_rfl).aemeasurable hIF, hmass, one_mul]

end AZCondensed.Local
