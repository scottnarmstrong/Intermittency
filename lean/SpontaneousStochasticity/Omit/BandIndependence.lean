module

public import SpontaneousStochasticity.Omit.SlopeLocality
import SpontaneousStochasticity.Compare.InterfaceSigma
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.Shell.Restrictions
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Independence of comparison slopes and base-cutoff gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory ProbabilityTheory Grad
open scoped InnerProductSpace

/-- At each spatial point, the product of two upper-band comparison slope
coordinates is independent of the inner product of two lower-cutoff
gradients. The lower fields may be specified by almost-sure versions. -/
theorem omission_slope_pairing_indep {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [SFinite η] (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀)
    (p q u v : ShellSequence d → HilbertVec d)
    (hp : ∃ f, @Measurable _ _ (Interfaces.Compare.comparisonUpperSigma d m h h₀) _ f ∧
      f =ᵐ[P.toMeasure] p)
    (hq : ∃ f, @Measurable _ _ (Interfaces.Compare.comparisonUpperSigma d m h h₀) _ f ∧
      f =ᵐ[P.toMeasure] q)
    (hu : ∃ f, @Measurable _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ f ∧
      f =ᵐ[P.toMeasure] u)
    (hv : ∃ f, @Measurable _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ f ∧
      f =ᵐ[P.toMeasure] v)
    (x : Vec d) (i j : Fin d) :
    let a := fun ω => (∫ y, shellRealization p ω y ∂η).toVec i *
      (∫ y, shellRealization q ω y ∂η).toVec j
    let b := fun ω => ⟪shellRealization u ω x, shellRealization v ω x⟫_ℝ
    IndepFun a b P.toMeasure := by
  intro a b
  obtain ⟨fp, hfp, hp⟩ := hp
  obtain ⟨fq, hfq, hq⟩ := hq
  obtain ⟨fu, hfu, hu⟩ := hu
  obtain ⟨fv, hfv, hv⟩ := hv
  let I := Set.Ioc (m + h₀) (m + h)
  let J := Set.Iic m
  have hI : Interfaces.Compare.comparisonUpperSigma d m h h₀ = shellIndexSigma I :=
    Compare.comparison_restrictionSigma_univ_eq_indexSigma _
  have hJ : Shell.lowerSigma m (Set.univ : Set (Vec d)) = shellIndexSigma J :=
    Compare.comparison_restrictionSigma_univ_eq_indexSigma _
  rw [hI] at hfp hfq
  rw [hJ] at hfu hfv
  have hi (k : Fin d) : Measurable (fun z : HilbertVec d => z.toVec k) :=
    (PiLp.continuous_apply 2 _ k).measurable
  let A (ω : ShellSequence d) := (∫ y, shellRealization fp ω y ∂η).toVec i *
    (∫ y, shellRealization fq ω y ∂η).toVec j
  let B (ω : ShellSequence d) := ⟪shellRealization fu ω x, shellRealization fv ω x⟫_ℝ
  have hA : @Measurable _ _ (shellIndexSigma I) _ A := by
    let : MeasurableSpace (ShellSequence d) := shellIndexSigma I
    exact ((hi i).comp (omission_shell_average_measurable I η fp hfp)).mul
      ((hi j).comp (omission_shell_average_measurable I η fq hfq))
  have hB : @Measurable _ _ (shellIndexSigma J) _ B := by
    let : MeasurableSpace (ShellSequence d) := shellIndexSigma J
    have hT := Compare.comparison_translate_measurable_shellIndex J x
    exact (hfu.comp hT).inner (hfv.comp hT)
  have hIJ : Disjoint I J := Set.disjoint_left.mpr fun k hk hk' =>
    (not_lt_of_ge (Set.mem_Iic.mp hk')) ((le_add_of_nonneg_right hh₀).trans_lt (Set.mem_Ioc.mp hk).1)
  have hM := indepFun_of_measurable_shellIndexSigma_of_disjoint
    (CoarseObservables.cutoffABKModel P hP ⟨1, zero_lt_one⟩) hIJ hA hB
  apply hM.congr
  · filter_upwards [omission_shell_average_congr hP η hp, omission_shell_average_congr hP η hq]
      with ω hpω hqω
    dsimp only [A, a]
    rw [hpω, hqω]
  · have hT := (Shell.measurePreserving_translate hP x).quasiMeasurePreserving
    filter_upwards [hT.ae_eq_comp hu, hT.ae_eq_comp hv] with ω huω hvω
    change ⟪fu (ShellField.translateSequence x ω), fv (ShellField.translateSequence x ω)⟫_ℝ =
      ⟪u (ShellField.translateSequence x ω), v (ShellField.translateSequence x ω)⟫_ℝ
    exact congrArg₂ (inner ℝ) huω hvω

end SpontaneousStochasticity.Omit
