module

public import SpontaneousStochasticity.Reinsert.LocalizedFlux
public import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Ergodic.ShellStationarity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Taking the expectation of the localized skew flux -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad
open scoped ENNReal

/-- A compactly supported weight of normalized average one half converts
a stationary expectation to twice its weighted spatial average. This is the
normalization used in sections/05-contraction.tex:352 and :358–360. -/
theorem reinsertion_weighted_stationary_average {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {f : ShellSequence d → ℝ} (hf : Integrable f P.toMeasure)
    {χ : Vec d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hmass : volumeAverage Q χ = 1 / 2) :
    (∫ ω, f ω ∂P.toMeasure) =
      2 * ∫ ω, volumeAverage Q (fun x => χ x * shellRealization f ω x) ∂P.toMeasure := by
  let μ := P.toMeasure
  let spatial : Measure (Vec d) := volume.restrict Q
  let : IsFiniteMeasure spatial := hQ.isFiniteMeasure_restrict_volume
  let g (ω : ShellSequence d × Vec d) := shellRealization f ω.1 ω.2
  have hχtop : MemLp χ ∞ spatial := hχ.memLp_top_of_hasCompactSupport hχc spatial
  have hχprod : MemLp (fun ω : ShellSequence d × Vec d => χ ω.2) ∞ (μ.prod spatial) :=
    hχtop.comp_measurePreserving measurePreserving_snd
  have hg : MemLp g 1 (μ.prod spatial) := memLp_shellRealization (memLp_one_iff_integrable.mpr hf) hP spatial
  have hi : Integrable (fun ω : ShellSequence d × Vec d => χ ω.2 * g ω) (μ.prod spatial) :=
    memLp_one_iff_integrable.mp (hχprod.fun_mul (r := 1) hg)
  have he (x : Vec d) : (∫ ω, shellRealization f ω x ∂μ) = ∫ ω, f ω ∂μ := by
    let T := Ergodic.shellLaw_measurePreserving_translate hP x
    have hm : AEStronglyMeasurable f
        (Measure.map (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x) μ) :=
      T.map_eq.symm ▸ hf.aestronglyMeasurable
    have hmap := integral_map T.measurable.aemeasurable hm
    rw [T.map_eq] at hmap
    exact hmap.symm
  change (∫ ω, f ω ∂μ) = 2 *
    ∫ ω, (volume Q).toReal⁻¹ * (∫ x, χ x * g (ω, x) ∂spatial) ∂μ
  rw [integral_const_mul, integral_integral_swap hi]
  simp_rw [g, integral_const_mul, he]
  rw [integral_mul_const, ← mul_assoc (volume Q).toReal⁻¹,
    show (volume Q).toReal⁻¹ * (∫ x, χ x ∂spatial) = 1 / 2 from hmass]
  ring

/-- The expected local cutoff identity in sections/05-contraction.tex:360
for a stationary skew field and locally realized gradients. -/
theorem reinsertion_expectation_localized_skew_flux {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (u v : ShellSequence d → H1Function Q)
    (F V : ShellSequence d → Vec d) (K : ShellSequence d → CoeffField d)
    (hK : ∀ x ω, K (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x ω) 0 = K ω x)
    (hreg : ∀ᵐ ω ∂P.toMeasure,
      (∀ i j, ContDiff ℝ 1 (fun x => K ω x i j)) ∧ (∀ x, (K ω x).transpose = -K ω x))
    (hgrad : ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict Q,
      (u ω).grad x = shellRealization F ω x ∧ (v ω).grad x = shellRealization V ω x)
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ Q) (hmass : volumeAverage Q χ = 1 / 2) :
    let f (ω : ShellSequence d) := vecDot (matVecMul (K ω 0) (F ω)) (V ω)
    Integrable f P.toMeasure →
    (∫ ω, f ω ∂P.toMeasure) =
      2 * ∫ ω, volumeAverage Q (fun x => vecDot
        (((u ω) x - volumeAverage Q (u ω).toFun) •
          (χ x • Interfaces.Blocksetup.blockColumnDivergence (K ω) x +
            matVecMul (K ω x).transpose (fun i => (fderiv ℝ χ x) (basisVec i))))
        ((v ω).grad x)) ∂P.toMeasure := by
  intro f hf
  rw [reinsertion_weighted_stationary_average hP hQ hf hχ.continuous hχc hmass]
  congr 1
  apply integral_congr_ae
  filter_upwards [hreg, hgrad] with ω ⟨hcont, hskew⟩ hω
  let c := volumeAverage Q (u ω).toFun
  have hl := reinsertion_localized_skew_flux hQ (u ω) (v ω) c χ hχ hχc hχU (K ω) hcont hskew
  apply congrArg ((volume Q).toReal⁻¹ * ·)
  refine Eq.trans ?_ hl
  apply integral_congr_ae
  filter_upwards [hω] with x ⟨hu, hv⟩
  rw [hu, hv]
  change χ x * vecDot (matVecMul
    (K (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x ω) 0)
    (shellRealization F ω x)) (shellRealization V ω x) = _
  rw [hK]

end SpontaneousStochasticity.Reinsert
