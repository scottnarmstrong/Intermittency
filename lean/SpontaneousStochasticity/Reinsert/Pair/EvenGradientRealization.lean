module

public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
import SpontaneousStochasticity.Reinsert.Pair.EvenAverage
import SpontaneousStochasticity.Reinsert.StationaryMollification

/-! # The even gradient as a difference from the neutral gradient -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Radial
open scoped ENNReal

/-- On one full-measure event, the half-sum of the two restored
gradients has the expected realization almost everywhere in space. -/
theorem reinsertion_half_gradient_realization {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (F G : ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
      shellRealization ((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) ω x =
        (1 / 2 : ℝ) • (shellRealization F ω x + shellRealization G ω x) := by
  have he : (⇑((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] (1 / 2 : ℝ) • ((⇑F : ShellSequence d → HilbertVec d) + ⇑G) :=
    (Lp.coeFn_smul (1 / 2 : ℝ) (F + G)).trans ((Lp.coeFn_add F G).fun_comp ((1 / 2 : ℝ) • ·))
  exact ae_ae_shellRealization_congr hP he

/-- The order-four even inverse can be read using the difference between
the half-average of restored correctors and the neutral corrector. -/
theorem reinsertion_even_mollified_difference {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ρ : Vec d → ℝ) (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (F G F₀ : ShellGradientL2 P) :
    let η := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
    [IsFiniteMeasure η] →
    let W (X : ShellGradientL2 P) (ω : ShellSequence d) := ∫ y, ρ y •
      (shellRealization X ω y - shellRealization F₀ ω y)
    W ((1 / 2 : ℝ) • (F + G)) =ᵐ[P.toMeasure] (1 / 2 : ℝ) • (W F + W G) := by
  intro η hη W
  let : IsFiniteMeasure η := hη
  have hAll := (reinsertion_weighted_kernel_on ρ hρ hρn MeasurableSet.univ (Set.subset_univ _)).2
  have hW (V : ShellGradientL2 P) (ω : ShellSequence d) :
      W V ω = ∫ y, shellRealization V ω y - shellRealization F₀ ω y ∂η := by
    rw [hAll, setIntegral_univ]
  have hi (V : ShellGradientL2 P) : ∀ᵐ ω ∂P.toMeasure, Integrable (shellRealization V ω) η :=
    (ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable V).measurable (Lp.memLp V) η).mono
      fun _ h => h.integrable (by norm_num)
  filter_upwards [reinsertion_average_half_add hP η F G, hi F, hi G, hi F₀,
    hi ((1 / 2 : ℝ) • (F + G))] with ω hav hF hG h₀ hA
  change W _ ω = (1 / 2 : ℝ) • (W F ω + W G ω)
  rw [hW, hW, hW, integral_sub hA h₀, integral_sub hF h₀, integral_sub hG h₀]
  change (∫ y, shellRealization ((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) ω y ∂η) = _ at hav
  rw [hav]
  let a := ∫ y, shellRealization F ω y ∂η
  let b := ∫ y, shellRealization G ω y ∂η
  let c := ∫ y, shellRealization F₀ ω y ∂η
  change (1 / 2 : ℝ) • (a + b) - c = (1 / 2 : ℝ) • ((a - c) + (b - c))
  rw [show (a - c) + (b - c) = (a + b) - (2 : ℝ) • c by rw [two_smul]; abel,
    smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end SpontaneousStochasticity.Reinsert
