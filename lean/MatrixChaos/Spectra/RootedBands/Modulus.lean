module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Spectra.RootedBands.Functional
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Separable.Radon1.Aligned
import MatrixChaos.Separable.Restart.Chaos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import MatrixChaos.Spectra.FlowSpace

/-! # Measurability of the flow and of the band modulus in `(ω, x)` (`12-spectra.tex:49`)

`Γ_s(x)` is measurable in `(ω, x)` for the augmented past at time `s`, and `Υ_i(x)` for the
augmented past at time `i + 1`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem contDiff_bandFlow (hE' : IsSmoothContVersion hX β E') {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => bandFlow σS2 σΩ2 β E' s t ω y hst
      (detOneFlow_det_ne_zero hE' s ω y) i j := by
  have hΓ (u : ℝ≥0) := contDiff_detOneFlow_apply hE' u ω
  have hinv := Separable.contDiff_radon_matrix_inv (hΓ s) (detOneFlow_det_ne_zero hE' s ω)
  simp only [bandFlow, Matrix.mul_apply]
  exact ContDiff.sum fun a _ => (hΓ t i a).mul (hinv a j)

theorem bandFlow_det_ne_zero (hE' : IsSmoothContVersion hX β E') {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    (bandFlow σS2 σΩ2 β E' s t ω y hst (detOneFlow_det_ne_zero hE' s ω y)).det ≠ 0 := by
  rw [bandFlow, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (detOneFlow_det_ne_zero hE' t ω y)
    (inv_ne_zero (detOneFlow_det_ne_zero hE' s ω y))

/-- The band modulus is the modulus functional of the band read at the rescaled sample points. -/
theorem bandModulus_eq_modulusFunctional (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (i : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    bandModulus hE' i ω x = modulusFunctional (3 * Real.sqrt d) fun p =>
      bandFlow σS2 σΩ2 β E' i (i + 1) ω
        (x + Real.exp (-((i : ℝ≥0) : ℝ)) • modulusPoint d p)
        (le_add_of_nonneg_right zero_le_one) (detOneFlow_det_ne_zero hE' i ω _) := by
  have hR : 0 < 3 * Real.sqrt d := by positivity
  unfold bandModulus
  rw [← NNReal.coe_natCast i]
  exact (modulusFunctional_eq_scaled hR (Real.exp_pos _)
    (fun a b => contDiff_bandFlow hE' (le_add_of_nonneg_right zero_le_one) ω a b)
    (fun y => bandFlow_det_ne_zero hE' (le_add_of_nonneg_right zero_le_one) ω y) x).symm

/-- A matrix field which is measurable at each point and has continuous entries is jointly
measurable. -/
private theorem measurable_of_continuous_matrix {S : Type*} [MeasurableSpace S]
    {F : S → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ s i j, Continuous fun y => F s y i j) (hm : ∀ y, Measurable fun s => F s y) :
    Measurable fun p : S × EuclideanSpace ℝ (Fin d) => F p.1 p.2 := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have h (y : EuclideanSpace ℝ (Fin d)) : StronglyMeasurable fun s => F s y i j :=
    (hm y).eval.eval.stronglyMeasurable
  exact ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y s => F s y i j) (fun s => hc s i j) h).comp_measurable measurable_swap).measurable

/-- The flow at time `s` is measurable in `(ω, x)` for the augmented past at any later time. -/
theorem measurable_detOneFlow_prod_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[(augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) t).prod
      inferInstance] (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        detOneFlow σS2 σΩ2 β E' s p.1 p.2) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hc (ω : Ω) (i j : Fin d) := (hE'.2.1 s ω i j).continuous
  have hm (x : EuclideanSpace ℝ (Fin d)) :=
    ((Separable.stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE'.1.2.2 s x).mono
      (Filtration.mono _ hst)).measurable
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) t
  exact (measurable_of_continuous_matrix hc hm).const_smul
    (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * s / 2))

/-- The band modulus is measurable in `(ω, x)` for the augmented past at the end of the band. -/
theorem measurable_bandModulus_prod_past (hd : 2 ≤ d) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) {t : ℝ≥0} (ht : (i : ℝ≥0) + 1 ≤ t) :
    Measurable[(augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) t).prod
      inferInstance] (fun p : Ω × EuclideanSpace ℝ (Fin d) => bandModulus hE' i p.1 p.2) := by
  have h₁ := measurable_detOneFlow_prod_past hk₀1 hE' ht
  have h₀ := measurable_detOneFlow_prod_past hk₀1 hE'
    ((le_add_of_nonneg_right zero_le_one).trans ht : (i : ℝ≥0) ≤ t)
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) t
  simp only [bandModulus_eq_modulusFunctional hd]
  refine (measurable_modulusFunctional (d := d) (3 * Real.sqrt d)).comp
    (Measurable.of_eval fun q => ?_)
  have hs : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      (p.1, p.2 + Real.exp (-((i : ℝ≥0) : ℝ)) • modulusPoint d q) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  exact gram_measurable_mul (h₁.comp hs) (measurable_matrix_inv (h₀.comp hs))

/-- Joint measurability of the band modulus on the ambient space. -/
theorem measurable_bandModulus (hd : 2 ≤ d) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => bandModulus hE' i p.1 p.2) :=
  (measurable_bandModulus_prod_past hd hk₀1 hE' i le_rfl).mono
    (sup_le_sup (MeasurableSpace.comap_mono (Filtration.le _ _)) le_rfl) le_rfl

theorem measurable_bandModulus_apply (hd : 2 ≤ d) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω => bandModulus hE' i ω x) := by
  have h := measurable_bandModulus hd hk₀1 hE' i
  generalize bandModulus hE' i = f at h ⊢
  exact h.comp (measurable_id.prodMk measurable_const)

end MatrixChaos.Spectra
