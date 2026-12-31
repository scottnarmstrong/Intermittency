module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Spectra.RootedBands.Modulus
import MatrixChaos.Spectra.Brownian.Band
import MatrixChaos.Separable.Restart.FieldLaw
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.Law.NullSets
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Law and independence of the band modulus (`12-spectra.tex:49`)

`Υ_i(x)` is independent of the augmented past at time `i`, and its law depends neither on `(i, x)`
nor on the probability space. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The normalized field after one unit of time, read at the sample points. -/
private noncomputable def modulusOfField (d : ℕ) (σS2 σΩ2 β : ℝ)
    (f : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  modulusFunctional (3 * Real.sqrt d) fun p =>
    Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (1 : ℝ≥0) / 2) • f (1, modulusPoint d p)

private theorem measurable_modulusOfField : Measurable (modulusOfField d σS2 σΩ2 β) := by
  unfold modulusOfField
  exact (measurable_modulusFunctional _).comp (Measurable.of_eval fun p => by
    have h : Measurable fun f : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ =>
      f (1, modulusPoint d p) := measurable_pi_apply _
    exact h.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (1 : ℝ≥0) / 2)))

private theorem bandModulus_ae_eq (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (fun ω => bandModulus hE' i ω x) =ᵐ[P] modulusOfField d σS2 σΩ2 β ∘ fun ω p =>
      sepChaos (Separable.isSepNoise_restart hX i hk₀.1) β p.1
        (Real.exp ((i : ℝ≥0) : ℝ) • (x + Real.exp (-((i : ℝ≥0) : ℝ)) • p.2)) ω := by
  filter_upwards [ae_all_iff.2 fun p => bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' i 1
    (x + Real.exp (-((i : ℝ≥0) : ℝ)) • modulusPoint d p)] with ω hω
  rw [bandModulus_eq_modulusFunctional hd, Function.comp_apply, modulusOfField]
  congr 1
  funext p
  exact hω p

private theorem indep_of_ae_eq_comp {S T Ω : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → S} {g : S → T} {Z : Ω → T}
    (hF : Measurable F) (hind : Indep (MeasurableSpace.comap F inferInstance) 𝒢 P)
    (hZ : Measurable Z) (hg : Measurable g) (he : Z =ᵐ[P] g ∘ F) :
    Indep (MeasurableSpace.comap Z inferInstance) 𝒢 P :=
  indep_of_indep_of_le_left (Indep.sup_nullSets hind.symm).symm
    (measurable_sup_nullSets_of_ae_eq hF.comap_le hZ
      (hg.comp (Measurable.of_comap_le le_rfl)) he).comap_le

private theorem comp_reindex {Ω ι M T : Type*} (g : (ι → M) → T) (G F : Ω → ι → M)
    (r : (ι → M) → ι → M) (h : ∀ ω p, G ω p = r (F ω) p) : g ∘ G = (g ∘ r) ∘ F :=
  funext fun ω => congrArg g (funext (h ω))

/-- The band modulus at a point is independent of the augmented past at the start of the band. -/
theorem indep_bandModulus_past (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Indep (MeasurableSpace.comap (fun ω => bandModulus hE' i ω x) inferInstance)
      (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) i) P := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hr : Measurable fun (f : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) => f (p.1, x + Real.exp (-((i : ℝ≥0) : ℝ)) • p.2) :=
    Measurable.of_eval fun p => measurable_pi_apply _
  have hF : Measurable fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) =>
      sepChaos (Separable.isSepNoise_restart hX i hk₀.1) β p.1
        (Real.exp ((i : ℝ≥0) : ℝ) • p.2) ω :=
    Measurable.of_eval fun p => (sepChaos (Separable.isSepNoise_restart hX i hk₀.1) β p.1
      (Real.exp ((i : ℝ≥0) : ℝ) • p.2)).measurable
  have hind := Separable.indep_sepChaos_restart_past hX hk₀ hk₀1 β i
  have hg := (measurable_modulusOfField (d := d) (σS2 := σS2) (σΩ2 := σΩ2) (β := β)).comp hr
  have he := bandModulus_ae_eq hd hk₀ hk₀1 hE' i x
  exact indep_of_ae_eq_comp hF hind (measurable_bandModulus_apply hd hk₀1 hE' i x) hg
    (he.trans (.of_eq (comp_reindex _ _ _ _ fun _ _ => rfl)))

private theorem identDistrib_bandModulus_field (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀)
    (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => bandModulus hE' i ω x) (modulusOfField d σS2 σΩ2 β ∘ fun ω p =>
      sepChaos hX β p.1 p.2 ω) P P := by
  have he := bandModulus_ae_eq hd hk₀ hk₀1 hE' i x
  have h₁ := IdentDistrib.of_ae_eq (measurable_bandModulus_apply hd hk₀1 hE' i x).aemeasurable he
  have h₂ := (Separable.identDistrib_sepChaos_restart_center hX hk₀ β i x).comp
    (measurable_modulusOfField (d := d) (σS2 := σS2) (σΩ2 := σΩ2) (β := β))
  exact h₁.trans h₂

/-- The law of the band modulus is the same for all bands, points and probability spaces. -/
theorem identDistrib_bandModulus (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {hY : IsSepNoise P' Y σS2 σΩ2 k₀}
    {F' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (hF' : IsSmoothContVersion hY β F')
    (i j : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => bandModulus hE' i ω x) (fun ω => bandModulus hF' j ω y) P P' :=
  (identDistrib_bandModulus_field hd hk₀ hk₀1 hE' i x).trans
    (((Separable.identDistrib_sepChaos_field hX hY β).comp measurable_modulusOfField).trans
      (identDistrib_bandModulus_field hd hk₀ hk₀1 hF' j y).symm)

end MatrixChaos.Spectra
