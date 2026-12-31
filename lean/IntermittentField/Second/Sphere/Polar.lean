module

public import IntermittentField.Frozen.Defs.sphereProb
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar factorization on `ℝ^d` (`sections/10-second.tex:134-138`)

`scsph_polar`: for `g` continuous on the unit sphere and `h` with `h(|p|)` integrable on `ℝ^d`,
`∫ g(p/|p|) h(|p|) dp = (∫ g dσ) · ∫ h(|p|) dp`, `σ = sphereProb d`.  It rests on Mathlib's polar
coordinates `homeomorphUnitSphereProd` (which send Lebesgue measure to `toSphere ⊗ r^{d-1}dr`).
-/

public section

open MeasureTheory Metric Set Module
open scoped Topology

namespace IntermittentField

variable {d : ℕ}

/-- Integrals over `ℝ^d` of a function of `(p/|p|, |p|)` are integrals over the polar product. -/
private theorem scsph_polar_aux (hd : 0 < d) (ψ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
    Ioi (0 : ℝ) → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      F x.1 = ψ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x)) :
    (Integrable F ↔ Integrable ψ ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
      (Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)))) ∧
    ∫ x, F x = ∫ q, ψ q ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
      (Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))) := by
  have : NeZero d := ⟨hd.ne'⟩
  have mp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hFψ : F ∘ ((↑) : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) → _) =
      ψ ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) := funext hF
  constructor
  · have h0 : Integrable F (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔
        IntegrableOn F {0}ᶜ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [IntegrableOn, restrict_compl_singleton]
    rw [h0, integrableOn_iff_comap_subtypeVal (by measurability), hFψ, mp.integrable_comp_emb hemb]
  · calc ∫ x, F x = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), F x.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (↑)) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F,
            restrict_compl_singleton]
      _ = _ := by
          rw [show (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) => F x.1) =
            ψ ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) from hFψ]
          exact mp.integral_comp hemb ψ

/-- **Polar factorization.** For `g` continuous on the unit sphere and `p ↦ h ‖p‖` integrable,
`p ↦ g(p/|p|) h(|p|)` is integrable and its integral is `(∫ g dσ) · ∫ h(|p|) dp`. -/
theorem scsph_polar (hd : 0 < d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) {h : ℝ → ℝ}
    (hh : Integrable (fun p : EuclideanSpace ℝ (Fin d) => h ‖p‖)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) => g (‖p‖⁻¹ • p) * h ‖p‖) ∧
    ∫ p : EuclideanSpace ℝ (Fin d), g (‖p‖⁻¹ • p) * h ‖p‖ =
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ξ.1 ∂sphereProb d) *
        ∫ p : EuclideanSpace ℝ (Fin d), h ‖p‖ := by
  have : NeZero d := ⟨hd.ne'⟩
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume with hμ
  set ν := Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
  have hgc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => g ξ.1 :=
    continuousOn_iff_continuous_domRestrict.1 hg
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hg
  have e1 := scsph_polar_aux hd (fun q => h q.2) (fun p => h ‖p‖) fun x => by simp
  have e2 := scsph_polar_aux hd (fun q => g q.1.1 * h q.2) (fun p => g (‖p‖⁻¹ • p) * h ‖p‖)
    fun x => by simp
  have hint1 := e1.1.1 hh
  have hint2 : Integrable (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
      g q.1.1 * h q.2) (μ.toSphere.prod ν) :=
    hint1.bdd_mul (c := C) (hgc.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun q => hC _ q.1.2)
  refine ⟨e2.1.2 hint2, ?_⟩
  rw [e2.2, integral_prod_mul (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => g ξ.1) (fun r : Ioi (0 : ℝ) => h r)]
  have e3 : ∫ p : EuclideanSpace ℝ (Fin d), h ‖p‖ = μ.toSphere.real univ • ∫ r : Ioi (0 : ℝ), h r ∂ν := by
    rw [e1.2]; exact integral_fun_snd (fun r : Ioi (0 : ℝ) => h r)
  have hfin : μ.toSphere.real univ ≠ 0 := by
    have := Measure.toSphere_ne_zero (μ := μ)
    exact (measureReal_def _ _ ▸ ENNReal.toReal_ne_zero.2 ⟨fun h0 => this (Measure.measure_univ_eq_zero.1 h0), measure_ne_top _ _⟩ : _)
  have hσ : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ξ.1 ∂sphereProb d =
      (μ.toSphere.real univ)⁻¹ * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g ξ.1 ∂μ.toSphere := by
    unfold sphereProb
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hσ, e3, smul_eq_mul]
  field_simp
  rfl
