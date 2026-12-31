module

public import SpontaneousStochasticity.Riesz.BoxWindowError

/-! # Windowed orbits and their Euclidean matrix entries -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral
open scoped ENNReal

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restrict an orbit to the source's stretched unit cube. -/
@[expose] noncomputable def rieszBoxOrbit
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (f : H) :
    Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rieszWindowedOrbit U f (hcont f) _ (memLp_indicator_const 2
    (measurableSet_rieszAnisotropicBox R hR n hn) (1 : ℂ)
    (Or.inr (volume_rieszAnisotropicBox_ne_top R hR n hn)))

omit [CompleteSpace H] in
/-- The box restriction is linear in the observable. -/
theorem rieszBoxOrbit_add
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (f g : H) :
    rieszBoxOrbit U hcont R hR n hn (f + g) =
      rieszBoxOrbit U hcont R hR n hn f + rieszBoxOrbit U hcont R hR n hn g := by
  let s := rieszAnisotropicBox R hR n hn
  let χ := s.indicator (fun _ => (1 : ℂ))
  have hs : MemLp χ 2 volume := memLp_indicator_const 2 (measurableSet_rieszAnisotropicBox R hR n hn)
    _ (Or.inr (volume_rieszAnisotropicBox_ne_top R hR n hn))
  apply Lp.ext
  filter_upwards [ae_rieszWindowedOrbit U (f + g) (hcont _) χ hs,
    ae_rieszWindowedOrbit U f (hcont _) χ hs, ae_rieszWindowedOrbit U g (hcont _) χ hs,
    Lp.coeFn_add (rieszBoxOrbit U hcont R hR n hn f) (rieszBoxOrbit U hcont R hR n hn g)]
    with x h₁ h₂ h₃ h₄
  rw [h₄, Pi.add_apply]
  change rieszWindowedOrbit U (f + g) (hcont _) χ hs x =
    rieszWindowedOrbit U f (hcont _) χ hs x + rieszWindowedOrbit U g (hcont _) χ hs x
  rw [h₁, h₂, h₃, map_add, smul_add]

/-- The spatial Fourier multiplier given by one entry of the gradient symbol. -/
@[expose] noncomputable def rieszSpatialGradientEntry (i j : Fin d) :
    Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rieszSpatialMultiplier (measurable_complexGradientSymbol_entry i j)
    (norm_complexGradientSymbol_entry_le i j)

/-- One scalar contribution to the error under the anisotropic window. -/
@[expose] noncomputable def rieszBoxEntryError
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (i j : Fin d) (f : H) : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rieszSpatialGradientEntry i j (rieszBoxOrbit U hcont R hR n hn f) -
    rieszBoxOrbit U hcont R hR n hn
      (unitaryBoundedMultiplier U hzero hadd hcont (fun ξ => (euclideanGradientSymbol ξ i j : ℂ))
        (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j) f)

end SpontaneousStochasticity.Riesz
