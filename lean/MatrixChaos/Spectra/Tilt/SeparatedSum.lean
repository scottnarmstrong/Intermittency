module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.Centering
import MatrixChaos.Spectra.Tilt.SpatialMoments
import MatrixChaos.Energy.Sub.SeparatedSum
import MatrixChaos.Kernel.K2

/-! The von Bahr–Esseen bound on a spatially separated family of tilt increments. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

/-- Spatially separated tilt increments satisfy the von Bahr–Esseen bound. -/
theorem integral_abs_sum_tiltIncrements_rpow_le
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    (hL : ∀ (x : EuclideanSpace ℝ (Fin d)) (O : Matrix (Fin d) (Fin d) ℝ)
      (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * O)
          (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hO) t ω x))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a))
    (j : ℕ) (hsep : ∀ a b, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b, Real.exp (-(j : ℝ)) ≤ ‖x - y‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hfb : ∀ x, |f x| ≤ 1)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) :
    let w := fun t ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := f x * (w (j + 1 : ℕ) ω x - w j ω x)
    (∫ ω, |∑ a ∈ T, ∫ x in Q a, D ω x| ^ q ∂P) ≤
      2 * ∑ a ∈ T, ∫ ω, |∫ x in Q a, D ω x| ^ q ∂P := by
  let hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  intro w D
  let Δ (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := w (j + 1 : ℕ) ω x - w j ω x
  have hw (t : ℝ≥0) : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => w t p.1 p.2) :=
    measurable_tiltWeight hE' t
  have hΔm : Measurable (Function.uncurry Δ) := (hw _).sub (hw _)
  have hsep' : ∀ a b, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b,
      Real.exp (-((j : ℝ≥0) : ℝ)) ≤ ‖x - y‖ := by
    simpa only [NNReal.coe_natCast] using hsep
  refine Energy.integral_abs_sum_separated_rpow_le (hX := hX) (β := β) hd hk T Q hQ hQb j hsep'
    hfm hΔm hq hq' ?_ ?_ ?_
  · intro a
    let : IsFiniteMeasure (volume.restrict (Q a)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (hQb a).measure_lt_top (μ := volume)⟩
    have hmem (t : ℝ≥0) := memLp_weighted_tiltWeight (hθ := hθ) (hv0 := hv0) (hΞm := hΞm)
      (hΞ := hΞ) hE' (fun x => hL x (Ξ x) (hΞ x)) t (zero_lt_one.trans hq)
        (μ := volume.restrict (Q a)) hfm hfb
    convert (hmem (j + 1 : ℕ)).sub (hmem j) using 1
    funext p
    simp only [Δ, w, mul_sub, Pi.sub_apply]
  · intro x m hm hpast hB
    let _ : MeasurableSpace Ω := mΩ
    exact measurable_tiltWeight_sub_of_band (hd := hd) (hv0 := hv0) (hθ := hθ)
      (hΞm := hΞm) (hΞ := hΞ) hE' hk₁ hk0 x j hm hpast hB
  · intro x m hm hpast hB
    let _ : MeasurableSpace Ω := mΩ
    exact condExp_tiltWeight_sub_eq_zero (hv0 := hv0) (hθ := hθ) (hΞm := hΞm) (hΞ := hΞ)
      hE' hk₁ hk0 x j hL hm hpast hB

end MatrixChaos.Spectra
