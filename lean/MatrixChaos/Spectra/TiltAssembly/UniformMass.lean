module

public import MatrixChaos.Spectra.TiltAssembly.FrameLog
public import MatrixChaos.Spectra.TiltUniform.Parameter
import MatrixChaos.Spectra.TiltAssembly.BandCentering
import MatrixChaos.Spectra.TiltUniform.FiniteMass
import MatrixChaos.Spectra.TiltUniform.IncrementMoment
import MatrixChaos.Spectra.TiltUniform.UniformLimit
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Brownian.Lengths
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! Simultaneous holomorphic versions of the tilted masses of a bounded set (`12-spectra.tex:157`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- The finite-depth mass `∫_Q w^ζ_n dx` at a complex tilt, extended to the ambient coordinates
by the zero-sum projection (`12-spectra.tex:157`). -/
@[expose] noncomputable def complexTiltMass (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (ω : Ω) (ζ : Fin d → ℂ) : ℂ :=
  let v := energyExponent d σS2 β
  ∫ x in Q, complexTiltWeight (spectraK d hd v) n
    (frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v) (complexTiltParameter ζ)

/-- On a bounded set the finite-depth weights are integrable, and the mass is entire. -/
theorem differentiable_complexTiltMass (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q) (n : ℕ) (ω : Ω) :
    let v := energyExponent d σS2 β
    (∀ ζ, IntegrableOn (fun x => complexTiltWeight (spectraK d hd v) n
      (frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v) (complexTiltParameter ζ)) Q) ∧
      Differentiable ℂ (complexTiltMass hd hE' hΞ₀ Q n ω) := by
  intro v
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQb.measure_lt_top (μ := volume)⟩
  have hc : Continuous fun x => frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v :=
    (continuous_frameLog hE' hΞ₀ n ω).sub continuous_const
  obtain ⟨R, hR⟩ := (hQb.isCompact_closure.image hc).isBounded.subset_closedBall
    (0 : Fin d → ℝ)
  have h := differentiable_complexTiltMass_of_bounded (μ := volume.restrict Q) (R := R)
    hc.measurable (by
      filter_upwards [ae_restrict_mem hQ] with x hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hR (mem_image_of_mem _ (subset_closure hx))) (spectraK d hd v) n
  exact ⟨fun ζ => h.1 _, h.2.comp (differentiable_complexTiltParameter d)⟩

/-- Step 1 of Lemma 12.9. On a complex neighbourhood of a compact set of subcritical tilts, the
masses of every bounded set converge almost surely uniformly to a holomorphic function. The
exponential rate and the constant do not depend on the set. -/
theorem exists_uniform_complexTiltMass (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hKD : ∀ θ ∈ K, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d) :
    ∃ (c : ℝ) (A : ℝ≥0∞) (V : Set (Fin d → ℂ)), 0 < c ∧ A < ⊤ ∧ IsOpen V ∧
      (∀ θ ∈ K, (fun i => (θ i : ℂ)) ∈ V) ∧
      ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → Bornology.IsBounded Q →
        volume Q ≤ 1 →
        ∃ (M : Ω → (Fin d → ℂ) → ℂ) (E : ℕ → Ω → ℝ≥0∞),
          (∀ z ∈ V, AEMeasurable (fun ω => M ω z) P) ∧ (∀ n, Measurable (E n)) ∧
          (∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => complexTiltMass hd hE' hΞ₀ Q n ω) (M ω) atTop V ∧
            DifferentiableOn ℂ (M ω) V ∧
            ∀ n z, z ∈ V → ‖M ω z - complexTiltMass hd hE' hΞ₀ Q n ω z‖ₑ ≤ E n ω) ∧
          ∀ n : ℕ, (∫⁻ ω, E n ω ∂P) ≤ A * ENNReal.ofReal (Real.exp (-c * n)) := by
  have : NeZero d := ⟨by omega⟩
  let v := energyExponent d σS2 β
  let k := spectraK d hd v
  have hk1 := SatisfiesK2.satisfiesK1 hd hk₀
  have hk₀1 : k₀ 0 = 1 := by
    rw [hk₀.2.2.2.2.2.2 0]
    simpa only [sub_zero, one_mul, pow_two] using hk₀.2.2.2.2.2.1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  obtain ⟨c, hc, U, hU, hKU, hmargin⟩ := exists_projected_complexTilt_moment_margin
    (k := k) (s := s) hK (fun θ hθ => (hKD θ hθ).choose) (by
      intro θ hθ
      obtain ⟨hθ₀, h⟩ := hKD θ hθ
      rw [tiltRate_eq hv0 hd θ hθ₀] at h
      have he : (∑ i, θ i ^ 2) = θ ⬝ᵥ θ := Finset.sum_congr rfl fun i _ => pow_two _
      rw [he, show (s ^ 2 - s) * (k * (θ ⬝ᵥ θ) / 2) = (s - 1) * (s * (k * (θ ⬝ᵥ θ) / 2)) by ring]
      exact mul_lt_mul_of_pos_left h (sub_pos.2 hs1))
  obtain ⟨C, hC, hinc⟩ := lintegral_complexTiltIncrement_le_of_band (P := P) (hX := hX) (β := β)
    hd hk₀ hv0 hs1 hs2
  let e : (Fin d → ℝ) → (Fin d → ℂ) := fun θ i => (θ i : ℂ)
  have he : Continuous e :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  obtain ⟨A, hA, V, hV, hKV, hVU, hlim⟩ := exists_tiltUniform_limit_of_moment (hK.image he) hU
    (by rintro _ ⟨θ, hθ, rfl⟩; exact hKU θ hθ) hs1 hc
  refine ⟨c / s, A * ENNReal.ofReal C ^ s⁻¹, V, div_pos hc hs0,
    ENNReal.mul_lt_top hA (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hs0.le)
      ENNReal.ofReal_ne_top), hV, fun θ hθ => hKV (mem_image_of_mem e hθ), ?_⟩
  intro Q hQ hQb hQ1
  have him (ζ : Fin d → ℂ) : (fun i => (complexTiltParameter ζ i).im) ∈ sumZero d := by
    have h := re_complexTiltParameter_mem_sumZero (fun i => -Complex.I * ζ i)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [complexTiltParameter, ← Finset.mul_sum, mul_div_assoc, ← mul_sub]
    simp
  have hBr := fun (y : EuclideanSpace ℝ (Fin d)) (O : Matrix (Fin d) (Fin d) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) => (qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' y hO).1
  have hmom (n : ℕ) (z : Fin d → ℂ) (hz : z ∈ U) :
      (∫⁻ ω, ‖complexTiltMass hd hE' hΞ₀ Q (n + 1) ω z -
          complexTiltMass hd hE' hΞ₀ Q n ω z‖ₑ ^ s ∂P)
        ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * n)) := by
    have H := hinc (L := frameLog hE' hΞ₀) (measurable_frameLog hE' hΞ₀)
      (fun x => (qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' x hΞ₀).1)
      (complexTiltParameter z) (re_complexTiltParameter_mem_sumZero z) c hc (hmargin z hz)
      n hQ hQb
      (fun x m hm hp hb => measurable_complexTiltIncrement_of_band (mΩ := mΩ) hE' hΞ₀ hk1 hk₀1
        (complexTiltParameter z) x n hm hp hb)
      (fun x m hm hp hb => condExp_complexTiltIncrement (mΩ := mΩ) hE' hΞ₀ hk1 hk₀1 hv0
        hBr
        (re_complexTiltParameter_mem_sumZero z) (him z) x n hm hp hb)
    refine (lintegral_mono fun ω => le_of_eq ?_).trans (H.2.trans ?_)
    · have h₁ := (differentiable_complexTiltMass hd hE' hΞ₀ hQ hQb (n + 1) ω).1 z
      have h₂ := (differentiable_complexTiltMass hd hE' hΞ₀ hQ hQb n ω).1 z
      have hsub := integral_sub h₁ h₂
      simp only [Nat.cast_add, Nat.cast_one] at hsub
      simp only [complexTiltMass, Nat.cast_add, Nat.cast_one]
      rw [← hsub]
    · gcongr
      exact mul_le_of_le_one_right' hQ1
  obtain ⟨M, E, hMm, hEm, hpath, hEint⟩ := hlim P (complexTiltMass hd hE' hΞ₀ Q)
    (fun n => by
      have hm := measurable_complexTiltMass (μ := volume.restrict Q)
        (L := fun ω x => frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v)
        ((measurable_frameLog hE' hΞ₀ n).sub_const _) k n
      exact hm.comp (measurable_fst.prodMk
        ((differentiable_complexTiltParameter d).continuous.measurable.comp measurable_snd)))
    (fun n => .of_forall fun ω =>
      (differentiable_complexTiltMass hd hE' hΞ₀ hQ hQb n ω).2.differentiableOn)
    (M := ENNReal.ofReal C) ENNReal.ofReal_lt_top hmom
  exact ⟨M, E, hMm, hEm, hpath, fun n => by simpa only [neg_div] using hEint n⟩

end MatrixChaos.Spectra
