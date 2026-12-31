module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.RootedBands.RootTail
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.Spatial.Comparison
import MatrixChaos.Spectra.TiltAssembly.FrameLog
import MatrixChaos.Spectra.Variational.Direction
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The coarse bands near a good root (`12-spectra.tex:139`)

At a root `x` outside the bad set of `RootedBands`, Lemma 12.7 compares the tilt at the points near
`x` with the tilt at `x`, and gives the size of the energy densities `e^{-Bj} |Γ_j(y) u|²`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- The tilt of the energy is `e^{2 L_1 - Bn}` at integer times. -/
private theorem tiltWeight_thetaE_nat [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {hd : 2 ≤ d}
    {hv0 : 0 < energyExponent d σS2 β} (hE' : IsSmoothContVersion hX β E')
    (hθ : thetaE d ∈ sumZero d) (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ)
    (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (hL : bandLengths hE' hΞ n ω x ∈ sumZero d) :
    tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) hθ Ξ hΞm hΞ n ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) =
      Real.exp (2 * bandLengths hE' hΞ n ω x 0 - spectraB d (energyExponent d σS2 β) * n) := by
  rw [← NNReal.coe_natCast]
  exact tiltWeight_thetaE_eq_exp hd hv0 hΞm hΞ n ω x _ hL

private theorem mul_exp_neg_le_half {R u : ℝ} (hu : 2 * R ≤ u) :
    R * Real.exp (-u) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **The coarse bands** (`12-spectra.tex:139`). Let `z = z_θ`, `j = ⌊(1 - η) t⌋` and let `x` be a
root outside the bad set. At the points `y` near `x` the tilt is at least half of the tilt at `x`,
the density of the energy in the direction of the first column of `Ξ₀` is `e^{j(2 z_1 - B)}` up to
`e^{2εt + 2}`, and that of any other direction is at most `e^{j(2 z_1 - B) + 2 C_d ε t}` if `z_1` is
the largest coordinate. -/
theorem exists_coarse_comparison [NeZero d] (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ η ε : ℝ, 0 < η → η < 1 / 2 → 0 < ε → ε ≤ η / Cd → ∀ R : ℝ,
    ∃ t₁ : ℝ, ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σS2 σΩ2 : ℝ)
      (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < σS2 → 0 ≤ σΩ2 → SatisfiesK2 k₀ 1 φ →
      ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ), β ≠ 0 →
      ∀ (hv0 : 0 < energyExponent d σS2 β), energyExponent d σS2 β < 2 * d →
      ∀ (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E')
        (Ξ₀ Ξ₁ : Matrix (Fin d) (Fin d) ℝ) (hΞ₀ : Ξ₀ ∈ orthogonalGroup (Fin d) ℝ)
        (hΞ₁ : Ξ₁ ∈ orthogonalGroup (Fin d) ℝ) (hθe : thetaE d ∈ sumZero d),
      let v := energyExponent d σS2 β
      let w (Ξ : Matrix (Fin d) (Fin d) ℝ) (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) θ hθ (n : ℕ) ω x :=
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ) measurable_const (fun _ => hΞ) n ω x
          (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) n ω x)
      ∀ᵐ ω ∂P, ∀ (x : EuclideanSpace ℝ (Fin d)) (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d) (t : ℝ),
        t₁ ≤ t →
        let z := tiltPoint d hd v θ hθ
        let j := ⌊(1 - η) * t⌋₊
        topSum 1 (by omega) z - prefixSum 1 (by omega) z ≤ 1 →
        (∀ L ∈ sumZero d, ∀ L' ∈ sumZero d, ∀ κ : ℝ,
          (∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
            |prefixSum m hm L - prefixSum m hm L'| ≤ κ) → |θ ⬝ᵥ (L - L')| ≤ R * κ) →
        (ω, x) ∉ rootBadSet hd hE' (fun _ => hΞ₀) (fun _ => θ) j (ε * t) (ε * t) →
        ∀ y ∈ Metric.ball x (2 * Real.sqrt d * Real.exp (-t)),
          w Ξ₀ hΞ₀ θ hθ j ω x ≤ 2 * w Ξ₀ hΞ₀ θ hθ j ω y ∧
          Real.exp (j * (2 * z 0 - spectraB d v) - (2 * (ε * t) + 2)) ≤
            w Ξ₀ hΞ₀ (thetaE d) hθe j ω y ∧
          w Ξ₀ hΞ₀ (thetaE d) hθe j ω y ≤
            Real.exp (j * (2 * z 0 - spectraB d v) + (2 * (ε * t) + 2)) ∧
          (topSum 1 (by omega) z ≤ z 0 → w Ξ₁ hΞ₁ (thetaE d) hθe j ω y ≤
            Real.exp (j * (2 * z 0 - spectraB d v) + 2 * (Cd * ε * t))) := by
  obtain ⟨Cd, hCd, h⟩ := spatial_comparison.{uLaw} hd
  refine ⟨Cd, hCd, fun η ε hη hη2 hε hεη R => ?_⟩
  obtain ⟨t₀, h⟩ := h η ε hη hη2 hε hεη
  refine ⟨max t₀ (4 * R / η) ⊔ 0, ?_⟩
  intro Ω _ P _ X σS2 σΩ2 k₀ φ hS hΩ hk₀ hX β hβ hv0 hv E' hE' Ξ₀ Ξ₁ hΞ₀ hΞ₁ hθe v w
  filter_upwards [h P X σS2 σΩ2 k₀ φ hS hΩ hk₀ hX β hβ hv E' hE' Ξ₀ hΞ₀,
    ae_forall_frameLog_le hd hS hΩ hk₀ hE' hΞ₀,
    ae_forall_frameLog_le hd hS hΩ hk₀ hE' hΞ₁] with ω hω h0' h1'
  have h0 n x : bandLengths hE' (fun _ => hΞ₀) n ω x ∈ sumZero d := (h0' n x).1
  have h1 n x : bandLengths hE' (fun _ => hΞ₁) n ω x ∈ sumZero d := (h1' n x).1
  intro x θ hθ t ht z j htop hcmp hgood y hy
  obtain ⟨ht', ht0⟩ := sup_le_iff.1 ht
  obtain ⟨ht1, htR⟩ := max_le_iff.1 ht'
  rw [rootBadSet, Set.mem_ofPred_eq, not_or] at hgood
  obtain ⟨hg₁, hg₂⟩ := hgood
  push Not at hg₁ hg₂
  simp only [variableTiltMean_const hd _ hθ] at hg₁
  have hz : z ∈ sumZero d := by
    have e₁ : ∑ i, qrDrift d hd v i = 0 := (qrDrift_mem_qrCone hd hv0).2
    have e₂ : ∑ i, θ i = 0 := hθ
    change ∑ i, (qrDrift d hd v i + spectraK d hd v * θ i) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e₁, e₂, mul_zero, add_zero]
  obtain ⟨hnorm, hpre⟩ := hω x z hz t ht1 hg₁ hg₂ y hy
  let L y := bandLengths hE' (fun _ => hΞ₀) j ω y
  have hpre' (m : ℕ) (hm : m ≤ d) (hle : topSum m hm z - prefixSum m hm z ≤ 1) :
      |prefixSum m hm (L y) - prefixSum m hm (L x)| ≤ Real.exp (-(η * t / 2)) := hpre m hm hle
  have hsmall : R * Real.exp (-(η * t / 2)) ≤ 1 / 2 := by
    refine mul_exp_neg_le_half ?_
    rw [div_le_iff₀ hη] at htR
    linarith
  have hone : Real.exp (-(η * t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hη.le ht0
    linarith)
  have hzero := hpre' 1 (by omega) htop
  rw [prefixSum_one, prefixSum_one] at hzero
  have hzero := abs_le.1 (hzero.trans hone)
  have hroot := abs_le.1 ((abs_apply_le_euclidNorm _ 0).trans (hg₁ j le_rfl))
  change -(ε * t) ≤ L x 0 - (j : ℝ) * z 0 ∧ L x 0 - (j : ℝ) * z 0 ≤ ε * t at hroot
  have hw₀ : w Ξ₀ hΞ₀ (thetaE d) hθe j ω y = Real.exp (2 * L y 0 - spectraB d v * j) :=
    tiltWeight_thetaE_nat hE' hθe _ _ j ω y (h0 j y)
  refine ⟨?_, ?_, ?_, fun hle => ?_⟩
  · have hθL := (abs_le.1 ((hcmp _ (h0 j y) _ (h0 j x) _ hpre').trans hsmall)).1
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    have hl := Real.log_two_gt_d9
    rw [h2]
    refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_add _ _).le
    change θ ⬝ᵥ (L x - _) - _ ≤ Real.log 2 + (θ ⬝ᵥ (L y - _) - _)
    simp only [dotProduct_sub] at hθL ⊢
    linarith
  · rw [hw₀]
    exact Real.exp_le_exp.2 (by linarith [hzero.1, hroot.1])
  · rw [hw₀]
    exact Real.exp_le_exp.2 (by linarith [hzero.2, hroot.2])
  · have hq := (qrLog_exp_bounds (detOneFlow σS2 σΩ2 β E' j ω y) Ξ₁ hΞ₁
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₁) j ω y) 0).2.trans hnorm
    have hq := Real.exp_le_exp.1 hq
    change bandLengths hE' (fun _ => hΞ₁) j ω y 0 ≤ (j : ℝ) * _ + _ at hq
    have hj := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) j)
    change tiltWeight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ _
    rw [tiltWeight_thetaE_nat hE' hθe _ _ j ω y (h1 j y)]
    exact Real.exp_le_exp.2 (by linarith)

end MatrixChaos.Spectra
