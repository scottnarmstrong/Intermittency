module

public import MatrixChaos.Spectra.EndAnnuli.Ball
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.EndTilt.Convergence
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Variational.Geometry

/-! # The mass of a cube near almost every root, from below (`12-spectra.tex:179`) -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}

variable [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
  (hθ : ∀ i, θ i ∈ sumZero d) {M : ℝ}
  (hθM : ∀ i, spectraK d hd (energyExponent d σS2 β) / 2 * (θ i ⬝ᵥ θ i) ≤ M)
  {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
  (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
    MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
  (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
    ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x))
  {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hμf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
  (hvague : ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun T => ∫ x, f x * rootWeight hd hE' (fun _ => hR) (fun _ => thetaE d) T ω x) atTop
      (𝓝 (∫ x, f x ∂μ ω)))
  {μn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  (hμn : ∀ n, AEMeasurable (μn n) P) (hμfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (μn n ω))
  (hμrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
    MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, μn n ω Q ∂P = P A * volume Q)
  (hμ : ∀ n, ∀ᵐ ω ∂P, μ ω = (μn n ω).withDensity fun x =>
    ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) (fun _ => thetaE d) n ω x))
  {C : ℝ} (hC : 0 ≤ C)
  (hinv : ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), 1 ≤ Real.exp n * r →
    Real.exp n * r ≤ 3 → ∀ G, MeasurableSet[bandPast hX n] G →
      ∫⁻ ω in G, (μn n ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-(3 : ℝ)) ∂P ≤
        ENNReal.ofReal C * P G)
  {z : ℝ}

omit [NeZero d] in
private theorem mem_rootCube_bounds {N : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ rootCube d N)
    (i : Fin d) : 1 / 3 ^ N / 2 ≤ u i ∧ u i ≤ 3 / 4 * (1 / 3 ^ N) := by
  have h0 : (0 : ℝ) < 1 / 3 ^ N := by positivity
  have h := (dist_le_pi_dist _ _ i).trans (Metric.mem_closedBall.1 hu)
  rw [Real.dist_eq, abs_le] at h
  change -(1 / 3 ^ N / 4 / 2) ≤ u i - (1 / 3 ^ N / 2 + 1 / 3 ^ N / 4 / 2) ∧
    u i - (1 / 3 ^ N / 2 + 1 / 3 ^ N / 4 / 2) ≤ 1 / 3 ^ N / 4 / 2 at h
  constructor <;> linarith [h.1, h.2]

omit [NeZero d] in
theorem norm_le_of_mem_rootCube {N : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ rootCube d N) :
    ‖u‖ ≤ Real.sqrt d * (1 / 3 ^ N) := by
  have h0 : (0 : ℝ) < 1 / 3 ^ N := by positivity
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq h0.le, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ ((1 / 3 ^ N : ℝ) ^ 2) fun i _ => ?_).trans_eq
    (by simp))
  obtain ⟨h1, h2⟩ := mem_rootCube_bounds hu i
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

omit [NeZero d] in
/-- The translate of the cube to the root. -/
private theorem translate_rootCube (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    {y | y - x ∈ rootCube d N} =
      closedCube (x + WithLp.toLp 2 fun _ => 1 / 3 ^ N / 2) (1 / 3 ^ N / 4) (by positivity) := by
  ext y
  have h0 : (0 : ℝ) ≤ 1 / 3 ^ N / 4 / 2 := by positivity
  simp only [rootCube, closedCube, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall,
    dist_pi_le_iff h0]
  refine forall_congr' fun i => ?_
  simp only [Real.dist_eq, PiLp.sub_apply, PiLp.add_apply]
  rw [show y i - x i - (1 / 3 ^ N / 2 + 1 / 3 ^ N / 4 / 2) =
    y i - (x i + 1 / 3 ^ N / 2 + 1 / 3 ^ N / 4 / 2) by ring]

include hS hΩ hk₀ hβ hv hΞm hθ hθM hσn hfin hrect hσ hμf hvague hμn hμfin hμrect hμ hC hinv in
/-- **The mass of a cube near almost every root** (`12-spectra.tex:179`), from below. -/
theorem ae_rooted_eventually_le_cube
    (hlen : ∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        innerDepth η N * z - ρ * (N * Real.log 3) ≤
          bandLengths hE' (fun _ => hR) (innerDepth η N) ω y 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
        (d + spectraB d (energyExponent d σS2 β) - 2 * z + δ)) ≤
      μ ω {y | y - x ∈ rootCube d N} := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  let B := spectraB d (energyExponent d σS2 β)
  obtain ⟨η, m, hη, hη2, hηb, hm, hηM, hcost⟩ := exists_depths hd hv0 hθM (thetaE d)
    (show (0 : ℝ) ≤ 10 by norm_num) (2 * z - B) hδ
  have hh (N : ℕ) : (0 : ℝ) < 1 / 3 ^ N := by positivity
  have hvol (N : ℕ) : volume (rootCube d N) = ENNReal.ofReal ((1 / 3 ^ N / 4 : ℝ) ^ d) :=
    energyLimit_closedCube_volume _ _
  have hQm (N : ℕ) : MeasurableSet (rootCube d N) := 
    (Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 _)).measurableSet
  have hA0 (N : ℕ) : volume (rootCube d N) ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hAt (N : ℕ) : volume (rootCube d N) ≠ ∞ := hvol N ▸ ENNReal.ofReal_ne_top
  have hfresh := ae_rooted_frequently_inv_freshMass_lt hd hS hΩ hk₀ hβ hv hE' hΞm hΞ hR hθ
    thetaE_mem_sumZero hσn hfin hrect hσ hQm (j := innerDepth η) (l := outerDepth) (innerDepth_le_outerDepth hη.le)
    (fun N u hu => by
      refine (exp_neg_outerDepth_le N).trans (le_trans ?_ (PiLp.norm_apply_le u 0))
      have h := (mem_rootCube_bounds hu 0).1
      have := hh N
      rw [Real.norm_eq_abs]
      exact le_trans (by linarith) (h.trans (le_abs_self _))) hA0 hAt hμn hμfin hμrect hμ
    (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun N x G hG => by
      have hexp := exp_outerDepth_mul_mem N
      have h := hinv (outerDepth N) (x + WithLp.toLp 2 fun _ => 1 / 3 ^ N / 2) (1 / 3 ^ N / 4)
        (by positivity) hexp.1 hexp.2 G hG
      rw [← translate_rootCube] at h
      have hv' : volume {y | y - x ∈ rootCube d N} = volume (rootCube d N) := by
        rw [translate_rootCube, energyLimit_closedCube_volume, hvol]
      rwa [hv'] at h)
    (c := fun N => ENNReal.ofReal (Real.exp (-(δ / 4 * (N * Real.log 3)))))
    (fun N => ENNReal.ofReal_ne_top) (by
      refine ne_top_of_le_ne_top (tsum_scales_ne_top (D := C + 1) (by positivity) (by positivity) hηM)
        (ENNReal.tsum_le_tsum fun N => ?_)
      refine mul_le_mul_right ?_ _
      have ht : 0 ≤ η * (N * Real.log 3) + 4 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
        positivity
      have hone : (1 : ℝ) ≤ (C + 1) * Real.exp (m * (η * (N * Real.log 3) + 4)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
      rw [← ENNReal.ofReal_mul hC]
      calc
        _ ≤ ENNReal.ofReal ((C + 1) * Real.exp (m * (η * (N * Real.log 3) + 4))) ^
            (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
          exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (hcost N)) (Real.exp_pos _).le
            (by linarith)
        _ ≤ ENNReal.ofReal ((C + 1) * Real.exp (m * (η * (N * Real.log 3) + 4))) ^
            (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hone) (by norm_num)
        _ = _ := ENNReal.rpow_one _)
  filter_upwards [hfresh, hlen η (δ / 8) hη hη2 (by positivity), hvague,
    ae_rootWeight_thetaE_eq hd hS hΩ hk₀ hβ hE' hR] with ω h₁ h₂ h₃ h₄
  filter_upwards [h₁, h₂] with x h₁ h₂
  filter_upwards [h₁, h₂, eventually_exponent_le z B (Real.log (2 * 4 ^ d)) hδ hη.le (by linarith)
    hηb] with N h₁ h₂ h₅
  let t := (N : ℝ) * Real.log 3
  have := hμf ω
  have hQ : IsCompact {y | y - x ∈ rootCube d N} := by
    rw [translate_rootCube]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall _ _)
  refine le_measure_of_frequently_le_setLIntegral
    (fun T => continuous_rootWeight hd hE' hR (fun _ => thetaE d) T ω)
    (fun T y => (variableTilt_pos hd _ _ _ T).le) h₃ hQ (h₁.mono fun T hT => ?_)
  let S := Real.exp (2 * (innerDepth η N * z - δ / 8 * t) - B * innerDepth η N)
  have hF := le_of_exp_mul_inv_div_lt (hA0 N) (hAt N) hT
  have hSle : ∀ y ∈ {y | y - x ∈ rootCube d N},
      S ≤ rootWeight hd hE' (fun _ => hR) (fun _ => thetaE d) (innerDepth η N) ω y := fun y hy => by
    rw [h₄]
    refine Real.exp_le_exp.2 (sub_le_sub_right (mul_le_mul_of_nonneg_left (h₂ y ?_) (by norm_num)) _)
    rw [Metric.mem_ball, dist_eq_norm]
    have h : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
    have := mul_pos h (hh N)
    linarith [norm_le_of_mem_rootCube hy]
  calc
    _ ≤ ENNReal.ofReal S * (ENNReal.ofReal (Real.exp (-(δ / 4 * t)) / 2) *
        ENNReal.ofReal ((1 / 3 ^ N / 4 : ℝ) ^ d)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div_pow_rpow, div_pow, ← Real.rpow_natCast (1 / 3 ^ N : ℝ) d, one_div_pow_rpow]
      have e : S * (Real.exp (-(δ / 4 * t)) / 2 * (Real.exp (-((d : ℝ) * t)) / 4 ^ d)) =
          Real.exp (2 * (innerDepth η N * z - δ / 8 * t) - B * innerDepth η N + -(δ / 4 * t) +
            -((d : ℝ) * t) + -Real.log (2 * 4 ^ d)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _),
          Real.exp_log (by positivity)]
        change S * _ = S * _ * _ * _
        generalize S = S'
        field_simp
      refine le_trans (Real.exp_le_exp.2 ?_) e.ge
      have h₆ := neg_abs_le (innerDepth η N * (2 * z - B) - N * Real.log 3 * (2 * z - B))
      change -((d + B - 2 * z + δ) * t) ≤ _
      change _ + δ / 2 * t ≤ δ * t at h₅
      change -|_| ≤ _ - t * (2 * z - B) at h₆
      linarith
    _ ≤ ENNReal.ofReal S *
        freshMass hd hE' hR (thetaE d) (rootCube d N) (innerDepth η N) T ω x := by
      rw [← hvol]
      exact mul_le_mul_right hF _
    _ = ∫⁻ y in {y | y - x ∈ rootCube d N}, ENNReal.ofReal S * ENNReal.ofReal
        (freshRatio hd hE' (fun _ => hR) (fun _ => thetaE d) (innerDepth η N) T ω y) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      refine setLIntegral_mono' hQ.measurableSet fun y hy => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, rootWeight_eq_mul_freshRatio hd hE' hR _
        (innerDepth η N)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hSle y hy)
        (freshRatio_pos hd hE' _ _ _ _ _ _).le)

end MatrixChaos.Spectra
