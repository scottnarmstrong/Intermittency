module

public import MatrixChaos.Spectra.RootedBands.RootPath
public import MatrixChaos.Spectra.Defs
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.RootedBands.Rooted
import MatrixChaos.Spectra.Spatial.Comparison
import MatrixChaos.Spectra.Variational.Geometry
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The lengths in small balls around almost every root (`12-spectra.tex:177`)

If the tilts `θ_i` converge to `θ`, then near almost every root of their random measure the lengths
at the depth `j = ⌊(1 - η) t⌋`, `t = N log 3`, are controlled uniformly on the ball of radius
`2 √d e^{-t}`: with `z = ℓ + k θ` the operator norm of the flow is at most `e^{j S*_1(z) + o(t)}`,
and the first length is `j z_1 + o(t)` if `S*_1(z) - z_1 ≤ 1`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The depth `⌊(1 - η) N log 3⌋`. -/
@[expose] noncomputable def innerDepth (η : ℝ) (N : ℕ) : ℕ := ⌊(1 - η) * (N * Real.log 3)⌋₊

theorem tendsto_nat_mul_log_three : Tendsto (fun N : ℕ => (N : ℝ) * Real.log 3) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

private theorem tendsto_innerDepth {η : ℝ} (hη : η < 1) : Tendsto (innerDepth η) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_nat_mul_log_three.const_mul_atTop (sub_pos.2 hη))

private theorem euclidNorm_eq_norm (a : Fin d → ℝ) : euclidNorm a = ‖WithLp.toLp 2 a‖ := by
  rw [EuclideanSpace.norm_eq, euclidNorm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- The accumulated means of convergent tilts are linear up to a sublinear error, uniformly on
initial segments. -/
private theorem eventually_variableTiltMean_sub_le (hd : 2 ≤ d) (v : ℝ) {θ : ℕ → Fin d → ℝ}
    {θs : Fin d → ℝ} (hlim : Tendsto θ atTop (𝓝 θs)) (hθs : θs ∈ sumZero d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, euclidNorm (variableTiltMean d hd v θ m -
      (m : ℝ) • tiltPoint d hd v θs hθs) ≤ ε * n := by
  let a (i : ℕ) : ℝ := ‖WithLp.toLp 2 (spectraK d hd v • (θ i - θs))‖
  have ha : Tendsto a atTop (𝓝 0) := by
    have h : Tendsto (fun i => WithLp.toLp 2 (spectraK d hd v • (θ i - θs))) atTop
        (𝓝 (WithLp.toLp 2 (spectraK d hd v • (θs - θs)))) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp ((hlim.sub_const θs).const_smul _)
    simpa [a] using h.norm
  have hces := ha.cesaro
  filter_upwards [hces.eventually (eventually_lt_nhds hε), eventually_gt_atTop 0] with n hn hn0 m hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h1 : variableTiltMean d hd v θ m - (m : ℝ) • tiltPoint d hd v θs hθs =
      ∑ i ∈ Finset.range m, spectraK d hd v • (θ i - θs) := by
    simp only [variableTiltMean, tiltPoint, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_add]
    abel
  have h2 : ∑ i ∈ Finset.range n, a i < ε * n := by
    rwa [inv_mul_lt_iff₀ hn', mul_comm] at hn
  rw [h1, euclidNorm_eq_norm, WithLp.toLp_sum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    fun i _ _ => norm_nonneg _).trans h2.le)

/-- **The lengths near almost every root** (`12-spectra.tex:177`). -/
theorem ae_rooted_eventually_lengths [NeZero d] (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d) {M : ℝ} (hθM : ∀ i, θ i ⬝ᵥ θ i ≤ M)
    {θs : Fin d → ℝ} (hlim : Tendsto θ atTop (𝓝 θs)) (hθs : θs ∈ sumZero d)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
    (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
    (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd (energyExponent d σS2 β) θ
        (fun i => bandLengths hE' (fun _ => hR) i ω x) n))
    {η ρ : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hρ : 0 < ρ) :
    let z := tiltPoint d hd (energyExponent d σS2 β) θs hθs
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop, ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
      matrixOpNorm (detOneFlow σS2 σΩ2 β E' (innerDepth η N) ω y) ≤
          Real.exp (innerDepth η N * topSum 1 (by omega) z + ρ * (N * Real.log 3)) ∧
        (topSum 1 (by omega) z - z 0 ≤ 1 →
          |bandLengths hE' (fun _ => hR) (innerDepth η N) ω y 0 - innerDepth η N * z 0| ≤
            ρ * (N * Real.log 3)) := by
  intro z
  obtain ⟨Cd, hCd, hcomp⟩ := spatial_comparison hd
  let ε := min (η / Cd) (min (ρ / Cd) (ρ / 2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ η / Cd := min_le_left _ _
  have hε2 : Cd * ε ≤ ρ := by
    have h : ε ≤ ρ / Cd := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hCd, mul_comm] at h
  have hε3 : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁⟩ := hcomp η ε hη hη2 hε hε1
  have hz : z ∈ sumZero d := by
    have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
    have h1 : ∑ i, qrDrift d hd (energyExponent d σS2 β) i = 0 := (qrDrift_mem_qrCone hd hv0).2
    have h2 : ∑ i, θs i = 0 := hθs
    change ∑ i, z i = 0
    simp only [z, tiltPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, h2, mul_zero, add_zero]
  have hj := tendsto_innerDepth (show η < 1 by linarith)
  filter_upwards [ht₁ P X σS2 σΩ2 k₀ φ hS hΩ hk₀ hX β hβ hv E' hE' R hR,
    ae_rooted_eventually_bands hd hS hΩ hβ hk₀ hv hE' measurable_const (fun _ => hR) hθ hθM hσn hfin
      hrect hσ] with ω hω₁ hω₂
  filter_upwards [hω₂] with x hx
  filter_upwards [hj.eventually (hx (ε / 2) (half_pos hε)),
    hj.eventually (eventually_variableTiltMean_sub_le hd (energyExponent d σS2 β) hlim hθs
      (half_pos hε)), tendsto_nat_mul_log_three.eventually_ge_atTop t₁,
    tendsto_nat_mul_log_three.eventually_ge_atTop (max 0 (2 / ρ))] with N h₁ h₂ ht hρt y hy
  let t := (N : ℝ) * Real.log 3
  have ht0 : 0 ≤ t := (le_max_left _ _).trans hρt
  have hρt' : 1 ≤ ρ / 2 * t := by
    have h := (le_max_right _ _).trans hρt
    rw [div_le_iff₀ hρ] at h
    change (2 : ℝ) ≤ t * ρ at h
    linarith
  have hjt : (innerDepth η N : ℝ) ≤ t :=
    (Nat.floor_le (mul_nonneg (by linarith) ht0)).trans (by nlinarith)
  have hL (i : ℕ) (hi : i ≤ innerDepth η N) :
      euclidNorm (bandLengths hE' (fun _ => hR) i ω x - (i : ℝ) • z) ≤ ε * t := by
    have e₁ := h₁.1 i hi
    have e₂ := h₂ i hi
    rw [euclidNorm_eq_norm] at e₁ e₂ ⊢
    rw [← sub_add_sub_cancel _ (variableTiltMean d hd (energyExponent d σS2 β) θ i) _,
      WithLp.toLp_add]
    refine (norm_add_le _ _).trans ((add_le_add e₁ e₂).trans ?_)
    nlinarith
  have hball : Real.exp (-t) = 1 / 3 ^ N := by
    rw [Real.exp_neg, show t = Real.log (3 ^ N) from (Real.log_pow 3 N).symm,
      Real.exp_log (by positivity), one_div]
  obtain ⟨g₁, g₂⟩ := hω₁ x z hz t ht hL (fun i hi => (h₁.2 i hi).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))) y (by rwa [hball])
  refine ⟨g₁.trans (Real.exp_le_exp.2 ?_), fun hgap => ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hε2 ht0)
  · have g₃ := g₂ 1 (by omega) (by rwa [prefixSum_one])
    rw [prefixSum_one, prefixSum_one] at g₃
    have g₄ : Real.exp (-(η * t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hη.le ht0
      linarith)
    have g₅ := (abs_apply_le_euclidNorm _ 0).trans (hL _ le_rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g₅
    have g₆ : ε * t ≤ ρ / 2 * t := mul_le_mul_of_nonneg_right hε3 ht0
    calc
      _ ≤ |bandLengths hE' (fun _ => hR) (innerDepth η N) ω y 0 -
            bandLengths hE' (fun _ => hR) (innerDepth η N) ω x 0| +
          |bandLengths hE' (fun _ => hR) (innerDepth η N) ω x 0 - innerDepth η N * z 0| :=
        abs_sub_le _ _ _
      _ ≤ 1 + ρ / 2 * t := add_le_add (g₃.trans g₄) (g₅.trans g₆)
      _ ≤ ρ * t := by linarith

end MatrixChaos.Spectra
