module

public import MatrixChaos.Spectra.EndAnnuli.Scales
public import MatrixChaos.Spectra.EndAnnuli.Annuli
public import MatrixChaos.Frozen.Defs.spectraB
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.TiltAssembly.FrameLog
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.EndTilt.Convergence

/-! # The mass of an annulus near almost every root, from above (`12-spectra.tex:179`)

An upper bound for the mass which the directional energy gives to the annulus
`3^{-N}/4 < |y - x| < 3^{-N}`, for almost every root `x` of the random measure of a varying tilt.
The lower bound for the mass of a cube is in `EndAnnuli/Cube.lean`. -/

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
  {z : ℝ}

/-- The weight of the tilt `θ_e` is `e^{2 L_1 - B n}`, almost surely at all points and times. -/
theorem ae_rootWeight_thetaE_eq (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hE' : IsSmoothContVersion hX β E') (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      rootWeight hd hE' (fun _ => hR) (fun _ => thetaE d) n ω y =
        Real.exp (2 * bandLengths hE' (fun _ => hR) n ω y 0 -
          spectraB d (energyExponent d σS2 β) * n) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  filter_upwards [tiltWeight_ae_eq_variableTilt hd hk₀ hE' hv0 thetaE_mem_sumZero measurable_const
    (fun _ => hR), ae_forall_frameLog_le hd hS hΩ hk₀ hE' hR] with ω h₀ h₁ n y
  exact (h₀ n y).symm.trans (tiltWeight_thetaE_eq_exp hd hv0 _ _ n ω y _ (h₁ n y).1)

/-- The annulus `3^{-N}/4 < |u| < 3^{-N}`. -/
@[expose] def rootAnnulus (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | 1 / 3 ^ N / 4 < ‖u‖ ∧ ‖u‖ < 1 / 3 ^ N}

/-- The cube `(3^{-N}/2) 𝟙 + [0, 3^{-N}/4]^d`. -/
@[expose] noncomputable def rootCube (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedCube (WithLp.toLp 2 fun _ => 1 / 3 ^ N / 2) (1 / 3 ^ N / 4) (by positivity)

private theorem isOpen_rootAnnulus (d N : ℕ) : IsOpen (rootAnnulus d N) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem one_div_pow_rpow (N : ℕ) (s : ℝ) :
    (1 / 3 ^ N : ℝ) ^ s = Real.exp (-(s * (N * Real.log 3))) := by
  rw [← exp_neg_nat_mul_log_three, ← Real.exp_mul]
  congr 1
  ring

/-- The error terms in the exponents are eventually absorbed. -/
theorem eventually_exponent_le (z B V : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hbη : |2 * z - B| * η ≤ δ / 4) : ∀ᶠ N : ℕ in atTop,
      |innerDepth η N * (2 * z - B) - N * Real.log 3 * (2 * z - B)| + V + δ / 2 * (N * Real.log 3) ≤
        δ * (N * Real.log 3) := by
  filter_upwards [tendsto_nat_mul_log_three.eventually_ge_atTop ((|2 * z - B| + V) / (δ / 4))]
    with N hN
  rw [div_le_iff₀ (by positivity)] at hN
  obtain ⟨h1, h2⟩ := innerDepth_bounds hη hη1 N
  have ht : 0 ≤ (N : ℝ) * Real.log 3 :=
    mul_nonneg N.cast_nonneg (Real.log_nonneg (by norm_num))
  have h3 : |innerDepth η N * (2 * z - B) - N * Real.log 3 * (2 * z - B)| ≤
      (η * (N * Real.log 3) + 1) * |2 * z - B| := by
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, ?_⟩) (abs_nonneg _)
    have := mul_nonneg hη ht
    linarith
  have h4 := mul_le_mul_of_nonneg_right hbη ht
  linarith

/-- A choice of `η` for which the errors at the exponent `δ` are absorbed. -/
private theorem exists_depth_ratio {b c δ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ b * η ≤ δ / 4 ∧ c * η ≤ δ / 4 / 2 := by
  let η := min (1 / 4) (min (δ / 4 / (b + 1)) (δ / 4 / 2 / (c + 1)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨η, hη, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
  · have h : η ≤ δ / 4 / (b + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  · have h : η ≤ δ / 4 / 2 / (c + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith

private theorem le_of_exp_mul_div_lt {F V : ℝ≥0∞} (hV : V ≠ 0) (hVt : V ≠ ∞) {a : ℝ}
    (h : ENNReal.ofReal (Real.exp (-a)) * (F / V) < 2) :
    F ≤ ENNReal.ofReal (2 * Real.exp a) * V := by
  have h1 : F / V ≤ ENNReal.ofReal (2 * Real.exp a) := by
    have h2 : F / V = ENNReal.ofReal (Real.exp a) *
        (ENNReal.ofReal (Real.exp (-a)) * (F / V)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [h2, mul_comm (2 : ℝ), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h.le _
  exact (ENNReal.div_le_iff hV hVt).1 h1

theorem le_of_exp_mul_inv_div_lt {F V : ℝ≥0∞} (hV : V ≠ 0) (hVt : V ≠ ∞) {a : ℝ}
    (h : ENNReal.ofReal (Real.exp (-a)) * (F / V) ^ (-(1 : ℝ)) < 2) :
    ENNReal.ofReal (Real.exp (-a) / 2) * V ≤ F := by
  rw [ENNReal.rpow_neg_one] at h
  have h1 := le_of_exp_mul_div_lt (F := (F / V)⁻¹) one_ne_zero ENNReal.one_ne_top (a := a)
    (by simpa only [div_one] using h)
  rw [mul_one, ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (by positivity), mul_inv,
    ← Real.exp_neg, inv_mul_eq_div] at h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hV) (Or.inl hVt)).1 h1

omit [NeZero d] in
private theorem spectraK_mul_dot_nonneg (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (θ : Fin d → ℝ) :
    0 ≤ spectraK d hd v / 2 * (θ ⬝ᵥ θ) :=
  mul_nonneg (by have := spectraK_pos hd hv; positivity)
    (Finset.sum_nonneg fun a _ => mul_self_nonneg (θ a))

omit [NeZero d] in
/-- Depths for the exponent `δ`: the costs of the bands between the depths, with the factor `m` for
the second tilt, are absorbed. -/
theorem exists_depths (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {θ : ℕ → Fin d → ℝ} {M : ℝ}
    (hθM : ∀ i, spectraK d hd v / 2 * (θ i ⬝ᵥ θ i) ≤ M) (e : Fin d → ℝ) {m : ℝ} (hm : 0 ≤ m) (b : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η c : ℝ, 0 < η ∧ η < 1 / 2 ∧ |b| * η ≤ δ / 4 ∧ 0 ≤ c ∧ c * η ≤ δ / 4 / 2 ∧ ∀ N : ℕ,
      (tiltCost d hd v θ (outerDepth N) - tiltCost d hd v θ (innerDepth η N)) +
        m * (tiltCost d hd v (fun _ => e) (outerDepth N) -
          tiltCost d hd v (fun _ => e) (innerDepth η N)) ≤ c * (η * (N * Real.log 3) + 4) := by
  let Me := spectraK d hd v / 2 * (e ⬝ᵥ e)
  have hMe : 0 ≤ Me := spectraK_mul_dot_nonneg hd hv _
  have hM : 0 ≤ M := (spectraK_mul_dot_nonneg hd hv _).trans (hθM 0)
  have hc : 0 ≤ M + m * Me := by positivity
  obtain ⟨η, hη, hη2, hηb, hηM⟩ := exists_depth_ratio (abs_nonneg b) hc hδ
  refine ⟨η, M + m * Me, hη, hη2, hηb, hc, hηM, fun N => ?_⟩
  have h₁ := tiltCost_depths_le hd hM hθM hη.le (by linarith) N
  have h₂ := mul_le_mul_of_nonneg_left (tiltCost_depths_le hd (θ := fun _ => e) hMe
    (fun _ => le_rfl) hη.le (by linarith) N) hm
  linarith

omit [NeZero d] in
/-- The weight at the time `T` is the weight at the time `j` times the fresh part. -/
theorem rootWeight_eq_mul_freshRatio (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (e : Fin d → ℝ) (j T : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) : rootWeight hd hE' (fun _ => hR) (fun _ => e) T ω y =
      rootWeight hd hE' (fun _ => hR) (fun _ => e) j ω y *
        freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y :=
  (mul_div_cancel₀ _ (variableTilt_pos hd _ _ _ j).ne').symm

include hS hΩ hk₀ hβ hv hΞm hθ hθM hσn hfin hrect hσ hμf hvague in
/-- **The mass of the annulus around almost every root** (`12-spectra.tex:179`), from above. -/
theorem ae_rooted_eventually_annulus_le
    (hlen : ∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        bandLengths hE' (fun _ => hR) (innerDepth η N) ω y 0 ≤
          innerDepth η N * z + ρ * (N * Real.log 3)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop, μ ω {y | y - x ∈ rootAnnulus d N} ≤
      ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
        (d + spectraB d (energyExponent d σS2 β) - 2 * z - δ)) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  let B := spectraB d (energyExponent d σS2 β)
  obtain ⟨η, m, hη, hη2, hηb, -, hηM, hcost⟩ := exists_depths hd hv0 hθM (thetaE d) zero_le_one
    (2 * z - B) hδ
  have hA0 (N : ℕ) : volume (rootAnnulus d N) ≠ 0 := by
    refine ((isOpen_rootAnnulus d N).measure_pos _ ?_).ne'
    refine ⟨EuclideanSpace.single 0 (1 / 3 ^ N / 2 : ℝ), ?_⟩
    have h : (0 : ℝ) < 1 / 3 ^ N := by positivity
    have h' : ‖EuclideanSpace.single (0 : Fin d) (1 / 3 ^ N / 2 : ℝ)‖ = 1 / 3 ^ N / 2 :=
      (PiLp.norm_single 2 (fun _ => ℝ) 0 _).trans (abs_of_pos (half_pos h))
    rw [rootAnnulus, mem_ofPred_eq, h']
    constructor <;> linarith
  have hAle (N : ℕ) : volume (rootAnnulus d N) ≤
      ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine (measure_mono (t := Metric.ball 0 (1 / 3 ^ N)) fun u hu => ?_).trans_eq ?_
    · simpa using hu.2
    · rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin]
  let V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hVt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hVt
  have hAt (N : ℕ) : volume (rootAnnulus d N) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (hAle N)
  have hfresh := ae_rooted_frequently_freshMass_lt hd hS hΩ hk₀ hβ hv hE' hΞm hΞ hR hθ thetaE_mem_sumZero
    hσn hfin hrect hσ (A := rootAnnulus d) (fun N => (isOpen_rootAnnulus d N).measurableSet)
    (j := innerDepth η) (l := outerDepth) (innerDepth_le_outerDepth hη.le)
    (fun N u hu => (exp_neg_outerDepth_le N).trans hu.1.le)
    (c := fun N => ENNReal.ofReal (Real.exp (-(δ / 4 * (N * Real.log 3))))) (by
      refine ne_top_of_le_ne_top (tsum_scales_ne_top (D := 1) zero_le_one (by positivity) hηM)
        (ENNReal.tsum_le_tsum fun N => ?_)
      gcongr
      rw [one_mul]
      refine Real.exp_le_exp.2 ?_
      simpa only [one_mul] using hcost N)
  filter_upwards [hfresh, hlen η (δ / 8) hη hη2 (by positivity), hvague,
    ae_rootWeight_thetaE_eq hd hS hΩ hk₀ hβ hE' hR] with ω h₁ h₂ h₃ h₄
  filter_upwards [h₁, h₂] with x h₁ h₂
  filter_upwards [h₁, h₂, eventually_exponent_le z B (Real.log (2 * V)) hδ hη.le (by linarith) hηb]
    with N h₁ h₂ h₅
  let t := (N : ℝ) * Real.log 3
  have := hμf ω
  have hU : IsOpen {y | y - x ∈ rootAnnulus d N} :=
    (isOpen_rootAnnulus d N).preimage (continuous_id.sub continuous_const)
  have hUb : {y | y - x ∈ rootAnnulus d N} ⊆ Metric.ball x (1 / 3 ^ N) := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hy.2
  refine measure_le_of_frequently_setLIntegral_le
    (fun T => continuous_rootWeight hd hE' hR (fun _ => thetaE d) T ω)
    (fun T y => (variableTilt_pos hd _ _ _ T).le) h₃ hU (Metric.isBounded_ball.subset hUb) (h₁.mono fun T hT => ?_)
  let S := Real.exp (2 * (innerDepth η N * z + δ / 8 * t) - B * innerDepth η N)
  have hF := le_of_exp_mul_div_lt (hA0 N) (hAt N) hT
  have hSle : ∀ y ∈ {y | y - x ∈ rootAnnulus d N},
      rootWeight hd hE' (fun _ => hR) (fun _ => thetaE d) (innerDepth η N) ω y ≤ S := fun y hy => by
    rw [h₄]
    refine Real.exp_le_exp.2 (sub_le_sub_right (mul_le_mul_of_nonneg_left (h₂ y ?_) (by norm_num)) _)
    refine Metric.ball_subset_ball ?_ (hUb hy)
    have h : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ d by omega))
    have h' : (0 : ℝ) < 1 / 3 ^ N := by positivity
    nlinarith
  calc
    _ ≤ ∫⁻ y in {y | y - x ∈ rootAnnulus d N}, ENNReal.ofReal S * ENNReal.ofReal
        (freshRatio hd hE' (fun _ => hR) (fun _ => thetaE d) (innerDepth η N) T ω y) := by
      refine setLIntegral_mono' hU.measurableSet fun y hy => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, rootWeight_eq_mul_freshRatio hd hE' hR _
        (innerDepth η N)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hSle y hy)
        (freshRatio_pos hd hE' _ _ _ _ _ _).le)
    _ = ENNReal.ofReal S * freshMass hd hE' hR (thetaE d) (rootAnnulus d N) (innerDepth η N) T ω x :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal S * (ENNReal.ofReal (2 * Real.exp (δ / 4 * t)) *
        (ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ d) * ENNReal.ofReal V)) := by
      rw [ENNReal.ofReal_toReal hVt]
      gcongr
      exact hF.trans (by gcongr; exact hAle N)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div_pow_rpow, ← Real.rpow_natCast (1 / 3 ^ N : ℝ) d, one_div_pow_rpow]
      have e : S * (2 * Real.exp (δ / 4 * t) * (Real.exp (-((d : ℝ) * t)) * V)) =
          Real.exp (2 * (innerDepth η N * z + δ / 8 * t) - B * innerDepth η N + δ / 4 * t +
            -((d : ℝ) * t) + Real.log (2 * V)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
        ring
      refine e.trans_le (Real.exp_le_exp.2 ?_)
      have h₆ := le_abs_self (innerDepth η N * (2 * z - B) - N * Real.log 3 * (2 * z - B))
      change _ ≤ -((d + B - 2 * z - δ) * t)
      change _ + δ / 2 * t ≤ δ * t at h₅
      change _ - t * (2 * z - B) ≤ |_| at h₆
      linarith

end MatrixChaos.Spectra
