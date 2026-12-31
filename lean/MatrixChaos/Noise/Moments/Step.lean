module

public import MatrixChaos.Noise.Moments.Conditional
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Noise.Moments.Covariance

/-! A one-step Schur bound for the conditional moments of a noise pairing. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

/-- A predictable Gaussian pairing has the conditional moment bounds for discrete BDG
with variance budget given by the Schur constant times the squared spatial norm. -/
theorem condMoments_noiseSchur {d : ℕ} (hd : 1 ≤ d)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) {s t : ℝ≥0}
    (hst : s ≤ t) {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict A)]
    {W : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hW : Measurable (Function.uncurry W))
    (hG : IsGaussianProcess (fun x ω => W ω x) P)
    (hW0 : ∀ x, ∫ ω, W ω x ∂P = 0)
    {c : ℝ} (hc : 0 ≤ c)
    (hcov : ∀ x y, |∫ ω, W ω x * W ω y ∂P| ≤ c * (kernelK k₀ t x y - kernelK k₀ s x y))
    {a : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hLp : MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a z.1 z.2 * W z.1 z.2)
      (ENNReal.ofReal p) (P.prod (volume.restrict A)))
    (ha2 : ∀ᵐ ω ∂P, IntegrableOn (fun x => a ω x ^ 2) A)
    (hfreeze : ∀ᵐ ω ∂P, MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a ω z.2 * W z.1 z.2)
      2 (P.prod (volume.restrict A)))
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓕 P)
    (ha : Measurable[𝓕.prod inferInstance] (Function.uncurry a)) :
    let ξ (ω : Ω) := ∫ x in A, a ω x * W ω x
    let V (ω : Ω) := c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
      ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s) * ∫ x in A, a ω x ^ 2
    MemLp ξ (ENNReal.ofReal p) P ∧ StronglyMeasurable[𝓕] V ∧ (∀ ω, 0 ≤ V ω) ∧
      P[ξ | 𝓕] =ᵐ[P] 0 ∧ P[fun ω => ξ ω ^ 2 | 𝓕] ≤ᵐ[P] V ∧
      P[fun ω => |ξ ω| ^ p | 𝓕] ≤ᵐ[P]
        fun ω => (∫ x, |x| ^ p ∂gaussianReal 0 1) * V ω ^ (p / 2) := by
  let : MeasurableSpace Ω := mΩ
  let ξ (ω : Ω) := ∫ x in A, a ω x * W ω x
  let U (ω : Ω) := ∫ ω', (∫ x in A, a ω x * W ω' x) ^ 2 ∂P
  let C := c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
    ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s)
  let V (ω : Ω) := C * ∫ x in A, a ω x ^ 2
  have ht0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.2 hst)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hVm : StronglyMeasurable[𝓕] V := by
    have hm : StronglyMeasurable[𝓕.prod inferInstance]
        (fun z : Ω × EuclideanSpace ℝ (Fin d) => a z.1 z.2 ^ 2) :=
      (ha.pow_const 2).stronglyMeasurable
    exact (@StronglyMeasurable.integral_prod_right' _ _ ℝ 𝓕 _ (volume.restrict A)
      _ _ _ _ hm).const_mul C
  have hV0 (ω) : 0 ≤ V ω := mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hξ, h0, h2, hq⟩ :=
    condMoments_noiseSpatialIntegral hW hG hW0 hp hLp hfreeze h𝓕 hind ha
  have hUV : U ≤ᵐ[P] V := by
    filter_upwards [hfreeze, ha2] with ω hω hω2
    have hm : Measurable fun x => a ω x :=
      (ha.mono (sup_le_sup (MeasurableSpace.comap_mono h𝓕) le_rfl) le_rfl).comp measurable_prodMk_left
    have hb2 : IntegrableOn (fun x => ((Real.toNNReal |a ω x| : ℝ≥0) : ℝ) ^ 2) A := by
      simpa only [Real.coe_toNNReal _ (abs_nonneg _), sq_abs] using hω2
    have hcov' (x y) :
        |∫ ω', (a ω x * W ω' x) * (a ω y * W ω' y) ∂P| ≤
          c * (kernelK k₀ t x y - kernelK k₀ s x y) *
            (Real.toNNReal |a ω x| : ℝ) * (Real.toNNReal |a ω y| : ℝ) := by
      have he : (fun ω' => (a ω x * W ω' x) * (a ω y * W ω' y)) =
          fun ω' => (a ω x * a ω y) * (W ω' x * W ω' y) := funext fun _ => by ring
      rw [he, integral_const_mul, abs_mul, abs_mul,
        Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
      calc
        _ ≤ (|a ω x| * |a ω y|) * (c * (kernelK k₀ t x y - kernelK k₀ s x y)) :=
          mul_le_mul_of_nonneg_left (hcov x y) (by positivity)
        _ = _ := by ring
    have H := integral_sq_noiseSpatialIntegral_le hd hk hst hA hω
      ((continuous_abs.measurable.comp hm).real_toNNReal) hb2 hc (fun x _ y _ => hcov' x y)
    simp only [Function.comp_apply, Real.coe_toNNReal _ (abs_nonneg _), sq_abs] at H
    exact H.trans_eq (by dsimp only [V, C]; ring)
  refine ⟨hξ, hVm, hV0, h0, h2.le.trans hUV, ?_⟩
  refine hq.le.trans ?_
  filter_upwards [hUV] with ω hω
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hω (by linarith))
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

end MatrixChaos.Noise
