module

public import MatrixChaos.Noise.Moments2.EulerStep
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Noise.Moments3.Combine
import MatrixChaos.Noise.Moments2.Products
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! One grid step of the spatially integrated Euler update: conditional moments of the full
Frobenius pairing, obtained by summing the entrywise estimates. -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem noise_frob_mul_eq (M W E' : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    frob M ((β • W) * E') = β * ∑ p : Fin d × Fin d, (M * E'ᵀ) p.1 p.2 * W p.1 p.2 := by
  simp only [frob_eq_sum_entries, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    transpose_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

private theorem noise_sum_sq_le (M E' : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p : Fin d × Fin d, (M * E'ᵀ) p.1 p.2 ^ 2 ≤ frobNorm M ^ 2 * frobNorm E' ^ 2 := by
  rw [← mul_pow, show ∑ p : Fin d × Fin d, (M * E'ᵀ) p.1 p.2 ^ 2 = frobNorm (M * E'ᵀ) ^ 2 by
    rw [frobNorm_sq_eq_sum_entries, Fintype.sum_prod_type]]
  refine pow_le_pow_left₀ (frobNorm_nonneg _) ((frobNorm_mul_le _ _).trans ?_) 2
  rw [noise_frobNorm_transpose]

private theorem ae_integrableOn_noise_frobNorm_sq
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable (fun x => frobNorm (E s ω x) ^ 2) μ := by
  have h (p : Fin d × Fin d) := (noiseEuler_entry_integrability (μ := μ) (Y := Y) hd hS hΩ hne hk hk0 hE hm he
    (Φ := fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) measurable_const (F := frobNorm 1)
    (fun _ => le_rfl) (le_refl s) p.1 p.2 (p := 2) le_rfl).2.1
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin d × Fin d)) fun p _ => hω p
  refine hsum.congr (.of_forall fun x => ?_)
  simp only [Fintype.sum_prod_type, one_mul, transpose_apply]
  rw [frobNorm_sq_eq_sum_entries]
  exact Finset.sum_comm

/-- Conditional moments of one spatially integrated Euler step, for the full Frobenius pairing:
mean zero, variance budget `V` dominated by the frozen energy of the left endpoint, and the
Gaussian `p`-th moment bound. The constants `K, κ` do not depend on the step or the test field. -/
theorem noise_step_moments (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK2 k₀ 1 φ) (hE : IsJointVersion hX β E)
    (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 ≤ κ ∧
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A → IsFiniteMeasure (volume.restrict A) →
      ∀ {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}, Measurable Φ →
      ∀ {F : ℝ}, (∀ x, frobNorm (Φ x) ≤ F) → ∀ {s t : ℝ≥0}, s ≤ t →
      let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
      ∃ ξ V : Ω → ℝ, StronglyMeasurable[ℱ t] ξ ∧ MemLp ξ (ENNReal.ofReal p) P ∧
        StronglyMeasurable[ℱ s] V ∧ (∀ ω, 0 ≤ V ω) ∧
        (∀ᵐ ω ∂P, V ω ≤ κ * ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s) * F ^ 2 *
          ∫ x in A, frobNorm (E s ω x) ^ 2) ∧
        P[ξ | ℱ s] =ᵐ[P] 0 ∧ P[fun ω => ξ ω ^ 2 | ℱ s] ≤ᵐ[P] V ∧
        P[fun ω => |ξ ω| ^ p | ℱ s] ≤ᵐ[P] (fun ω => K * V ω ^ (p / 2)) ∧
        (∀ᵐ ω ∂P, Integrable (fun x => frob (Φ x)
          ((β • (Y t ω x - Y s ω x)) * E s ω x)) (volume.restrict A)) ∧
        (fun ω => ∫ x in A, frob (Φ x) ((β • (Y t ω x - Y s ω x)) * E s ω x)) =ᵐ[P] ξ := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 := Kernel.k2_apply_zero hk
  let ι := Fin d × Fin d
  let N : ℝ := Fintype.card ι
  let G : ℝ := ∫ x, |x| ^ p ∂gaussianReal 0 1
  let B1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let m : ℝ := ∑ q : ι, |isoTensor d σS2 σΩ2 q.1 q.2 q.1 q.2|
  have hG : 0 ≤ G := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hNpos : 0 ≤ N := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨N ^ (p / 2 - 1) * G, β ^ 2 * N * m * B1, mul_nonneg (Real.rpow_nonneg hNpos _) hG,
    by positivity, ?_⟩
  intro A hA hfin Φ hΦm F hΦ s t hst ℱ
  have := hfin
  let a (q : ι) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Φ x * (E s ω x)ᵀ) q.1 q.2
  let W (q : ι) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) q.1 q.2
  let ξq (q : ι) (ω : Ω) := ∫ x in A, a q ω x * W q ω x
  let vq (q : ι) (ω : Ω) := |isoTensor d σS2 σΩ2 q.1 q.2 q.1 q.2| * B1 * ((t : ℝ) - s) *
    Real.exp (-(d : ℝ) * s) * ∫ x in A, a q ω x ^ 2
  have H (q : ι) := condMoments_noiseEuler_entry hd hS hΩ hne hk hE hm he hA hΦm hΦ hst q.1 q.2 hp
  have hI (q : ι) := noiseEuler_entry_integrability (μ := volume.restrict A) hd hS hΩ hne hk1 hk0 hE hm he
    hΦm hΦ hst q.1 q.2 hp
  have hnull : Nonempty ι := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hxm (q : ι) : StronglyMeasurable[ℱ t] (ξq q) := (H q).1
  have hmem (q : ι) : MemLp (ξq q) (ENNReal.ofReal p) P := (H q).2.1
  have hvm (q : ι) : StronglyMeasurable[ℱ s] (vq q) := (H q).2.2.1
  have hv0 (q : ι) (ω : Ω) : 0 ≤ vq q ω := (H q).2.2.2.1 ω
  have h0 (q : ι) : P[ξq q | ℱ s] =ᵐ[P] 0 := (H q).2.2.2.2.1
  have h2 (q : ι) : P[fun ω => ξq q ω ^ 2 | ℱ s] ≤ᵐ[P] vq q := (H q).2.2.2.2.2.1
  have hq (q : ι) : P[fun ω => |ξq q ω| ^ p | ℱ s] ≤ᵐ[P] fun ω => G * vq q ω ^ (p / 2) :=
    (H q).2.2.2.2.2.2
  obtain ⟨hmemS, hVm, hV0, hc0, hc2, hcq⟩ := condMoments_noise_sum (P := P) (𝓕 := ℱ s) hp hG β
    hmem hvm hv0 h0 h2 hq
  have hint (q : ι) : ∀ᵐ ω ∂P, Integrable (fun x => a q ω x * W q ω x) (volume.restrict A) :=
    ((hI q).1.integrable (ENNReal.one_le_ofReal.2 (by linarith))).prod_right_ae
  have hE2 := ae_integrableOn_noise_frobNorm_sq (μ := volume.restrict A) (Y := Y) hd hS hΩ hne hk1 hk0
    hE hm he s
  have hpair (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      frob (Φ x) ((β • (Y t ω x - Y s ω x)) * E s ω x) = β * ∑ q : ι, a q ω x * W q ω x :=
    noise_frob_mul_eq _ _ _ _
  have hall := ae_all_iff.2 hint
  have hall2 := ae_all_iff.2 fun q => (hI q).2.1
  refine ⟨fun ω => β * ∑ q, ξq q ω, fun ω => β ^ 2 * N * ∑ q, vq q ω, ?_, hmemS, hVm, hV0, ?_, hc0, hc2,
    hcq, ?_, ?_⟩
  · have := Finset.stronglyMeasurable_sum (m := ℱ t) Finset.univ fun q _ => hxm q
    simpa only [Finset.sum_apply] using this.const_mul β
  · filter_upwards [hall2, hE2] with ω h2 hE'
    have hc1 : 0 ≤ B1 * ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s) :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)))
        (Real.exp_nonneg _)
    have hsum : ∑ q, ∫ x in A, a q ω x ^ 2 ≤ F ^ 2 * ∫ x in A, frobNorm (E s ω x) ^ 2 := by
      rw [← integral_finsetSum _ fun q _ => h2 q, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun q _ => h2 q) (hE'.const_mul _) fun x => ?_
      refine (noise_sum_sq_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frobNorm_nonneg _) (hΦ x) 2) (sq_nonneg _)
    have hterm (q : ι) : vq q ω ≤ m * (B1 * ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s)) *
        ∫ x in A, a q ω x ^ 2 := by
      have : |isoTensor d σS2 σΩ2 q.1 q.2 q.1 q.2| ≤ m :=
        Finset.single_le_sum (f := fun q : ι => |isoTensor d σS2 σΩ2 q.1 q.2 q.1 q.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hc1)
        (integral_nonneg (μ := volume.restrict A) fun x => sq_nonneg (a q ω x))
      simp only [vq]
      linarith [h']
    calc β ^ 2 * N * ∑ q, vq q ω ≤ β ^ 2 * N * ∑ q, m * (B1 * ((t : ℝ) - s) *
          Real.exp (-(d : ℝ) * s)) * ∫ x in A, a q ω x ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hterm q) (by positivity)
      _ = β ^ 2 * N * (m * (B1 * ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s))) *
          ∑ q, ∫ x in A, a q ω x ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ β ^ 2 * N * (m * (B1 * ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s))) *
          (F ^ 2 * ∫ x in A, frobNorm (E s ω x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  · filter_upwards [hall] with ω h
    exact ((integrable_finsetSum _ fun q _ => h q).const_mul β).congr
      (.of_forall fun x => (hpair ω x).symm)
  · filter_upwards [hall] with ω h
    simp only [hpair, integral_const_mul, integral_finsetSum _ fun q _ => h q, ξq]

end MatrixChaos.Noise
