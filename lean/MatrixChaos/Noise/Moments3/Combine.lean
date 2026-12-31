module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.Fintype.Card

/-! Finite sums of conditionally centred variables with conditional `p`-th moment bounds. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos.Noise

private theorem noise_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {r : ℝ} (hr : 1 ≤ r) : ∑ i ∈ s, x i ^ r ≤ (∑ i ∈ s, x i) ^ r := by
  have h1 (i) (hi : i ∈ s) : x i ^ r ≤ x i * (∑ j ∈ s, x j) ^ (r - 1) := by
    calc x i ^ r = x i * x i ^ (r - 1) := by
          rw [← Real.rpow_one_add' (hx i) (by linarith)]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i)
          (Finset.single_le_sum (fun j _ => hx j) hi) (by linarith)) (hx i)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Real.rpow_one_add' (Finset.sum_nonneg fun j _ => hx j) (by linarith)]
  ring_nf
  exact le_rfl

private theorem noise_condExp_sum {ι : Type*} [Fintype ι] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : MeasurableSpace Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) :
    P[fun ω => ∑ i, f i ω | 𝓕] =ᵐ[P] fun ω => ∑ i, P[f i | 𝓕] ω := by
  let : MeasurableSpace Ω := mΩ
  have := condExp_finsetSum (μ := P) (s := Finset.univ) (fun i _ => hf i) 𝓕
  rw [show (∑ i, f i) = fun ω => ∑ i, f i ω from funext fun ω => Finset.sum_apply ω _ _] at this
  filter_upwards [this] with ω h
  rw [h]
  simp only [Finset.sum_apply]

/-- A constant multiple of a finite sum of conditionally centred variables with conditional
second and `p`-th moment bounds has the same bounds, with the variance budget `c² N Σ vᵢ`. -/
theorem condMoments_noise_sum {ι : Type*} [Fintype ι] [Nonempty ι] {p K : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : MeasurableSpace Ω} (c : ℝ) {ξ v : ι → Ω → ℝ}
    (hξ : ∀ i, MemLp (ξ i) (ENNReal.ofReal p) P) (hvm : ∀ i, StronglyMeasurable[𝓕] (v i))
    (hv0 : ∀ i ω, 0 ≤ v i ω) (h0 : ∀ i, P[ξ i | 𝓕] =ᵐ[P] 0)
    (h2 : ∀ i, P[fun ω => ξ i ω ^ 2 | 𝓕] ≤ᵐ[P] v i)
    (hq : ∀ i, P[fun ω => |ξ i ω| ^ p | 𝓕] ≤ᵐ[P] fun ω => K * v i ω ^ (p / 2)) :
    let N : ℝ := Fintype.card ι
    let x (ω : Ω) := c * ∑ i, ξ i ω
    let V (ω : Ω) := c ^ 2 * N * ∑ i, v i ω
    MemLp x (ENNReal.ofReal p) P ∧ StronglyMeasurable[𝓕] V ∧ (∀ ω, 0 ≤ V ω) ∧
      P[x | 𝓕] =ᵐ[P] 0 ∧ P[fun ω => x ω ^ 2 | 𝓕] ≤ᵐ[P] V ∧
      P[fun ω => |x ω| ^ p | 𝓕] ≤ᵐ[P] fun ω => N ^ (p / 2 - 1) * K * V ω ^ (p / 2) := by
  intro N x V
  let : MeasurableSpace Ω := mΩ
  have hp0 : 0 < p := by linarith
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hmem : MemLp x (ENNReal.ofReal p) P :=
    (memLp_finsetSum _ fun i _ => hξ i).const_mul c
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hI (i) : Integrable (ξ i) P := (hξ i).integrable h1p
  have hI2 (i) : Integrable (fun ω => ξ i ω ^ 2) P := ((hξ i).mono_exponent h2p).integrable_sq
  have hIp (i) : Integrable (fun ω => |ξ i ω| ^ p) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using (hξ i).integrable_norm_rpow'
  have hmeasV : StronglyMeasurable[𝓕] V := by
    have := (Finset.stronglyMeasurable_sum (m := 𝓕) Finset.univ fun i _ => hvm i)
    have h := this.const_mul (c ^ 2 * N)
    simpa only [V, Finset.sum_apply] using h
  have hV0 (ω) : 0 ≤ V ω := mul_nonneg (mul_nonneg (sq_nonneg c) hN.le)
    (Finset.sum_nonneg fun i _ => hv0 i ω)
  have hae0 := ae_all_iff.2 h0
  have hae2 := ae_all_iff.2 h2
  have haeq := ae_all_iff.2 hq
  have hsum0 : P[fun ω => ∑ i, ξ i ω | 𝓕] =ᵐ[P] 0 := by
    filter_upwards [noise_condExp_sum (P := P) (𝓕 := 𝓕) (f := ξ) hI, hae0] with ω h hω
    rw [h]
    exact Finset.sum_eq_zero fun i _ => hω i
  refine ⟨hmem, hmeasV, hV0, ?_, ?_, ?_⟩
  · have := condExp_smul (μ := P) c (fun ω => ∑ i, ξ i ω) 𝓕
    filter_upwards [this, hsum0] with ω h hω
    have h' : P[fun ω => c * ∑ i, ξ i ω | 𝓕] ω = c * P[fun ω => ∑ i, ξ i ω | 𝓕] ω := h
    change P[fun ω => c * ∑ i, ξ i ω | 𝓕] ω = 0
    rw [h', hω]; simp
  · have hle : (fun ω => x ω ^ 2) ≤ fun ω => c ^ 2 * N * ∑ i, ξ i ω ^ 2 := fun ω => by
      simp only [x, mul_pow]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq) (sq_nonneg c)
    have hint : Integrable (fun ω => c ^ 2 * N * ∑ i, ξ i ω ^ 2) P :=
      (integrable_finsetSum _ fun i _ => hI2 i).const_mul _
    have hint' : Integrable (fun ω => x ω ^ 2) P := (hmem.mono_exponent h2p).integrable_sq
    refine (condExp_mono hint' hint (.of_forall hle)).trans ?_
    have h3 := condExp_smul (μ := P) (c ^ 2 * N) (fun ω => ∑ i, ξ i ω ^ 2) 𝓕
    have h4 := noise_condExp_sum (P := P) (𝓕 := 𝓕) (f := fun i ω => ξ i ω ^ 2) hI2
    filter_upwards [h3, h4, hae2] with ω h3 h4 h5
    change _ ≤ V ω
    have h3' : P[fun ω => c ^ 2 * N * ∑ i, ξ i ω ^ 2 | 𝓕] ω =
        c ^ 2 * N * P[fun ω => ∑ i, ξ i ω ^ 2 | 𝓕] ω := h3
    rw [h3', h4]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h5 i)
      (mul_nonneg (sq_nonneg c) hN.le)
  · have hle : (fun ω => |x ω| ^ p) ≤ fun ω => |c| ^ p * N ^ (p - 1) * ∑ i, |ξ i ω| ^ p := fun ω => by
      simp only [x, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0.le).trans ?_
      have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := fun i => |ξ i ω|)
        (p := p) (by linarith) (fun i _ => abs_nonneg _)
      simpa only [Finset.card_univ, N] using this
    have hint : Integrable (fun ω => |c| ^ p * N ^ (p - 1) * ∑ i, |ξ i ω| ^ p) P :=
      (integrable_finsetSum _ fun i _ => hIp i).const_mul _
    have hint' : Integrable (fun ω => |x ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hmem.integrable_norm_rpow'
    refine (condExp_mono hint' hint (.of_forall hle)).trans ?_
    have h3 := condExp_smul (μ := P) (|c| ^ p * N ^ (p - 1)) (fun ω => ∑ i, |ξ i ω| ^ p) 𝓕
    have h4 := noise_condExp_sum (P := P) (𝓕 := 𝓕) (f := fun i ω => |ξ i ω| ^ p) hIp
    filter_upwards [h3, h4, haeq] with ω h3 h4 h5
    change _ ≤ N ^ (p / 2 - 1) * K * V ω ^ (p / 2)
    have h3' : P[fun ω => |c| ^ p * N ^ (p - 1) * ∑ i, |ξ i ω| ^ p | 𝓕] ω =
        |c| ^ p * N ^ (p - 1) * P[fun ω => ∑ i, |ξ i ω| ^ p | 𝓕] ω := h3
    rw [h3', h4]
    have hsum := noise_sum_rpow_le_rpow_sum Finset.univ (fun i => hv0 i ω) (r := p / 2) (by linarith)
    have hc : 0 ≤ |c| ^ p * N ^ (p - 1) := by positivity
    calc _ ≤ |c| ^ p * N ^ (p - 1) * ∑ i, K * v i ω ^ (p / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h5 i) hc
      _ = |c| ^ p * N ^ (p - 1) * K * ∑ i, v i ω ^ (p / 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ |c| ^ p * N ^ (p - 1) * K * (∑ i, v i ω) ^ (p / 2) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hc hK)
      _ = _ := by
          have hc2 : (c ^ 2) ^ (p / 2) = |c| ^ p := by
            rw [← sq_abs c, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
            norm_num
            ring_nf
          have hNp : N ^ (p - 1) = N ^ (p / 2 - 1) * N ^ (p / 2) := by
            rw [← Real.rpow_add hN]; ring_nf
          simp only [V]
          rw [Real.mul_rpow (mul_nonneg (sq_nonneg c) hN.le) (Finset.sum_nonneg fun i _ => hv0 i ω),
            Real.mul_rpow (sq_nonneg c) hN.le, hc2, hNp]
          ring

end MatrixChaos.Noise
