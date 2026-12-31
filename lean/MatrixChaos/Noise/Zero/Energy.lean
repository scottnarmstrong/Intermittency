module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Energy.Restart.Integrability

/-! If `𝓜_∞ = 0`, then `∫ tr(Φᵗ Φ d𝓜_s) → 0` along integer times, for every bounded `Φ` with
bounded support (the use of Theorem 4.5(iii) in 10:59). `Φ` need not be continuous: it is dominated
by a continuous cutoff. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ}

private theorem noiseZero_frob_gram_bounds (A B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frob (Aᵀ * A) (Bᵀ * B) ∧ frob (Aᵀ * A) (Bᵀ * B) ≤ frobNorm A ^ 2 * (Bᵀ * B).trace := by
  have h1 : frob (Aᵀ * A) (Bᵀ * B) = frobNorm (A * Bᵀ) ^ 2 := by
    rw [frobNorm_sq_eq_sum_entries]
    simp only [pow_two]
    rw [← frob_eq_sum_entries]
    simp only [frob, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have h2 : (Bᵀ * B).trace = frobNorm Bᵀ ^ 2 := by
    rw [frobNorm_sq_eq_sum_entries]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, ← pow_two]
  rw [h1, h2, ← mul_pow]
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- On the event where the energy limit vanishes, `∫ (Φᵗ Φ) : 𝓟_s dx → 0` as `s → ∞` along the
integers, almost surely. -/
theorem noiseZero_tendsto_integral_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsContJointVersion hX β E')
    (hν : IsEnergyLimit hX β ν dens) (hν0 : ∀ᵐ ω ∂P, ν ω = 0)
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hΦb : ∀ x, frobNorm (Φ x) ≤ C) {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hΦs : ∀ x, x ∉ Metric.ball c r → Φ x = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℕ =>
      ∫ x, frob ((Φ x)ᵀ * Φ x) (energyDensity σS2 σΩ2 β E' s ω x)) atTop (𝓝 0) := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 (r + 1 - dist x c)) with hg
  have hgc : Continuous g := by fun_prop
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall c (r + 1)) fun x hx => ?_
    rw [Metric.mem_closedBall, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hg0 (x) : 0 ≤ g x := le_max_left _ _
  have hg1 : ∀ x ∈ Metric.ball c r, g x = 1 := by
    intro x hx
    rw [Metric.mem_ball] at hx
    simp only [hg]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  filter_upwards [hν.2 E' hE', hν0, ae_all_iff.2 fun s : ℕ =>
    Energy.ae_locallyIntegrable_energyDensity hd hS hΩ hk₀ hk₀1 hE'.2.2 s] with ω hlim h0 hint
  set D : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun s x => energyDensity σS2 σΩ2 β E' s ω x with hD
  have hi (s : ℕ) (i : Fin d) : Integrable fun x => g x * D s x i i :=
    (hint s i i).integrable_smul_left_of_hasCompactSupport hgc hgs
  have htr : Tendsto (fun s : ℕ => (energyM σS2 σΩ2 β E' s g ω).trace) atTop (𝓝 0) := by
    have h := (hlim g hgc hgs).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    have hz : matrixIntegral (ν ω) (fun x => g x • dens ω x) = 0 := by
      ext i j
      simp [matrixIntegral, h0]
    rw [hz] at h
    simpa [Function.comp_def] using (continuous_id.matrix_trace.tendsto _).comp h
  have htr_eq (s : ℕ) :
      (energyM σS2 σΩ2 β E' s g ω).trace = ∫ x, g x * (D s x).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hi s i]
    rfl
  have hpt (s : ℕ) (x) : 0 ≤ frob ((Φ x)ᵀ * Φ x) (D s x) ∧
      frob ((Φ x)ᵀ * Φ x) (D s x) ≤ C ^ 2 * (g x * (D s x).trace) := by
    set e := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * (s : ℝ≥0)))
    have he : 0 ≤ e := Real.exp_nonneg _
    have hf : frob ((Φ x)ᵀ * Φ x) (D s x) =
        e * frob ((Φ x)ᵀ * Φ x) ((E' s ω x)ᵀ * E' s ω x) := by
      simp only [hD, energyDensity, e, frob, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have ht : (D s x).trace = e * ((E' s ω x)ᵀ * E' s ω x).trace := by
      simp only [hD, energyDensity, e, trace_smul, smul_eq_mul]
    obtain ⟨hl, hu⟩ := noiseZero_frob_gram_bounds (Φ x) (E' s ω x)
    have htr0 : 0 ≤ ((E' s ω x)ᵀ * E' s ω x).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    rw [hf, ht]
    refine ⟨mul_nonneg he hl, ?_⟩
    by_cases hx : x ∈ Metric.ball c r
    · rw [hg1 x hx, one_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (frobNorm_nonneg _) (hΦb x) 2) htr0)) he
    · have hz : frob ((Φ x)ᵀ * Φ x) ((E' s ω x)ᵀ * E' s ω x) = 0 := by
        simp [hΦs x hx, frob]
      rw [hz, mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hg0 x) (mul_nonneg he htr0))
  have hub (s : ℕ) : ∫ x, frob ((Φ x)ᵀ * Φ x) (D s x) ≤
      C ^ 2 * (energyM σS2 σΩ2 β E' s g ω).trace := by
    rw [htr_eq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => (hpt s x).1) (Integrable.const_mul ?_ _)
      (.of_forall fun x => (hpt s x).2)
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => hi s i
  exact squeeze_zero (fun s => integral_nonneg fun x => (hpt s x).1) hub
    (by simpa using htr.const_mul (C ^ 2))

end MatrixChaos.Noise
