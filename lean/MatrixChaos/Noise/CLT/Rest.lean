module

public import MatrixChaos.Noise.CLT.Boundary
public import MatrixChaos.Noise.CLT.Remainder
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.noiseRho
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Var.FunPairing

/-! # The remainder terms of the decomposition

`sections/10-pf-noise.tex:40–43, 57`: the boundary layers `Φ - Φ'` contribute at most
`(K F² |layers|)^{1/2}` in `L¹` at time `t` (Lemma 10.1 / `L²` bound), and `⟨Φ', E_s⟩` contributes
`O(ρ_s)` which becomes negligible after dividing by `ρ_t → ∞`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem IsAdm.integrable_funPairing (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {R F : ℝ} (h : IsAdm R F Φ) (t : ℝ≥0) :
    Integrable (fun ω => funPairing Φ (E' t ω)) P :=
  (noiseVar_funPairing hd hk hE' t (fun _ _ => h.1.eval.eval) h.memLp_entry h.2.2).2.1.integrable
    one_le_two

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem inv_mul_sqrt_le {ρ K X : ℝ} (hρ : 0 ≤ ρ) :
    ρ⁻¹ * Real.sqrt (K * ρ ^ 2 * X) ≤ Real.sqrt (K * X) := by
  have e : K * ρ ^ 2 * X = ρ ^ 2 * (K * X) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ, ← mul_assoc]
  have h1 : ρ⁻¹ * ρ ≤ 1 := by
    rcases hρ.eq_or_lt with h | h
    · simp [← h]
    · rw [inv_mul_cancel₀ h.ne']
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1)

/-- The `L¹` size of the remainder `ρ_t⁻¹ (⟨Φ 1_{Gᶜ}, E_t⟩ + ⟨Φ 1_G, E_n⟩)`. -/
theorem exists_integral_abs_remainder_le (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ)
    (hγ : (d : ℝ) ≤ β ^ 2) (hE' : IsJointVersion hX β E') {R F : ℝ} (hΦ : IsAdm R F Φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
      (_hQm : ∀ a, MeasurableSet (Q a))
      (_hQ : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (Q a) (Q b)) {B : ℝ}
      (_hB : (∫ x, frobNorm (Φ x) ^ 2) - ∑ a ∈ T, ∫ x in Q a, frobNorm (Φ x) ^ 2 ≤ B)
      (n t : ℝ≥0), 1 ≤ n → n ≤ t →
      ∫ ω, |(noiseRho d (β ^ 2) t)⁻¹ * (funPairing ((⋃ a ∈ T, Q a)ᶜ.indicator Φ) (E' t ω) +
          funPairing ((⋃ a ∈ T, Q a).indicator Φ) (E' n ω))| ∂P ≤
        Real.sqrt (K * B) + (noiseRho d (β ^ 2) t)⁻¹ *
          Real.sqrt (K * noiseRho d (β ^ 2) n ^ 2 * ∫ x, frobNorm (Φ x) ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_abs_funPairing_le hX hd hk hrad hγ hE'
  refine ⟨C * (1 + (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal),
    by positivity, fun {ι} T Q hQm hQ {B} hB n t hn hnt => ?_⟩
  set K := C * (1 + (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal)
  set G := ⋃ a ∈ T, Q a
  have hG : MeasurableSet G := T.measurableSet_biUnion fun a _ => hQm a
  have hρ (u : ℝ≥0) : 0 ≤ noiseRho d (β ^ 2) u := by
    unfold noiseRho; split
    · exact Real.sqrt_nonneg _
    · exact Real.exp_nonneg _
  have hint := integrable_frobNorm_sq hΦ
  have h1 := hΦ.indicator hG.compl
  have h2 := hΦ.indicator hG
  have hsum : ∑ a ∈ T, ∫ x in Q a, frobNorm (Φ x) ^ 2 = ∫ x in G, frobNorm (Φ x) ^ 2 :=
    (integral_biUnion_finset T (fun a _ => hQm a) hQ fun a _ => hint.integrableOn).symm
  have hRn : ∫ x, frobNorm ((Gᶜ.indicator Φ) x) ^ 2 ≤ B := by
    have : ∫ x, frobNorm ((Gᶜ.indicator Φ) x) ^ 2 = ∫ x in Gᶜ, frobNorm (Φ x) ^ 2 := by
      rw [← integral_indicator hG.compl]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ G <;> simp [hx, frobNorm, frob]
    rw [this]
    have := integral_add_compl hG hint
    rw [hsum] at hB
    linarith
  have hm1 : ∫ ω, |funPairing (Gᶜ.indicator Φ) (E' t ω)| ∂P ≤ Real.sqrt (K * (noiseRho d (β ^ 2) t ^ 2 *
      ∫ x, frobNorm ((Gᶜ.indicator Φ) x) ^ 2)) := by
    refine (hbd 0 R h1.1 h1.2.1 h1.2.2 t (hn.trans hnt)).trans ?_
    rw [mul_assoc]
  have hm2 : ∫ ω, |funPairing (G.indicator Φ) (E' n ω)| ∂P ≤
      Real.sqrt (K * noiseRho d (β ^ 2) n ^ 2 * ∫ x, frobNorm (Φ x) ^ 2) := by
    refine (hbd 0 R h2.1 h2.2.1 h2.2.2 n hn).trans (Real.sqrt_le_sqrt ?_)
    have : ∫ x, frobNorm ((G.indicator Φ) x) ^ 2 ≤ ∫ x, frobNorm (Φ x) ^ 2 := by
      refine integral_mono (integrable_frobNorm_sq h2) hint fun x => ?_
      by_cases hx : x ∈ G
      · simp [hx]
      · simp [hx, frobNorm, frob]
    have hK0 : 0 ≤ K * noiseRho d (β ^ 2) n ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hK0]
  have ia := (h1.integrable_funPairing hX hd hk hE' t (P := P))
  have ib := (h2.integrable_funPairing hX hd hk hE' n (P := P))
  have hρi : 0 ≤ (noiseRho d (β ^ 2) t)⁻¹ := inv_nonneg.2 (hρ t)
  have hle : ∫ ω, |(noiseRho d (β ^ 2) t)⁻¹ * (funPairing (Gᶜ.indicator Φ) (E' t ω) +
      funPairing (G.indicator Φ) (E' n ω))| ∂P ≤
      (noiseRho d (β ^ 2) t)⁻¹ * ∫ ω, |funPairing (Gᶜ.indicator Φ) (E' t ω)| ∂P +
      (noiseRho d (β ^ 2) t)⁻¹ * ∫ ω, |funPairing (G.indicator Φ) (E' n ω)| ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ia.abs.const_mul _)
      (ib.abs.const_mul _)]
    refine integral_mono (((ia.add ib).const_mul _).abs) ((ia.abs.const_mul _).add
      (ib.abs.const_mul _)) fun ω => ?_
    simp only [abs_mul, abs_of_nonneg hρi, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hρi
  refine hle.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hm2 hρi))
  refine (mul_le_mul_of_nonneg_left hm1 hρi).trans ?_
  refine le_trans ?_ (inv_mul_sqrt_le (ρ := noiseRho d (β ^ 2) t) (K := K) (X := B) (hρ t))
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hρi
  have hK0 : 0 ≤ K * noiseRho d (β ^ 2) t ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hRn hK0]

end MatrixChaos.Noise
