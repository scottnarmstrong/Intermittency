module

public import MatrixChaos.Noise.CLT.Blocks
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.energyDensity
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.tendsto_condExp_funPairing_sq
import MatrixChaos.Noise.Var.FunPairing

/-! # The conditional variances of the cube contributions

`sections/10-pf-noise.tex:53–54` (Step 4 of the proof of Theorem 4.6): by Lemma 10.1 applied to
`Φ 1_{Q'}`, almost surely `Σ_Q E[ξ_Q² | 𝓕_s] → (c_{γ,k₀}/d) ∫_G tr(Φᵗ Φ 𝓟_s) dx` as `t → ∞`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {Q : Set (EuclideanSpace ℝ (Fin d))}


private theorem memLp_two_indicator {F : ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, frobNorm (Φ x) ≤ F)
    (hQm : MeasurableSet Q) (hQb : Bornology.IsBounded Q) (i j : Fin d) :
    MemLp (fun x => (Q.indicator Φ x) i j) 2 volume := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQb.measure_lt_top (μ := volume)⟩
  have h : (fun x => (Q.indicator Φ x) i j) = Q.indicator (fun x => Φ x i j) := by
    funext x; by_cases hx : x ∈ Q <;> simp [hx]
  rw [h, memLp_indicator_iff_restrict hQm]
  exact MemLp.of_bound (hΦm.eval.eval).aestronglyMeasurable F
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_apply_le_frobNorm _ i j).trans (hΦb x)))

/-- `⟨Φ 1_Q, E_t - E_s⟩` is almost surely the difference of the two pairings. -/
theorem blockPairing_ae_eq (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    {F : ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, frobNorm (Φ x) ≤ F) (hQm : MeasurableSet Q)
    (hQb : Bornology.IsBounded Q) (s t : ℝ≥0) :
    blockPairing E' Φ Q s t =ᵐ[P] fun ω =>
      funPairing (Q.indicator Φ) (E' t ω) - funPairing (Q.indicator Φ) (E' s ω) := by
  obtain ⟨c, r, hr⟩ : ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), Q ⊆ Metric.ball c r :=
    ⟨0, hQb.subset_ball 0 |>.choose, (hQb.subset_ball 0).choose_spec⟩
  have hs : ∀ x, x ∉ Metric.ball c r → Q.indicator Φ x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (hr h)) _
  have hm (i j : Fin d) : Measurable fun x => (Q.indicator Φ x) i j :=
    (hΦm.indicator hQm).eval.eval
  have h2 (i j : Fin d) := memLp_two_indicator hΦm hΦb hQm hQb i j
  filter_upwards [(noiseVar_funPairing hd hk hE' t hm h2 hs).1,
    (noiseVar_funPairing hd hk hE' s hm h2 hs).1] with ω h1 h2
  rw [blockPairing, funPairing, funPairing, funPairing, ← integral_sub h1 h2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [frob_eq_sum_entries, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]


/-- Lemma 10.1 for `Φ 1_Q`: the rescaled conditional variance of `⟨Φ 1_Q, E_t - E_s⟩` converges
almost surely along every sequence `τ → ∞`. -/
theorem tendsto_condExp_blockPairing_sq (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hrad : IsRadial φ) (hγ : (d : ℝ) ≤ β ^ 2) (hE' : IsJointVersion hX β E')
    {F : ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, frobNorm (Φ x) ≤ F) (hQm : MeasurableSet Q)
    (hQb : Bornology.IsBounded Q) (s : ℝ≥0) {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (noiseRho d (β ^ 2) (τ n))⁻¹ ^ 2 *
        (P[fun ω' => blockPairing E' Φ Q s (τ n) ω' ^ 2 |
          augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s]) ω)
      atTop (𝓝 (noiseConst d (β ^ 2) k₀ / d *
        ∫ x in Q, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x))) := by
  obtain ⟨c, r, hr⟩ : ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), Q ⊆ Metric.ball c r :=
    ⟨0, (hQb.subset_ball 0).choose, (hQb.subset_ball 0).choose_spec⟩
  have hF : 0 ≤ F := (frobNorm_nonneg _).trans (hΦb 0)
  have hΦQb : ∀ x, frobNorm (Q.indicator Φ x) ≤ F := fun x => by
    by_cases hx : x ∈ Q
    · simpa [hx] using hΦb x
    · simpa [hx, frobNorm, frob] using hF
  have h := tendsto_condExp_funPairing_sq hd hk hrad hγ hX hE' (hΦm.indicator hQm)
    ⟨F, hΦQb⟩ (c := c) (r := r) (fun x hx => Set.indicator_of_notMem (fun h => hx (hr h)) _) s hτ
  have hae : ∀ᵐ ω ∂P, ∀ n, (P[fun ω' => blockPairing E' Φ Q s (τ n) ω' ^ 2 |
      augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s]) ω =
      (P[fun ω' => (funPairing (Q.indicator Φ) (E' (τ n) ω') -
        funPairing (Q.indicator Φ) (E' s ω')) ^ 2 |
      augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s]) ω := by
    rw [ae_all_iff]
    intro n
    exact condExp_congr_ae ((blockPairing_ae_eq hX hd hk hE' hΦm hΦb hQm hQb s (τ n)).mono
      fun ω hω => by simp only [hω])
  filter_upwards [h, hae] with ω hω hn
  simp only [hn]
  convert hω using 3
  rw [← integral_indicator hQm]
  exact integral_congr_ae (.of_forall fun x => by
    by_cases hx : x ∈ Q <;> simp [hx, frob, transpose_zero])

end MatrixChaos.Noise
