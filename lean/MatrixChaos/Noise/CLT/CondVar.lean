module

public import MatrixChaos.Noise.CLT.Decomp
public import MatrixChaos.Noise.CLT.Approx
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.energyDensity

/-! # Convergence of `E[ζ e^{-v_t/2}]` for the conditional variances

`sections/10-pf-noise.tex:53–55` (Step 4): the conditional variances `v_t = Σ_Q E[ξ_Q² | 𝓕_s]`
converge almost surely, hence `E[ζ e^{-v_t/2}] → E[ζ e^{-V/2}]` by bounded convergence,
`V = (c/d) Σ_Q ∫_{Q'} tr(Φᵗ Φ 𝓟_s)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Bounded convergence along the conditional variances of the blocks. -/
theorem tendsto_integral_mul_exp_condVar (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hrad : IsRadial φ) (hγ : (d : ℝ) ≤ β ^ 2) (hE' : IsJointVersion hX β E') {R F : ℝ}
    (hΦ : IsAdm R F Φ) {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQm : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a)) (n : ℝ≥0)
    {ζ : Ω → ℂ} (hζm : AEStronglyMeasurable ζ P) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, ζ ω * (Real.exp (-(∑ a ∈ T, (P[fun ω' =>
        ((noiseRho d (β ^ 2) t)⁻¹ * blockPairing E' Φ (Q a) n t ω') ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω) / 2) : ℂ) ∂P)
      atTop (𝓝 (∫ ω, ζ ω * (Real.exp (-(noiseConst d (β ^ 2) k₀ / d * ∑ a ∈ T,
        ∫ x in Q a, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P)) := by
  refine tendsto_of_seq_tendsto fun τ hτ => ?_
  have hle := (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))).le n
  have hae : ∀ᵐ ω ∂P, ∀ k, ∀ a ∈ T, (P[fun ω' =>
      ((noiseRho d (β ^ 2) (τ k))⁻¹ * blockPairing E' Φ (Q a) n (τ k) ω') ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω =
      (noiseRho d (β ^ 2) (τ k))⁻¹ ^ 2 * (P[fun ω' => blockPairing E' Φ (Q a) n (τ k) ω' ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω := by
    rw [ae_all_iff]
    intro k
    refine (Filter.eventually_all_finset T).2 fun a _ => ?_
    have h := condExp_smul ((noiseRho d (β ^ 2) (τ k))⁻¹ ^ 2)
      (fun ω' => blockPairing E' Φ (Q a) n (τ k) ω' ^ 2)
      (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) (μ := P)
    have e : (fun ω' => ((noiseRho d (β ^ 2) (τ k))⁻¹ * blockPairing E' Φ (Q a) n (τ k) ω') ^ 2) =
        (noiseRho d (β ^ 2) (τ k))⁻¹ ^ 2 • fun ω' => blockPairing E' Φ (Q a) n (τ k) ω' ^ 2 := by
      funext ω'; simp [mul_pow]
    rw [e]
    filter_upwards [h] with ω hω using hω
  have hlim : ∀ᵐ ω ∂P, ∀ a ∈ T, Tendsto (fun k => (noiseRho d (β ^ 2) (τ k))⁻¹ ^ 2 *
      (P[fun ω' => blockPairing E' Φ (Q a) n (τ k) ω' ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω) atTop
      (𝓝 (noiseConst d (β ^ 2) k₀ / d *
        ∫ x in Q a, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x))) :=
    (Filter.eventually_all_finset T).2 fun a _ =>
      tendsto_condExp_blockPairing_sq hX hd hk hrad hγ hE' hΦ.1 hΦ.2.1 (hQm a) (hQb a) n hτ
  refine tendsto_integral_mul_exp_neg hζm hζ (fun k => ?_) (fun k => ?_) ?_
  · exact (Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable)
  · filter_upwards [(Filter.eventually_all_finset T).2 fun a _ => condExp_nonneg (m :=
      augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) (μ := P)
      (f := fun ω' => ((noiseRho d (β ^ 2) (τ k))⁻¹ * blockPairing E' Φ (Q a) n (τ k) ω') ^ 2)
      (.of_forall fun ω' => (sq_nonneg _ : (0 : ℝ) ≤ _))] with ω h
    exact Finset.sum_nonneg fun a ha => h a ha
  · filter_upwards [hae, hlim] with ω h1 h2
    have e : (fun k => ∑ a ∈ T, (P[fun ω' =>
        ((noiseRho d (β ^ 2) (τ k))⁻¹ * blockPairing E' Φ (Q a) n (τ k) ω') ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω) =
        fun k => ∑ a ∈ T, (noiseRho d (β ^ 2) (τ k))⁻¹ ^ 2 * (P[fun ω' =>
          blockPairing E' Φ (Q a) n (τ k) ω' ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω := by
      funext k; exact Finset.sum_congr rfl fun a ha => h1 k a ha
    rw [e, Finset.mul_sum]
    exact tendsto_finsetSum _ fun a ha => h2 a ha

end MatrixChaos.Noise
