module

public import MatrixChaos.Noise.CLT.CondVar
public import MatrixChaos.Noise.CLT.Moment
public import MatrixChaos.Noise.CLT.Rest
public import MatrixChaos.Noise.CLT.Boundary
public import MatrixChaos.Frozen.Defs.energyDensity
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The estimate for fixed cubes `L` and split time `n`

`sections/10-pf-noise.tex:44–55`: for `t ≥ n`, `E[ζ e^{iρ_t⁻¹⟨Φ,E_t⟩}]` is within
`2 M_L e^{-κ n} + (K F² (2d/L)(2R+3)^d)^{1/2} + ε` of `E[ζ e^{-V_Q/2}]` once `t` is large. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Complex
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem tendsto_inv_noiseRho (hγ : (d : ℝ) ≤ β ^ 2) :
    Tendsto (fun t : ℝ≥0 => (noiseRho d (β ^ 2) t)⁻¹) atTop (𝓝 0) := by
  unfold noiseRho
  have hco : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  by_cases h : β ^ 2 = d
  · simp only [h, ite_true]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hco)
  · have hlt : (d : ℝ) < β ^ 2 := lt_of_le_of_ne hγ (Ne.symm h)
    simp only [h, ite_false]
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp ?_)
    exact (hco.const_mul_atTop (show 0 < (β ^ 2 - d) / 2 by linarith)).congr fun t => by ring

/-- The estimate at fixed `L` and `n`. -/
theorem approx_step (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ)
    (hγ : (d : ℝ) ≤ β ^ 2) (hE' : IsJointVersion hX β E') {p : ℝ} (hp2 : 2 < p) (hp3 : p ≤ 3)
    (hsub : energyExponent d (1 / 2) β * (p / 2) < 2 * d) {R F : ℝ} (hΦ : IsAdm R F Φ)
    (hR : 0 ≤ R) {s0 : ℝ≥0} {ζ : Ω → ℂ}
    (hζm : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) s0] ζ) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 2 ≤ L → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      Real.log L ≤ n → 1 ≤ n → s0 ≤ n → ∀ ε > 0, ∀ᶠ t : ℝ≥0 in atTop,
      ‖(∫ ω, ζ ω * cexp (((noiseRho d (β ^ 2) t)⁻¹ * funPairing Φ (E' t ω) : ℝ) * I) ∂P) -
        ∫ ω, ζ ω * (Real.exp (-(noiseConst d (β ^ 2) k₀ / d * ∑ a ∈ cubeIndexBox d R (L * Real.exp (-n)),
          ∫ x in innerCube (Real.exp (-n)) L a,
            frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P‖ ≤
        2 * (M * Real.exp (-κ * n)) + Real.sqrt (K * (F ^ 2 * (2 * d / L * (2 * R + 3) ^ d))) + ε := by
  obtain ⟨κ, hκ, hM⟩ := block_moment_bound hX hd hk hγ hE' hp2 hp3 hsub hΦ hR
  obtain ⟨K, hK, hrem⟩ := exists_integral_abs_remainder_le hX hd hk hrad hγ hE' hΦ
  refine ⟨κ, hκ, K, hK, fun L hL => ?_⟩
  obtain ⟨M, hM0, hMb⟩ := hM L hL
  refine ⟨M, hM0, fun n hn hn1 hns ε hε => ?_⟩
  have hL0 : 0 < L := by linarith
  have hr : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hrL : L * Real.exp (-(n : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (Real.log_le_iff_le_exp hL0).1 hn
  set T := cubeIndexBox d R (L * Real.exp (-n))
  set Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := innerCube (Real.exp (-n)) L with hQdef
  have hQm : ∀ a, MeasurableSet (Q a) := fun a => measurableSet_innerCube _ _ a
  have hQb : ∀ a, Bornology.IsBounded (Q a) := fun a => isBounded_innerCube _ _ a
  have hQ : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (Q a) (Q b) := fun a _ b _ hab =>
    (disjoint_outerCube (mul_pos hL0 hr) hab).mono (innerCube_subset_outerCube hr a)
      (innerCube_subset_outerCube hr b)
  have hζm' : AEStronglyMeasurable ζ P :=
    (hζm.mono ((augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))).le s0)).aestronglyMeasurable
  have hζn : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) (n : ℝ≥0)] ζ :=
    hζm.mono ((augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))).mono hns)
  have hB := integral_sub_sum_le_two hΦ hR hr hL hrL
  have hn1' : (1 : ℝ≥0) ≤ n := by exact_mod_cast hn1
  have hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b,
      Real.exp (-((n : ℝ≥0) : ℝ)) ≤ ‖x - y‖ := fun a _ b _ hab x hx y hy => by
    have := two_mul_le_norm_sub_of_innerCube hr hab hx hy hL0
    simp only [NNReal.coe_natCast]
    linarith
  have h2 := tendsto_integral_mul_exp_condVar hX hd hk hrad hγ hE' hΦ T Q hQm hQb (n : ℝ≥0) hζm' hζ
  have h3 := tendsto_inv_noiseRho (d := d) hγ
  set Bn := Real.sqrt (K * noiseRho d (β ^ 2) n ^ 2 * ∫ x, frobNorm (Φ x) ^ 2)
  have e1 := (Metric.tendsto_nhds.1 h2 (ε / 2) (by positivity))
  have e2 := (h3.mul_const Bn).eventually (gt_mem_nhds (show (0 : ℝ) * Bn < ε / 2 by
    rw [zero_mul]; positivity))
  filter_upwards [e1, e2, eventually_ge_atTop (n : ℝ≥0)] with t ht1 ht2 htn
  obtain ⟨hmom, hsum⟩ := hMb n hn t htn
  have hL1 := norm_integral_mul_exp_blocks_le hX hd hk hE' hΦ.1 hΦ.2.1 T Q hQm hQb (n : ℝ≥0) t htn
    hsep (noiseRho d (β ^ 2) t)⁻¹ hp2 hp3 hmom hζn hζ
  set ρ := (noiseRho d (β ^ 2) t)⁻¹ with hρdef
  have hdec := funPairing_decomp_ae hX hd hk hE' hΦ T Q hQm hQb hQ (n : ℝ≥0) t
  have hrb := hrem T Q hQm hQ hB (n : ℝ≥0) t hn1' htn
  set r : Ω → ℝ := fun ω => funPairing ((⋃ a ∈ T, Q a)ᶜ.indicator Φ) (E' t ω) +
    funPairing ((⋃ a ∈ T, Q a).indicator Φ) (E' n ω) with hr_def
  have hG : MeasurableSet (⋃ a ∈ T, Q a) := T.measurableSet_biUnion fun a _ => hQm a
  have ir : Integrable r P := ((hΦ.indicator hG.compl).integrable_funPairing hX hd hk hE' t).add
    ((hΦ.indicator hG).integrable_funPairing hX hd hk hE' n)
  have ix := (hΦ.integrable_funPairing hX hd hk hE' t (P := P)).const_mul ρ
  have hxy : ∀ᵐ ω ∂P, ρ * funPairing Φ (E' t ω) - ∑ a ∈ T, ρ * blockPairing E' Φ (Q a) n t ω =
      ρ * r ω := by
    filter_upwards [hdec] with ω h
    rw [h, ← Finset.mul_sum]; simp only [hr_def]; ring
  have iy : AEStronglyMeasurable (fun ω => ∑ a ∈ T, ρ * blockPairing E' Φ (Q a) n t ω) P := by
    refine (ix.aestronglyMeasurable.sub (ir.const_mul ρ).aestronglyMeasurable).congr ?_
    filter_upwards [hxy] with ω h
    simp only [Pi.sub_apply]; linarith
  have hnorm := norm_integral_mul_cexp_sub_le hζm' hζ ix.aestronglyMeasurable iy
    ((ir.const_mul ρ).congr (hxy.mono fun ω h => h.symm))
  have hint : ∫ ω, |ρ * funPairing Φ (E' t ω) - ∑ a ∈ T, ρ * blockPairing E' Φ (Q a) n t ω| ∂P =
      ∫ ω, |ρ * r ω| ∂P := integral_congr_ae (hxy.mono fun ω h => by dsimp only; rw [h])
  rw [hint] at hnorm
  rw [dist_eq_norm] at ht1
  have key := norm_sub_le_norm_sub_add_norm_sub
    (∫ ω, ζ ω * cexp (((ρ * funPairing Φ (E' t ω) : ℝ) : ℂ) * I) ∂P)
    (∫ ω, ζ ω * cexp ((∑ a ∈ T, ρ * blockPairing E' Φ (Q a) n t ω : ℝ) * I) ∂P)
    (∫ ω, ζ ω * (Real.exp (-(noiseConst d (β ^ 2) k₀ / d * ∑ a ∈ T,
      ∫ x in Q a, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P)
  have key2 := norm_sub_le_norm_sub_add_norm_sub
    (∫ ω, ζ ω * cexp ((∑ a ∈ T, ρ * blockPairing E' Φ (Q a) n t ω : ℝ) * I) ∂P)
    (∫ ω, ζ ω * (Real.exp (-(∑ a ∈ T, (P[fun ω' => (ρ * blockPairing E' Φ (Q a) n t ω') ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n]) ω) / 2) : ℂ) ∂P)
    (∫ ω, ζ ω * (Real.exp (-(noiseConst d (β ^ 2) k₀ / d * ∑ a ∈ T,
      ∫ x in Q a, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P)
  have hBn : ρ * Bn < ε / 2 := ht2
  have hsum' := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end MatrixChaos.Noise
