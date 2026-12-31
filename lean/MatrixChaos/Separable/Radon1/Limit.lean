module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Common.RandDist.PairingLimit
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Local convergence on a common event for all tests

The mean-square local Sobolev convergence from Theorem 4.4(i) supplies a subsequence
on which one can test against the random smooth fields in Section 8, line 39.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}

private theorem radon_fieldDistribution_ae (hE : IsJointVersion hX β E)
    (hc : ∀ t ω i j, Continuous fun x => E t ω x i j) (t : ℝ≥0) :
    ∃ U : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution U ∧
        ∀ᵐ ω ∂P, ∀ Φ, matPairing Φ (U ω) = funPairing (testMatrix Φ) (E t ω) := by
  apply RandDist.exists_randomDistribution_of_field (hE.1 t)
  intro k
  exact .of_forall fun ω i j =>
    ((RandDist.cutoff d k).continuous.mul (hc t ω i j)).integrable_of_hasCompactSupport
      (RandDist.cutoff d k).hasCompactSupport.mul_right

omit [IsProbabilityMeasure P] in
private theorem radon_exists_cofinal_ae_zero {Q : ℝ≥0 → Ω → ℝ≥0∞}
    (hm : ∀ t, AEMeasurable (Q t) P)
    (ht : Tendsto (fun t => ∫⁻ ω, Q t ω ∂P) atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ≥0, Tendsto a atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => Q (a n) ω) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧
      ∫⁻ ω, Q t ω ∂P < (2⁻¹ : ℝ≥0∞) ^ n := by
    have hpos : 0 < (2⁻¹ : ℝ≥0∞) ^ n := pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    exact ((eventually_ge_atTop (n : ℝ≥0)).and (ht.eventually (gt_mem_nhds hpos))).exists
  choose a ha hsmall using hex
  refine ⟨a, tendsto_atTop_mono ha tendsto_natCast_atTop_atTop, ?_⟩
  have hfin : ∫⁻ ω, ∑' n, Q (a n) ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum (fun n => hm (a n))]
    exact ((ENNReal.tsum_le_tsum fun n => (hsmall n).le).trans_lt
      (by rw [ENNReal.tsum_geometric_two]; norm_num)).ne
  exact (ae_lt_top' (AEMeasurable.tsum fun n => hm (a n)) hfin).mono fun _ h =>
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

/-- A common sequence of finite-time fields converges against every test supported
in the fixed ball, on a single full-measure event. -/
theorem exists_tendsto_funPairing_radon (hE : IsJointVersion hX β E)
    (hc : ∀ t ω i j, Continuous fun x => E t ω x i j) (hM : IsSepChaosLimit hX β M)
    (j : ℕ) {s : ℝ} (hs : β ^ 2 * tensorC σS2 σΩ2 / 2 < s) :
    ∃ a : ℕ → ℝ≥0, Tendsto a atTop atTop ∧ ∀ᵐ ω ∂P,
      ∀ (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
        (∀ i l, tsupport (Φ i l) ⊆ RandDist.supportBall d j) →
        Tendsto (fun n => funPairing (testMatrix Φ) (E (a n) ω)) atTop (𝓝 (matPairing Φ (M ω))) := by
  let χ := RandDist.cutoff d j
  let F (t : ℝ≥0) (ω : Ω)
      (Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :=
    funPairing (testMatrix (testSmul χ Φ)) (E t ω) - matPairing (testSmul χ Φ) (M ω)
  let N (t : ℝ≥0) (ω : Ω) := sobolevNegNorm s (F t ω)
  have hNm (t : ℝ≥0) : AEMeasurable (N t) P := by
    obtain ⟨U, _, hU⟩ := radon_fieldDistribution_ae hE hc t
    refine RandDist.aemeasurable_sobolevNegNorm s (fun Φ =>
      (RandDist.measurable_funPairing (hE.1 t) (testSmul χ Φ)).sub (hM.1 _)) ?_
    filter_upwards [hU] with ω hω
    have hF : F t ω = fun Φ => matPairing (testSmul χ Φ) (U ω) -
        matPairing (testSmul χ Φ) (M ω) := by
      funext Φ
      unfold F
      rw [hω]
    rw [hF]
    exact ((RandDist.continuous_matPairing (U ω)).comp (RandDist.continuous_testSmul χ)).sub
      ((RandDist.continuous_matPairing (M ω)).comp (RandDist.continuous_testSmul χ))
  obtain ⟨a, ha, h0⟩ := radon_exists_cofinal_ae_zero (Q := fun t ω => N t ω ^ 2)
    (fun t => (hNm t).pow_const _) (hM.2 E hE χ s hs)
  refine ⟨a, ha, ?_⟩
  filter_upwards [h0] with ω hω Φ hΦ
  have hnorm : Tendsto (fun n => N (a n) ω) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hω
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)),
      ← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] using h
  apply tendsto_iff_edist_tendsto_0.mpr
  have hB := ENNReal.Tendsto.const_mul hnorm (a := sobolevNormSq s Φ ^ (1 / 2 : ℝ))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sobolevNormSq_lt_top s Φ).ne))
  rw [mul_zero] at hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun _ => zero_le) fun n => ?_
  rw [edist_eq_enorm_sub]
  exact RandDist.enorm_funPairing_sub_matPairing_le_sobolev Φ hΦ s (E (a n) ω) (M ω)

end MatrixChaos.Separable
