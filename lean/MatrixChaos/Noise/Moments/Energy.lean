module

public import MatrixChaos.Energy.Sub.TestLimits
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.tensorAExp
import MatrixChaos.Energy.Sub.Moment
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! Uniform (L^q) bounds for the tested energies used in the noise moment estimate,
from subcritical convergence and conditional expectation. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem energyNorm_bdd_of_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {F : ℝ≥0 → Ω → ℝ} (hF : Martingale F 𝓕 P) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {L : Ω → ℝ} (hL : MemLp L p P)
    (ht : Tendsto (fun t => eLpNorm (F t - L) p P) atTop (𝓝 0)) :
    ∃ B : ℝ≥0, ∀ t, MemLp (F t) p P ∧ eLpNorm (F t) p P ≤ B := by
  obtain ⟨T, hT⟩ := ENNReal.tendsto_atTop_zero.1 ht 1 one_pos
  refine ⟨1 + (eLpNorm L p P).toNNReal, fun t => ?_⟩
  have hfuture : eLpNorm (F (max t T)) p P ≤ 1 + eLpNorm L p P := by
    have hsplit : F (max t T) = (F (max t T) - L) + L := by abel
    have ha : eLpNorm (F (max t T) - L) p P ≤ 1 := hT _ (le_max_right _ _)
    rw [hsplit]
    exact (eLpNorm_add_le hp).trans (add_le_add_left ha _)
  have heq := hF.2 t (max t T) (le_max_left _ _)
  have hbound : eLpNorm (F t) p P ≤ 1 + eLpNorm L p P := by
    rw [← eLpNorm_congr_ae heq]
    exact (eLpNorm_condExp_le_eLpNorm (F (max t T)) hp).trans hfuture
  refine ⟨memLp_iff.2 (hbound.trans_lt (ENNReal.add_lt_top.2 ⟨by simp, hL.eLpNorm_lt_top⟩)), ?_⟩
  rwa [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hL.eLpNorm_ne_top]

/-- The entries of the energy tested by a bounded, compactly supported weight have
bounded (L^q) norms uniformly in time in the subcritical range. -/
theorem exists_eLpNorm_energyM_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hE : IsJointVersion hX β E) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hsub : energyExponent d σS2 β * q < 2 * d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∀ x, f x ≤ 1) (hfs : Bornology.IsBounded (Function.support f)) (i j : Fin d) :
    ∃ B : ℝ≥0, ∀ t : ℝ≥0,
      MemLp (fun ω => energyM σS2 σΩ2 β E t f ω i j) (ENNReal.ofReal q) P ∧
      eLpNorm (fun ω => energyM σS2 σΩ2 β E t f ω i j) (ENNReal.ofReal q) P ≤ B := by
  obtain ⟨L, hL, ht, -, -⟩ :=
    Energy.exists_tendsto_energyM_test hd hS hΩ hk hβ hE hq hq' hsub hfm hf0 hfb hfs i j
  have hfB (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf0 x)]; exact hfb x
  obtain ⟨hmart, -, -⟩ := martingale_energyM hd hS hΩ (SatisfiesK2.satisfiesK1 hd hk)
    (Kernel.k2_apply_zero hk) hX hβ hE hfm ⟨1, hfB⟩ hfs hf0
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  exact energyNorm_bdd_of_tendsto (hmart i j) hp hL ht

omit [MeasurableSpace Ω] in
private theorem noise_norm_sq_eq_trace_energy (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    frobNorm (E t ω x) ^ 2 = Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) *
      (energyDensity σS2 σΩ2 β E t ω x).trace := by
  rw [energyDensity, trace_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul, frobNorm_sq_eq_sum_entries]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

/-- The sharp exponential rate of the Frobenius moment from the directional length law. -/
theorem integral_frobNorm_sq_rpow_sepChaos_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun ω => (frobNorm (E t ω x) ^ 2) ^ q) P ∧
      (∫ ω, (frobNorm (E t ω x) ^ 2) ^ q ∂P) ≤
        (d : ℝ) ^ q * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 (2 * q) * t) := by
  classical
  let c := tensorC σS2 σΩ2 * β ^ 2 * t
  let D (ω : Ω) := energyDensity σS2 σΩ2 β E t ω x
  let M (ω : Ω) := Real.exp (c * q) * (d : ℝ) ^ (q - 1) * ∑ k, (D ω k k) ^ q
  have hdg (k : Fin d) := Energy.integral_energyDensity_quad_rpow hd hS hΩ hne hk hk1 hX hE t x
    (e := Pi.single k 1) (by simp) q
  simp only [single_dotProduct, mulVec_single, op_smul_eq_smul, one_smul, col_apply, one_mul] at hdg
  have hMi : Integrable M P :=
    (integrable_finsetSum _ fun k _ => (hdg k).1).const_mul _
  have hb (ω) : (frobNorm (E t ω x) ^ 2) ^ q ≤ M ω := by
    have hpos (k : Fin d) : 0 ≤ D ω k k := by
      exact ((posSemidef_conjTranspose_mul_self (E t ω x)).smul (Real.exp_nonneg _)).diag_nonneg
    have htrace : 0 ≤ (D ω).trace := Finset.sum_nonneg fun k _ => hpos k
    rw [noise_norm_sq_eq_trace_energy, Real.mul_rpow (Real.exp_nonneg _) htrace, ← Real.exp_mul]
    simp only [M, c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.card_fin, Finset.card_univ] using
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
        (f := fun k => D ω k k) hq (fun k _ => hpos k)
  have he : Measurable fun ω => E t ω x := by
    exact (hE.1 t).comp measurable_prodMk_right
  have hi : Integrable (fun ω => (frobNorm (E t ω x) ^ 2) ^ q) P := by
    refine hMi.mono' ?_ (.of_forall fun ω => ?_)
    · simpa only [Real.rpow_two, Function.comp_apply] using
        (((continuous_frobNorm_rpow (q := 2) (by norm_num)).measurable.comp he).pow_const q).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      exact hb ω
  refine ⟨hi, (integral_mono hi hMi hb).trans_eq ?_⟩
  rw [show (∫ ω, M ω ∂P) =
    Real.exp (c * q) * (d : ℝ) ^ (q - 1) * ∑ k : Fin d, (∫ ω, (D ω k k) ^ q ∂P) by
      simp only [M]
      rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hdg k).1)]]
  simp only [D, (hdg _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [mul_assoc, ← mul_assoc ((d : ℝ) ^ (q - 1)),
    show (d : ℝ) ^ (q - 1) * (d : ℝ) = (d : ℝ) ^ q by
    conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hdp, sub_add_cancel]]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  unfold c tensorAExp tensorA energyExponent
  ring

/-- Spatially averaged squared Frobenius norm is bounded in subcritical (L^q) after
removing the energy growth factor. -/
theorem exists_eLpNorm_noiseEnergyMass_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hE : IsJointVersion hX β E) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hsub : energyExponent d σS2 β * q < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ B : ℝ≥0, ∀ t : ℝ≥0,
      let Y (ω : Ω) := ∫ x in A, frobNorm (E t ω x) ^ 2
      MemLp Y (ENNReal.ofReal q) P ∧
        eLpNorm Y (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t)) * B := by
  classical
  let f : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hf0 : ∀ x, 0 ≤ f x := Set.indicator_nonneg fun _ _ => zero_le_one
  have hf1 : ∀ x, f x ≤ 1 := fun x => by by_cases hx : x ∈ A <;> simp [f, hx]
  have hfs : Bornology.IsBounded (Function.support f) :=
    hAb.subset (Set.support_indicator_subset)
  let F (i : Fin d) (t : ℝ≥0) (ω : Ω) := energyM σS2 σΩ2 β E t f ω i i
  have H (i : Fin d) : ∃ B : ℝ≥0, ∀ t,
      MemLp (F i t) (ENNReal.ofReal q) P ∧ eLpNorm (F i t) (ENNReal.ofReal q) P ≤ B :=
    exists_eLpNorm_energyM_le hd hS hΩ hk hβ hE hq hq' hsub hf hf0 hf1 hfs i i
  choose B hB using H
  refine ⟨∑ i, B i, fun t => ?_⟩
  let c := Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t)
  let Y (ω : Ω) := ∫ x in A, frobNorm (E t ω x) ^ 2
  have hY : Y =ᵐ[P] fun ω => c * ∑ i, F i t ω := by
    obtain ⟨r, hr⟩ := hAb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    filter_upwards [Energy.ae_locallyIntegrable_energyDensity hd hS hΩ
      (SatisfiesK2.satisfiesK1 hd hk) (Kernel.k2_apply_zero hk) hE t] with ω hi
    have hu (i : Fin d) : IntegrableOn (fun x => energyDensity σS2 σΩ2 β E t ω x i i) A :=
      ((hi i i).integrableOn_isCompact (isCompact_closedBall _ _)).mono_set hr
    simp_rw [Y, noise_norm_sq_eq_trace_energy (σS2 := σS2) (σΩ2 := σΩ2) (β := β), integral_const_mul,
      Matrix.trace, Matrix.diag_apply]
    rw [integral_finsetSum _ (fun i _ => hu i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∫ x in A, energyDensity σS2 σΩ2 β E t ω x i i) =
      ∫ x, f x * energyDensity σS2 σΩ2 β E t ω x i i
    rw [← integral_indicator hA]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hq₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hmem := memLp_finsetSum Finset.univ (fun i _ => (hB i t).1)
  have hnorm := eLpNorm_const_smul c (fun ω => ∑ i, F i t ω) (ENNReal.ofReal q) P
  simp only [← ofReal_norm,
    show ‖c‖ = c from Real.norm_of_nonneg (Real.exp_nonneg _)] at hnorm
  refine ⟨?_, ?_⟩
  · rw [memLp_iff, eLpNorm_congr_ae hY]
    exact (hmem.const_mul c).eLpNorm_lt_top
  · rw [eLpNorm_congr_ae hY]
    change eLpNorm (c • (fun ω => ∑ i, F i t ω)) (ENNReal.ofReal q) P ≤ _
    rw [hnorm, ENNReal.ofNNReal_finsetSum]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [show (fun ω => ∑ i, F i t ω) = ∑ i, F i t from
      funext fun ω => (Finset.sum_apply ω _ _).symm]
    exact (eLpNorm_sum_le hq₁).trans (Finset.sum_le_sum fun i _ => (hB i t).2)

end MatrixChaos.Noise
