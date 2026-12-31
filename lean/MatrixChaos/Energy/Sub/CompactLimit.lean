module

public import MatrixChaos.Energy.Sub.TestLimits
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Common.Radon.Measurable
import MatrixChaos.Energy.Sub.DensityBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-! Identification on compactly supported continuous tests and local finiteness of the mean trace. -/

public section

open MeasureTheory Matrix Filter Topology Set
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem ae_tendsto_energyM_compact_entry (hν : IsEnergyLimit hX β ν dens)
    (hE : IsContJointVersion hX β E) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (i j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E n f ω i j) atTop
      (𝓝 ((matrixIntegral (ν ω) fun x => f x • dens ω x) i j)) := by
  filter_upwards [hν.2 E hE] with ω hω
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (hω f f.continuous f.hasCompactSupport) i) j).comp tendsto_natCast_atTop_atTop

/-- On compact continuous tests, the subcritical limit agrees with the given vague limit. -/
theorem tendsto_energyM_compact_entry (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hν : IsEnergyLimit hX β ν dens) (hE : IsContJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (hsub : energyExponent d σS2 β * q < 2 * d)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∀ x, f x ∈ Icc 0 1) (i j : Fin d) :
    let L (ω : Ω) := (matrixIntegral (ν ω) fun x => f x • dens ω x) i j
    MemLp L (ENNReal.ofReal q) P ∧
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => energyM σS2 σΩ2 β E t f ω i j - L ω)
        (ENNReal.ofReal q) P) atTop (𝓝 0) ∧
      (∫ ω, L ω ∂P) = (∫ x, f x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  intro L
  have hb : Bornology.IsBounded (Function.support f) :=
    f.hasCompactSupport.isBounded.subset subset_closure
  obtain ⟨L', hL', ht, hae, hmean⟩ := exists_tendsto_energyM_test hd hS hΩ hk hβ hE.2.2
    hq hq' hsub f.continuous.measurable (fun x => (hf x).1) (fun x => (hf x).2) hb i j
  have he : L' =ᵐ[P] L := by
    filter_upwards [hae, ae_tendsto_energyM_compact_entry hν hE f i j] with ω h₁ h₂
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨hL'.ae_eq he, ht.congr (fun t => eLpNorm_congr_ae (he.mono fun ω hω => ?_)),
    (integral_congr_ae he.symm).trans hmean⟩
  simp only [CompactlySupportedContinuousMap.coe_toContinuousMap, hω]

/-- The expected trace measure of a subcritical vague limit is locally finite. -/
theorem exists_locallyFinite_mean_energyTrace (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hν : IsEnergyLimit hX β ν dens) (hE : IsContJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (hsub : energyExponent d σS2 β * q < 2 * d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ ∧
      ∀ A, MeasurableSet A → μ A = ∫⁻ ω, ν ω A ∂P := by
  have hm (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (i j : Fin d) :
      AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) i j) P := by
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n => ?_)
      (ae_tendsto_energyM_compact_entry hν hE f i j)
    exact ((f.continuous.measurable.comp measurable_snd).mul
      (measurable_energyDensity_apply hE.2.2 n i j)).stronglyMeasurable.integral_prod_right'
      (ν := volume) |>.measurable.aemeasurable
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.ofMeasurable (fun A _ => ∫⁻ ω, ν ω A ∂P)
    (by simp) (fun {A} hA hdis => by
      simp_rw [fun ω => measure_iUnion hdis hA]
      exact lintegral_tsum fun i => aemeasurable_traceMeasure_apply hν.1 hm (hA i))
  have hmeanμ (A) (hA : MeasurableSet A) : μ A = ∫⁻ ω, ν ω A ∂P := Measure.ofMeasurable_apply A hA
  refine ⟨μ, ⟨fun x => ?_⟩, hmeanμ⟩
  obtain ⟨f, hf, hone, h01⟩ := exists_tsupport_one_of_isOpen_isClosed
    (s := Metric.ball x 2) (t := Metric.closedBall x 1) Metric.isOpen_ball
    Metric.isBounded_ball.isCompact_closure Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball (by norm_num))
  let g : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨f, Metric.isBounded_ball.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      (hf.trans subset_closure)⟩
  have htrace : Integrable (fun ω => ∫ y, g y ∂ν ω) P := by
    have hω (ω : Ω) : ∫ y, g y ∂ν ω =
        (matrixIntegral (ν ω) fun y => g y • dens ω y).trace := by
      let := (hν.1 ω).locallyFinite
      exact ((hν.1 ω).trace_matrixIntegral_smul (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).symm
    simp_rw [hω, Matrix.trace, Matrix.diag]
    exact integrable_finsetSum _ fun i _ =>
      ((tendsto_energyM_compact_entry hd hS hΩ hk hβ hν hE hq hq' hsub g h01 i i).1.integrable
        (by simpa using hq.le))
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  rw [hmeanμ _ Metric.isOpen_ball.measurableSet]
  have hle (ω : Ω) : ν ω (Metric.ball x 1) ≤ ENNReal.ofReal (∫ y, g y ∂ν ω) := by
    let := (hν.1 ω).locallyFinite
    have hgi : Integrable (fun y => g y) (ν ω) := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
    rw [ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun y => (h01 y).1)]
    rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Metric.ball x 1
    · simp [Set.indicator_of_mem hy, show g y = 1 from hone (Metric.ball_subset_closedBall hy)]
    · simp [Set.indicator_of_notMem hy]
  refine (lintegral_mono hle).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal htrace (.of_forall fun _ => integral_nonneg fun y => (h01 y).1)]
  exact ENNReal.ofReal_lt_top

end MatrixChaos.Energy
