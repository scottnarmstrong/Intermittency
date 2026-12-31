module

public import Homogenization.Ambient.Euclidean
public import SpontaneousStochasticity.Interfaces.Markov
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SpontaneousStochasticity.Reversal.Mean
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-! # Uniqueness from product tests for locally finite endpoint measures -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem reversal_weightedMeasure_finite {d : ℕ} (μ : Measure (Vec d × Vec d))
    [IsFiniteMeasureOnCompacts μ] (a : Vec d →ᵇ ℝ) (ha : HasCompactSupport a)
    (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ 1) :
    IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (a z.1 * a z.2))) := by
  let K := tsupport a ×ˢ tsupport a
  have hc : IsCompact K := ha.prod ha
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ z, K.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          a z.1 * a z.2 ≤ 1 * a z.2 := mul_le_mul_of_nonneg_right (h1 _) (h0 _)
          _ ≤ 1 := by rw [one_mul]; exact h1 _
      · rw [indicator_of_notMem hz]
        have hv : a z.1 = 0 ∨ a z.2 = 0 := by
          by_contra! h
          exact hz ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩
        rcases hv with hv | hv <;> simp only [hv, zero_mul, mul_zero, ENNReal.ofReal_zero, le_refl]
    _ = μ K := lintegral_indicator_one hc.measurableSet
    _ < ⊤ := hc.measure_lt_top

/-- Product tests of compactly supported continuous functions determine the
locally finite Euclidean endpoint measure. -/
theorem reversal_endpointMeasure_ext {d : ℕ} {μ ν : Measure (Vec d × Vec d)}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ z, f z.1 * g z.2 ∂μ) = ∫ z, f z.1 * g z.2 ∂ν) :
    μ = ν := by
  let K (n : ℕ) := Metric.closedBall (0 : Vec d) n
  let S n := K n ×ˢ K n
  have hK (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  have hS (n : ℕ) : MeasurableSet (S n) := ((hK n).prod (hK n)).measurableSet
  have hrestr (n : ℕ) : μ.restrict (S n) = ν.restrict (S n) := by
    obtain ⟨f, hfK, _, hfSupp, hfRange⟩ :=
      exists_continuous_one_zero_of_isCompact (hK n) (isClosed_empty (X := Vec d))
        (disjoint_empty _)
    let a := BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous 1
      (fun x => by rw [Real.norm_of_nonneg (hfRange x).1]; exact (hfRange x).2)
    let w (z : Vec d × Vec d) := ENNReal.ofReal (a z.1 * a z.2)
    have ha : HasCompactSupport a := hfSupp
    have hw : Measurable w := ((a.continuous.comp continuous_fst).mul
      (a.continuous.comp continuous_snd)).measurable.ennreal_ofReal
    let : IsFiniteMeasure (μ.withDensity w) :=
      reversal_weightedMeasure_finite μ a ha (fun x => (hfRange x).1) (fun x => (hfRange x).2)
    let : IsFiniteMeasure (ν.withDensity w) :=
      reversal_weightedMeasure_finite ν a ha (fun x => (hfRange x).1) (fun x => (hfRange x).2)
    have hweighted : μ.withDensity w = ν.withDensity w := by
      apply Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction'
      intro u v
      rw [integral_withDensity_eq_integral_toReal_smul hw (Filter.Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top) _, integral_withDensity_eq_integral_toReal_smul hw
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
      have he (z : Vec d × Vec d) :
          (w z).toReal • (u z.1 * v z.2) = (a * u) z.1 * (a * v) z.2 := by
        change (ENNReal.ofReal (a z.1 * a z.2)).toReal * (u z.1 * v z.2) =
          (a z.1 * u z.1) * (a z.2 * v z.2)
        have h0 : 0 ≤ a z.1 * a z.2 := mul_nonneg (hfRange z.1).1 (hfRange z.2).1
        rw [ENNReal.toReal_ofReal h0]
        ring
      simp_rw [he]
      exact h (a * u) (a * v) ha.mul_right ha.mul_right
    have hweight (ξ : Measure (Vec d × Vec d)) :
        (ξ.withDensity w).restrict (S n) = ξ.restrict (S n) := by
      have hOn : w =ᵐ[ξ.restrict (S n)] 1 := by
        filter_upwards [self_mem_ae_restrict (hS n)] with z hz
        have hza : a z.1 = 1 := hfK hz.1
        have hzb : a z.2 = 1 := hfK hz.2
        simp only [w, hza, hzb, one_mul, ENNReal.ofReal_one, Pi.one_apply]
      calc
        _ = (ξ.restrict (S n)).withDensity w := restrict_withDensity (hS n) w
        _ = (ξ.restrict (S n)).withDensity 1 := withDensity_congr_ae hOn
        _ = _ := withDensity_one
    exact (hweight μ).symm.trans ((congrArg (fun ξ => ξ.restrict (S n)) hweighted).trans (hweight ν))
  have hmono : Monotone S := fun _ _ hab =>
    prod_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab))
      (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab))
  have hall : ⋃ n, S n = univ := by
    ext z
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
    have hn₁ : ‖z.1‖ ≤ n := (le_max_left _ _).trans hn
    have hn₂ : ‖z.2‖ ≤ n := (le_max_right _ _).trans hn
    exact mem_iUnion.2 ⟨n, Metric.mem_closedBall.2 (by rwa [dist_zero_right]),
      Metric.mem_closedBall.2 (by rwa [dist_zero_right])⟩
  ext t ht
  have hμ := Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le ht (μ := μ)
  have hν := Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le ht (μ := ν)
  rw [hall, Measure.restrict_univ] at hμ hν
  rw [hμ, hν]
  simp_rw [hrestr]

/-- The transition kernel at time `s` obtained by evaluating a path law. -/
@[expose] noncomputable def reversalEndpointKernel {d : ℕ} (L : Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) L) (s : ℝ≥0) :
    Kernel (Vec d) (Vec d) :=
  (⟨fun x => (L x).toMeasure, by exact measurable_reversal_toMeasure hL⟩ :
    Kernel (Vec d) (ContinuousPath (Vec d))).map (fun w => w s)

private theorem reversalEndpointKernel_isMarkov {d : ℕ} (L : Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) L) (s : ℝ≥0) :
    IsMarkovKernel (reversalEndpointKernel L hL s) := by
  let K : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x => (L x).toMeasure, measurable_reversal_toMeasure hL⟩
  let : IsMarkovKernel K := ⟨fun x => (L x).2⟩
  change IsMarkovKernel (K.map (fun w => w s))
  exact Kernel.IsMarkovKernel.map K (ContinuousPath.continuous_eval s).measurable

private theorem reversal_endpoint_locallyFinite {d : ℕ} (κ : Kernel (Vec d) (Vec d))
    [IsMarkovKernel κ] : IsFiniteMeasureOnCompacts ((volume : Measure (Vec d)) ⊗ₘ κ) := by
  refine ⟨fun S hS => ?_⟩
  let μ := (volume : Measure (Vec d)) ⊗ₘ κ
  have hh : MeasurableSet (Prod.fst '' S) := (hS.image continuous_fst).measurableSet
  calc
    μ S ≤ μ (Prod.fst ⁻¹' (Prod.fst '' S)) := measure_mono (subset_preimage_image _ _)
    _ = μ.fst (Prod.fst '' S) := (Measure.map_apply measurable_fst hh).symm
    _ = volume (Prod.fst '' S) := by rw [Measure.fst_compProd]
    _ < ⊤ := (hS.image continuous_fst).measure_lt_top

private theorem reversal_endpoint_product_integral {d : ℕ}
    (L : Vec d → PathLaw d) (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) L)
    (s : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    (∫ z, g z.1 * f z.2 ∂((volume : Measure (Vec d)) ⊗ₘ reversalEndpointKernel L hL s)) =
      ∫ x, g x * (∫ w, f (w s) ∂(L x).toMeasure) := by
  let κ := reversalEndpointKernel L hL s
  let : IsMarkovKernel κ := reversalEndpointKernel_isMarkov L hL s
  let μ := (volume : Measure (Vec d)) ⊗ₘ κ
  have hfst : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hint : Integrable (fun z : Vec d × Vec d => g z.1 * f z.2) μ := by
    have hgI := hfst.integrable_comp_of_integrable (g.continuous.integrable_of_hasCompactSupport hg)
    refine (hgI.norm.const_mul ‖f‖).mono'
      ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z.2) (norm_nonneg _)
  rw [Measure.integral_compProd hint]
  simp_rw [integral_const_mul]
  congr 1
  funext x
  have heval : Measurable (fun w : ContinuousPath (Vec d) => w s) :=
    (ContinuousPath.continuous_eval s).measurable
  dsimp only [κ]
  rw [reversalEndpointKernel, Kernel.map_apply _ heval,
    integral_map heval.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rfl

/-- Equality of the two locally finite endpoint measures on the supplied
selection event, using `p.selection` (duality) (sections/09-fixed-time.tex:360–364). -/
theorem reversal_endpointMeasures_cond (h_duality : Interfaces.Markov.selectionDualityStmt) :
    ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
      (P : ProbabilityMeasure (ShellSequence d)) (cc : Set (ShellSequence d)),
      letI : NeZero d := ⟨by omega⟩
      Interfaces.Closed.isClosedCubeEvent hd hg P cc →
      ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ∀ X : ℤ → ℤ → Vec d → Set (ShellSequence d),
        (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
          isSmallViscosityExitEvent hd hg P c m n z (X m n z)) →
      ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
      ∀ j : OmegaReg d gamma, j.1 ∈ omegaSel gamma cc (omegaTight cc X) (omegaEx k X) →
      ∀ Lplus Lminus, isSelectedPathLaw hd hg j Lplus →
        isSelectedPathLaw hd hg (Gauge.negateOmegaReg j) Lminus →
      ∀ (hplus : @Measurable _ _ inferInstance (borel (PathLaw d)) Lplus)
        (hminus : @Measurable _ _ inferInstance (borel (PathLaw d)) Lminus) (s : ℝ≥0),
        (volume : Measure (Vec d)) ⊗ₘ reversalEndpointKernel Lplus hplus s =
          ((volume : Measure (Vec d)) ⊗ₘ reversalEndpointKernel Lminus hminus s).map Prod.swap := by
  intro d hd gamma hg P cc hcc c hc hc1 X hX k hk j hj Lplus Lminus hLplus hLminus hplus hminus s
  let : NeZero d := ⟨by omega⟩
  let κplus := reversalEndpointKernel Lplus hplus s
  let κminus := reversalEndpointKernel Lminus hminus s
  let : IsMarkovKernel κplus := reversalEndpointKernel_isMarkov Lplus hplus s
  let : IsMarkovKernel κminus := reversalEndpointKernel_isMarkov Lminus hminus s
  let μ := (volume : Measure (Vec d)) ⊗ₘ κplus
  let ν := (volume : Measure (Vec d)) ⊗ₘ κminus
  let : IsFiniteMeasureOnCompacts μ := reversal_endpoint_locallyFinite κplus
  let : IsFiniteMeasureOnCompacts ν := reversal_endpoint_locallyFinite κminus
  let : IsFiniteMeasureOnCompacts (ν.map Prod.swap) :=
    Measure.IsFiniteMeasureOnCompacts.map ν (Homeomorph.prodComm (Vec d) (Vec d))
  change μ = ν.map Prod.swap
  apply reversal_endpointMeasure_ext
  intro g f hg0 hf0
  have htest : Continuous (fun z : Vec d × Vec d => g z.1 * f z.2) :=
    (g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  rw [integral_map measurable_swap.aemeasurable htest.measurable.aestronglyMeasurable]
  have hleft := reversal_endpoint_product_integral Lplus hplus s f g hg0
  have hright := reversal_endpoint_product_integral Lminus hminus s g f hf0
  change (∫ z, g z.1 * f z.2 ∂μ) = ∫ z : Vec d × Vec d, g z.2 * f z.1 ∂ν
  have hswap : (∫ z : Vec d × Vec d, g z.2 * f z.1 ∂ν) =
      ∫ z : Vec d × Vec d, f z.1 * g z.2 ∂ν := by simp_rw [mul_comm (g _)]
  rw [hswap]
  exact hleft.trans (((h_duality hd hg P cc hcc c hc hc1 X hX k hk j hj Lplus Lminus hLplus hLminus).1
    s f g hf0 hg0).2.1.trans hright.symm)

end SpontaneousStochasticity.Reversal
