module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Frozen.lintegral_iSup_opNorm_sepChaos_le
import MatrixChaos.Energy.Bands.Norms
import MatrixChaos.Energy.Pair.Near
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Probability bounds for large maxima of the normalized operator norm. -/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {σS2 σΩ2 β : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem energyZero_measurable_sup {V : Type*} [TopologicalSpace V]
    [SecondCountableTopology V] (D : Set V) {F : Ω → V → ℝ≥0∞}
    (hF : ∀ x, Measurable fun ω => F ω x) (hFc : ∀ ω, Continuous (F ω)) :
    Measurable fun ω => ⨆ x ∈ D, F ω x := by
  by_cases hD : D.Nonempty
  · have : Nonempty D := hD.to_subtype
    have he (ω : Ω) : (⨆ x ∈ D, F ω x) = ⨆ j : ℕ, F ω (denseSeq D j) := by
      rw [← iSup_subtype'' D]
      exact (bands_iSup_dense (denseRange_denseSeq D) ((hFc ω).comp continuous_subtype_val)).symm
    simp_rw [he]
    exact Measurable.iSup fun n => hF _
  · simp [Set.not_nonempty_iff_eq_empty.mp hD]

/-- A ball supremum of a continuous field is jointly measurable in the centre and the sample. -/
private theorem energyZero_measurable_ballSup {V : Type*} [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] [Nonempty V]
    {F : Ω → V → ℝ≥0∞} (hF : ∀ x, Measurable fun ω => F ω x)
    (hFc : ∀ ω, Continuous (F ω)) (r : ℝ) :
    Measurable fun p : Ω × V => ⨆ y ∈ Metric.ball p.2 r, F p.1 y := by
  let z := denseSeq V
  have he (ω : Ω) (x : V) :
      (⨆ y ∈ Metric.ball x r, F ω y) =
        ⨆ j : ℕ, (Metric.ball (z j) r).indicator (fun _ => F ω (z j)) x := by
    refine le_antisymm (iSup₂_le fun y hy => ?_) (iSup_le fun j => ?_)
    · let c := ⨆ j : ℕ, (Metric.ball (z j) r).indicator (fun _ => F ω (z j)) x
      have hclosed : IsClosed {y | F ω y ≤ c} := isClosed_le (hFc ω) continuous_const
      have hsub : Metric.ball x r ⊆ {y | F ω y ≤ c} := by
        apply (denseRange_denseSeq V).open_subset_closure_inter Metric.isOpen_ball |>.trans
        apply closure_minimal _ hclosed
        rintro y ⟨hy, j, rfl⟩
        have hj : x ∈ Metric.ball (z j) r := by simpa [Metric.mem_ball, dist_comm] using hy
        change F ω (z j) ≤ c
        exact (le_iSup (fun j => (Metric.ball (z j) r).indicator (fun _ => F ω (z j)) x) j)
          |> fun h => by simpa only [indicator_of_mem hj] using h
      exact hsub hy
    · by_cases hj : x ∈ Metric.ball (z j) r
      · rw [indicator_of_mem hj]
        exact le_iSup₂ (f := fun y (_ : y ∈ Metric.ball x r) => F ω y) (z j)
          (by simpa [Metric.mem_ball, dist_comm] using hj)
      · rw [indicator_of_notMem hj]
        exact bot_le
  simp_rw [he]
  refine Measurable.iSup fun j => ?_
  exact ((hF _).comp measurable_fst).indicator
    (Metric.isOpen_ball.measurableSet.preimage measurable_snd)

/-- The large-maximum event used in the energy estimate. -/
@[expose] noncomputable def energyLargeEvent
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (σS2 σΩ2 β : ℝ) (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal (Real.exp ((d : ℝ) * n + b)) <
    ⨆ y ∈ D, ENNReal.ofReal
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * n)) * matrixOpNorm (E n ω y) ^ 2)}

private theorem energyZero_lintegral_ball (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hβ : β ≠ 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hE : IsJointVersion hX β E)
    (hEc : ∀ t ω, Continuous (E t ω)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ⨆ y ∈ Metric.ball x (Real.exp (-(n : ℝ))), ENNReal.ofReal
        (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * n)) * matrixOpNorm (E n ω y) ^ 2) ∂P ≤ C := by
  obtain ⟨C, hC⟩ := lintegral_iSup_opNorm_sepChaos_le hd hS hΩ hβ k₀
    (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun n x => ?_⟩
  let a := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * n))
  have hA : tensorAExp d σS2 σΩ2 2 = tensorC σS2 σΩ2 := by
    unfold tensorAExp tensorA
    ring
  have hb := (hC φ hk P X hX E hE hEc n x 1 one_pos le_rfl).1
  rw [one_mul, hA] at hb
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hb
  change (∫⁻ ω, ⨆ y ∈ Metric.ball x (Real.exp (-(n : ℝ))),
    ENNReal.ofReal (a * matrixOpNorm (E n ω y) ^ 2) ∂P) ≤ _
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ a from Real.exp_nonneg _), ← ENNReal.mul_iSup]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ a from Real.exp_nonneg _)]
  congr 1
  dsimp [a]
  rw [show β ^ 2 * tensorC σS2 σΩ2 * n = tensorC σS2 σΩ2 * β ^ 2 * n by ring,
    mul_comm C, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A bounded set's maximum crosses the step-5 threshold with probability tending to zero.
Averaging the ball supremum over its centres gives the same volume factor as a ball cover. -/
theorem tendsto_measure_energyLargeEvent (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hβ : β ≠ 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hE : IsJointVersion hX β E)
    (hEc : ∀ t ω, Continuous (E t ω)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    (∀ n, MeasurableSet (energyLargeEvent E σS2 σΩ2 β n D (b n))) ∧
      Tendsto (fun n => P (energyLargeEvent E σS2 σΩ2 β n D (b n))) atTop (𝓝 0) := by
  let V := EuclideanSpace ℝ (Fin d)
  let F (n : ℕ) (ω : Ω) (y : V) := ENNReal.ofReal
    (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * n)) * matrixOpNorm (E n ω y) ^ 2)
  have hF (n : ℕ) (y : V) : Measurable (fun ω => F n ω y) := by
    have hm := continuous_energyPair_matrixOpNorm.measurable.comp
      ((hE.1 n).comp (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, y)))
    exact (measurable_const.mul (hm.pow_const 2)).ennreal_ofReal
  have hFc (n : ℕ) (ω : Ω) : Continuous (F n ω) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((continuous_energyPair_matrixOpNorm.comp (hEc n ω)).pow 2))
  have hm (n : ℕ) := energyZero_measurable_sup D (hF n) (hFc n)
  refine ⟨fun n => measurableSet_lt measurable_const (hm n), ?_⟩
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : V)
  let B := Metric.ball (0 : V) (R + 1)
  let v : ℝ≥0∞ := volume (Metric.ball (0 : V) 1)
  have hv : v ≠ 0 := (Metric.measure_ball_pos volume (0 : V) zero_lt_one).ne'
  have hv' : v ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨C, hC, hbound⟩ := energyZero_lintegral_ball hd hS hΩ hβ hk hX hE hEc
  let K := (volume B * C) / v
  have hK : K ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne hC) hv
  have hprob (n : ℕ) : P (energyLargeEvent E σS2 σΩ2 β n D (b n)) ≤
      K * ENNReal.ofReal (Real.exp (-b n)) := by
    let r := Real.exp (-(n : ℝ))
    let S (ω : Ω) (x : V) := ⨆ y ∈ Metric.ball x r, F n ω y
    have hr : 0 < r := Real.exp_pos _
    have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    have hSmeas : Measurable fun p : Ω × V => S p.1 p.2 :=
      energyZero_measurable_ballSup (hF n) (hFc n) r
    have hj (ω : Ω) : (ENNReal.ofReal (r ^ d) * v) * (⨆ y ∈ D, F n ω y) ≤
        ∫⁻ x in B, S ω x := by
      rw [ENNReal.mul_iSup]
      refine iSup_le fun y => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hy => ?_
      have hball : Metric.ball y r ⊆ B := by
        intro x hx
        have hdist := dist_triangle x y (0 : V)
        exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx, Metric.mem_closedBall.mp (hR hy)])
      have hvball : volume (Metric.ball y r) = ENNReal.ofReal (r ^ d) * v := by
        rw [Measure.addHaar_ball_of_pos volume y hr, finrank_euclideanSpace_fin]
      rw [← hvball, mul_comm, ← setLIntegral_const]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hball)
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact le_iSup₂ (f := fun z (_ : z ∈ Metric.ball x r) => F n ω z) y
        (by simpa [Metric.mem_ball, dist_comm] using hx)
    have hJ : (ENNReal.ofReal (r ^ d) * v) * (∫⁻ ω, ⨆ y ∈ D, F n ω y ∂P) ≤
        volume B * C := by
      rw [← lintegral_const_mul _ (hm n)]
      refine (lintegral_mono hj).trans ?_
      rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict B) (f := S)
        (show AEMeasurable (Function.uncurry S) _ from hSmeas.aemeasurable)]
      simpa only [lintegral_const, Measure.restrict_apply_univ, mul_comm C] using
        (lintegral_mono fun x => hbound n x : (∫⁻ x in B, ∫⁻ ω, S ω x ∂P) ≤ ∫⁻ _ in B, C)
    have hh := (mul_meas_ge_le_lintegral (μ := P) (hm n) (ENNReal.ofReal (Real.exp ((d : ℝ) * n + b n))))
    have hM : (v * ENNReal.ofReal (Real.exp (b n))) *
          P (energyLargeEvent E σS2 σΩ2 β n D (b n)) ≤ volume B * C := by
      refine le_trans ?_ hJ
      refine le_trans ?_ (mul_le_mul_right hh (ENNReal.ofReal (r ^ d) * v))
      have he : (ENNReal.ofReal (r ^ d) * v) *
          ENNReal.ofReal (Real.exp ((d : ℝ) * n + b n)) =
          v * ENNReal.ofReal (Real.exp (b n)) := by
        dsimp [r]
        rw [mul_comm _ v, mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _),
          ← Real.exp_nat_mul, ← Real.exp_add]
        congr 3
        ring
      rw [← mul_assoc, he]
      have hsub : energyLargeEvent E σS2 σΩ2 β n D (b n) ⊆
          {ω | ENNReal.ofReal (Real.exp ((d : ℝ) * n + b n)) ≤ ⨆ x ∈ D, F n ω x} :=
        fun ω hω => (show ENNReal.ofReal (Real.exp ((d : ℝ) * n + b n)) <
          ⨆ x ∈ D, F n ω x from hω).le
      exact mul_le_mul_right (measure_mono hsub) _
    rw [show K * ENNReal.ofReal (Real.exp (-b n)) =
        (volume B * C) / (v * ENNReal.ofReal (Real.exp (b n))) by
      dsimp [K]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hv) (Or.inl hv'),
        ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, mul_assoc]]
    exact (ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero hv (by positivity)))
      (.inl (ENNReal.mul_ne_top hv' ENNReal.ofReal_ne_top))).2 (by simpa [mul_comm] using hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) hprob
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-b n))) atTop (𝓝 0) := by
    have hn : Tendsto (fun n => -(b n)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
    have he : Tendsto (fun n => Real.exp (-(b n))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hn
    have h := (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp he
    rw [ENNReal.ofReal_zero] at h
    exact h
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := K) hlim (Or.inr hK)

end MatrixChaos.Energy
