module

public import LagrangianIntermittency.Laws.QuadVar.Modulus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import SpontaneousStochasticity.Brown.Path
public import AnomalousScaling.Frozen.Defs.IsShellModel
import LagrangianIntermittency.Brownian.Gauss.QV
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The limit side of Theorem 3.18, Step 3 (11:71)

For the limit `(v, φ) = (F_λξ, √2 W)` of `(𝔹_Qξ, X̃)`: the closed-set bound for a sequence of laws
converging to it, and the vanishing under the limit law of the events "`(v, φ)` is large", "`v·φ`
has an increment `≥ δ` over the uniform partition of `[0, s]`" and "the partition sum of `v·φ` is
`≥ ε` away from `2s|v|²`".
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ} {t₀ : ℝ}

/-- If `Z_N` converges in law to `ρ` and the closed sets `S_k` have `ρ`-measure tending to zero,
then `μ_N {Z_N ∈ S_k}` is eventually small, first in `k`, then in `N`. -/
theorem llpath2_eventually_measure_le {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ℕ → Measure Ω} {Z : ℕ → Ω → E}
    (hZ : ∀ N, Measurable (Z N)) {ρ : Measure E} [IsFiniteMeasure ρ]
    (hlaw : ∀ f : E →ᵇ ℝ≥0, Tendsto (fun N ↦ ∫⁻ p, f (Z N p) ∂μ N) atTop (𝓝 (∫⁻ z, f z ∂ρ)))
    {S : ℕ → Set E} (hS : ∀ k, IsClosed (S k)) (h0 : Tendsto (fun k ↦ ρ (S k)) atTop (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ᶠ N in atTop, μ N (Z N ⁻¹' S k) ≤ η := by
  filter_upwards [h0.eventually_lt_const hη] with k hk
  have hδ : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 1) := fun j ↦ Nat.one_div_pos_of_nat
  have h := tendsto_lintegral_thickenedIndicator_of_isClosed ρ (hS k) hδ
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hj⟩ := (h.eventually_lt_const hk).exists
  filter_upwards [(hlaw (thickenedIndicator (hδ j) (S k))).eventually_lt_const hj] with N hN
  refine le_trans ?_ hN.le
  rw [← lintegral_indicator_one (hZ N (hS k).measurableSet)]
  refine lintegral_mono fun p ↦ ?_
  by_cases hp : p ∈ Z N ⁻¹' S k
  · rw [Set.indicator_of_mem hp, thickenedIndicator_one (hδ j) (S k) hp, ENNReal.coe_one,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hp]
    exact zero_le

/-- The real process `t ↦ v · φ(t ∧ t₀)` of a pair of a vector and a window. -/
@[expose] noncomputable def llpath2_proj (ht₀ : 0 ≤ t₀) (z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d))
    (t : ℝ≥0) : ℝ :=
  vecDot z.1 (z.2 (Set.projIcc 0 t₀ ht₀ t))

/-- The partition sum of `v · φ` over the uniform partition of `[0, s]`, minus `2 s |v|²`. -/
@[expose] noncomputable def llpath2_qvErr (ht₀ : 0 ≤ t₀) (s : ℝ≥0) (k : ℕ)
    (z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) : ℝ :=
  ∑ i ∈ range (k + 1), (llpath2_proj ht₀ z (llqv_pt s k (i + 1)) -
    llpath2_proj ht₀ z (llqv_pt s k i)) ^ 2 - 2 * (s : ℝ) * vecNormSq z.1

/-- `t ↦ v · φ(t ∧ t₀)` is continuous. -/
theorem llpath2_continuous_proj (ht₀ : 0 ≤ t₀) (z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) :
    Continuous (llpath2_proj ht₀ z) := by
  have h : Continuous fun t : ℝ≥0 ↦ z.2 (Set.projIcc 0 t₀ ht₀ t) :=
    z.2.continuous.comp (continuous_projIcc.comp NNReal.continuous_coe)
  unfold llpath2_proj vecDot
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((continuous_apply i).comp h)

private theorem llpath2_continuous_proj_left (ht₀ : 0 ≤ t₀) (t : ℝ≥0) :
    Continuous fun z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦ llpath2_proj ht₀ z t := by
  have h : Continuous fun z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦
      z.2 (Set.projIcc 0 t₀ ht₀ t) :=
    (continuous_eval_const _).comp continuous_snd
  unfold llpath2_proj vecDot
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp h)

/-- The event `{δ ≤ max increment of v · φ}` is closed. -/
theorem llpath2_isClosed_modulus (ht₀ : 0 ≤ t₀) (s : ℝ≥0) (k : ℕ) (δ : ℝ) :
    IsClosed {z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) |
      δ ≤ llqv_modulus (llpath2_proj ht₀ z) s k} := by
  refine isClosed_le continuous_const ?_
  unfold llqv_modulus
  exact Continuous.finset_sup'_apply _ fun i _ ↦
    ((llpath2_continuous_proj_left ht₀ _).sub (llpath2_continuous_proj_left ht₀ _)).abs

/-- The event `{ε ≤ |partition sum − 2s|v|²|}` is closed. -/
theorem llpath2_isClosed_qv (ht₀ : 0 ≤ t₀) (s : ℝ≥0) (k : ℕ) (ε : ℝ) :
    IsClosed {z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) | ε ≤ |llpath2_qvErr ht₀ s k z|} := by
  refine isClosed_le continuous_const (Continuous.abs (Continuous.sub ?_ ?_))
  · exact continuous_finsetSum _ fun i _ ↦
      ((llpath2_continuous_proj_left ht₀ _).sub (llpath2_continuous_proj_left ht₀ _)).pow 2
  · have h : Continuous fun v : Vec d ↦ vecNormSq v := by
      unfold vecNormSq vecDot
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
    exact continuous_const.mul (h.comp continuous_fst)

/-- A sequence of events which every point eventually leaves has vanishing measure. -/
private theorem llpath2_tendsto_measure_zero {E : Type*} [MeasurableSpace E] (ρ : Measure E)
    [IsFiniteMeasure ρ] {S : ℕ → Set E} (hS : ∀ k, MeasurableSet (S k))
    (h : ∀ x, ∀ᶠ k in atTop, x ∉ S k) : Tendsto (fun k ↦ ρ (S k)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := ρ) atTop
    MeasurableSet.empty hS (ae_of_all _ fun x ↦ (h x).mono fun k hk ↦ by simp [hk])
  simpa using this

/-- The limit law is tight: `ρ {‖z‖ ≥ Λ} → 0`. -/
theorem llpath2_tendsto_tail {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure E) [IsFiniteMeasure ρ] :
    Tendsto (fun k : ℕ ↦ ρ {z | (k : ℝ) ≤ ‖z‖}) atTop (𝓝 0) := by
  refine llpath2_tendsto_measure_zero ρ
    (fun k ↦ (isClosed_le continuous_const continuous_norm).measurableSet) fun x ↦ ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with k hk
  exact not_le.2 hk

/-- Under any finite law, the increments of `v · φ` over the partition tend to zero. -/
theorem llpath2_tendsto_modulus (ht₀ : 0 ≤ t₀) (s : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Measure (Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d))) [IsFiniteMeasure ρ] :
    Tendsto (fun k ↦ ρ {z | δ ≤ llqv_modulus (llpath2_proj ht₀ z) s k}) atTop (𝓝 0) := by
  refine llpath2_tendsto_measure_zero ρ
    (fun k ↦ (llpath2_isClosed_modulus ht₀ s k δ).measurableSet) fun z ↦ ?_
  filter_upwards [(llqv_modulus_tendsto (llpath2_continuous_proj ht₀ z) s).eventually_lt_const hδ]
    with k hk
  exact not_le.2 hk

/-- Under the law of `(v, √2 W)` with `W` independent of `v`, the partition sums of `v · √2 W`
converge in probability to `2 s |v|²` (`11-law.tex:71`). -/
theorem llpath2_tendsto_qv (ht₀ : 0 ≤ t₀) {s : ℝ≥0} (hs : (s : ℝ) ≤ t₀) {ε : ℝ} (hε : 0 < ε)
    (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    {W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d)} (hW : Measurable W)
    (hWv : ∀ w (a : Set.Icc (0 : ℝ) t₀), W w a = w (a : ℝ).toNNReal) :
    Tendsto (fun k ↦ (ν.prod ((Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure.map W))
      {z | ε ≤ |llpath2_qvErr ht₀ s k z|}) atTop (𝓝 0) := by
  set BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBW
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  have : IsProbabilityMeasure (BW.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  set S : ℕ → Set (Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) := fun k ↦
    {z | ε ≤ |llpath2_qvErr ht₀ s k z|} with hS
  have hSm (k : ℕ) : MeasurableSet (S k) := (llpath2_isClosed_qv ht₀ s k ε).measurableSet
  change Tendsto (fun k ↦ (ν.prod (BW.map W)) (S k)) atTop (𝓝 0)
  simp_rw [Measure.prod_apply (hSm _)]
  have hpt (v : Vec d) : Tendsto (fun k ↦ BW.map W (Prod.mk v ⁻¹' S k)) atTop (𝓝 0) := by
    have hle (k : ℕ) : BW.map W (Prod.mk v ⁻¹' S k) ≤ ENNReal.ofReal
        (8 * (s : ℝ) ^ 2 * Book.Ch02.vecNorm v ^ 4 / ((k : ℝ) + 1) / ε ^ 2) := by
      have hq := Brownian.llgauss_qv v s (Nat.succ_pos k)
      set f : ContinuousPath (Vec d) → ℝ := fun w ↦ ∑ i ∈ range (k + 1),
        (vecDot v (w (((i + 1 : ℕ) : ℝ≥0) * s / (k + 1 : ℕ)) -
          w ((i : ℝ≥0) * s / (k + 1 : ℕ)))) ^ 2 - 2 * (s : ℝ) * Book.Ch02.vecNorm v ^ 2 with hf
      have hmem : MemLp f 2 BW := hq.1
      have hint : ∫ w, f w ^ 2 ∂BW =
          8 * (s : ℝ) ^ 2 * Book.Ch02.vecNorm v ^ 4 / ((k : ℝ) + 1) := by
        have h := hq.2
        rw [Nat.cast_succ k] at h
        simpa only [hf, Nat.cast_succ k] using h
      have heq (w : ContinuousPath (Vec d)) : llpath2_qvErr ht₀ s k (v, W w) = f w := by
        have hp (i : ℕ) (hi : i ≤ k + 1) : llpath2_proj ht₀ (v, W w) (llqv_pt s k i) =
            vecDot v (w ((i : ℝ≥0) * s / (k + 1 : ℕ))) := by
          have hle : (llqv_pt s k i : ℝ) ≤ t₀ :=
            (NNReal.coe_le_coe.2 (llqv_pt_le s hi)).trans hs
          unfold llpath2_proj
          rw [Set.projIcc_of_mem ht₀ ⟨NNReal.coe_nonneg _, hle⟩]
          dsimp only
          rw [hWv]
          simp only [Real.toNNReal_coe, llqv_pt, Nat.cast_succ]
        have hsub (a b : Vec d) : vecDot v (a - b) = vecDot v a - vecDot v b := by
          simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        unfold llpath2_qvErr
        rw [hf]
        dsimp only
        rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
        congr 1
        refine sum_congr rfl fun i hi ↦ ?_
        have hik := mem_range.1 hi
        rw [hp (i + 1) (by omega), hp i (by omega), hsub]
      rw [Measure.map_apply hW (measurable_prodMk_left (hSm k))]
      have hsub : W ⁻¹' (Prod.mk v ⁻¹' S k) ⊆
          {w | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (f w ^ 2)} := fun w hw ↦ by
        have hw' : ε ≤ |f w| := heq w ▸ hw
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (f w)]
        exact pow_le_pow_left₀ hε.le hw' 2
      refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
        hmem.integrable_sq.aemeasurable.ennreal_ofReal (ENNReal.ofReal_pos.2 (pow_pos hε 2)).ne'
        ENNReal.ofReal_ne_top).trans_eq ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _), hint, ← ENNReal.ofReal_div_of_pos (pow_pos hε 2)]
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        (8 * (s : ℝ) ^ 2 * Book.Ch02.vecNorm v ^ 4 / ((k : ℝ) + 1) / ε ^ 2)) atTop (𝓝 0) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (8 * (s : ℝ) ^ 2 * Book.Ch02.vecNorm v ^ 4)).div_const (ε ^ 2)
      simp only [mul_one_div, mul_zero, zero_div] at h
      simpa using ENNReal.tendsto_ofReal h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hle
  have h := tendsto_lintegral_of_dominated_convergence (μ := ν)
    (F := fun k v ↦ BW.map W (Prod.mk v ⁻¹' S k)) (f := fun _ ↦ 0) (fun _ ↦ 1)
    (fun k ↦ measurable_measure_prodMk_left (hSm k)) (fun k ↦ ae_of_all _ fun _ ↦ prob_le_one)
    (by simp) (ae_of_all _ hpt)
  simpa using h

/-- **The error term of the partition sums is small** when `a ≤ A`, the fourth moment of `A` and
the eighth moment of `m` are bounded, and `m`, `a` are small in probability:
`∫ (m²A + m⁴ + aA)` is at most `2θ(1+C) + …` as below, for all `θ, Λ, δ > 0`. -/
theorem llpath2_lintegral_error_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A m a : Ω → ℝ} (hA : Measurable A) (hm : Measurable m)
    (ha : Measurable a) (h : ∀ᵐ p ∂μ, 0 ≤ a p ∧ a p ≤ A p ∧ 0 ≤ m p) {C : ℝ} (hC : 0 ≤ C)
    (hA4 : ∫⁻ p, ENNReal.ofReal (A p ^ 4) ∂μ ≤ ENNReal.ofReal C)
    (hm8 : ∫⁻ p, ENNReal.ofReal (m p ^ 8) ∂μ ≤ ENNReal.ofReal C) {θ Λ δ : ℝ} (hθ : 0 < θ)
    (hΛ : 0 < Λ) :
    ∫⁻ p, ENNReal.ofReal (m p ^ 2 * A p + m p ^ 4 + a p * A p) ∂μ ≤
      ENNReal.ofReal (2 * θ * (1 + C) + (1 + 1 / (4 * θ)) * (δ ^ 4 + C / Λ) +
          (δ ^ 2 + C / Λ) / (4 * θ)) +
        ENNReal.ofReal ((1 + 1 / (4 * θ)) * Λ) * μ {p | δ < m p} +
        ENNReal.ofReal (Λ / (4 * θ)) * μ {p | δ < a p} := by
  set c : ℝ := 1 + 1 / (4 * θ) with hc
  have hc0 : 0 ≤ c := by positivity
  set k : ℝ := 2 * θ + c * δ ^ 4 + δ ^ 2 / (4 * θ) with hk
  have hk0 : 0 ≤ k := by
    have : 0 ≤ δ ^ 4 := by positivity
    positivity
  set u : ℝ := 2 * θ + 1 / (4 * θ * Λ) with hu
  have hu0 : 0 ≤ u := by positivity
  set v : ℝ := c / Λ with hv
  have hv0 : 0 ≤ v := by positivity
  set Sm : Set Ω := {p | δ < m p} with hSm
  set Sa : Set Ω := {p | δ < a p} with hSa
  have hSmm : MeasurableSet Sm := measurableSet_lt measurable_const hm
  have hSam : MeasurableSet Sa := measurableSet_lt measurable_const ha
  have hpt : ∀ᵐ p ∂μ, ENNReal.ofReal (m p ^ 2 * A p + m p ^ 4 + a p * A p) ≤
      ENNReal.ofReal k + ENNReal.ofReal u * ENNReal.ofReal (A p ^ 4) +
        ENNReal.ofReal v * ENNReal.ofReal (m p ^ 8) +
        Sm.indicator (fun _ ↦ ENNReal.ofReal (c * Λ)) p +
        Sa.indicator (fun _ ↦ ENNReal.ofReal (Λ / (4 * θ))) p := by
    filter_upwards [h] with p ⟨ha0, haA, hm0⟩
    have hA0 : 0 ≤ A p := ha0.trans haA
    have h1 : m p ^ 2 * A p ≤ m p ^ 4 / (4 * θ) + θ * A p ^ 2 := by
      have e : m p ^ 4 / (4 * θ) + θ * A p ^ 2 - m p ^ 2 * A p =
          (m p ^ 2 - 2 * θ * A p) ^ 2 / (4 * θ) := by field_simp; ring
      have : 0 ≤ (m p ^ 2 - 2 * θ * A p) ^ 2 / (4 * θ) := by positivity
      linarith
    have h2 : a p * A p ≤ a p ^ 2 / (4 * θ) + θ * A p ^ 2 := by
      have e : a p ^ 2 / (4 * θ) + θ * A p ^ 2 - a p * A p =
          (a p - 2 * θ * A p) ^ 2 / (4 * θ) := by field_simp; ring
      have : 0 ≤ (a p - 2 * θ * A p) ^ 2 / (4 * θ) := by positivity
      linarith
    have h3 : A p ^ 2 ≤ 1 + A p ^ 4 := by nlinarith [sq_nonneg (A p ^ 2 - 1)]
    set im : ℝ := Sm.indicator (fun _ ↦ Λ) p with him
    set ia : ℝ := Sa.indicator (fun _ ↦ Λ) p with hia
    have him0 : 0 ≤ im := Set.indicator_nonneg (fun _ _ ↦ hΛ.le) _
    have hia0 : 0 ≤ ia := Set.indicator_nonneg (fun _ _ ↦ hΛ.le) _
    have h4 : m p ^ 4 ≤ δ ^ 4 + im + m p ^ 8 / Λ := by
      have hd4 : 0 ≤ δ ^ 4 := by positivity
      have h8 : 0 ≤ m p ^ 8 / Λ := by positivity
      by_cases hp : δ < m p
      · have e : im = Λ := Set.indicator_of_mem (s := Sm) hp _
        have : m p ^ 4 ≤ Λ + m p ^ 8 / Λ := by
          have e2 : Λ + m p ^ 8 / Λ - m p ^ 4 =
              ((Λ - m p ^ 4 / 2) ^ 2 + 3 / 4 * (m p ^ 4) ^ 2) / Λ := by field_simp; ring
          have : 0 ≤ ((Λ - m p ^ 4 / 2) ^ 2 + 3 / 4 * (m p ^ 4) ^ 2) / Λ := by positivity
          linarith
        linarith
      · have := pow_le_pow_left₀ hm0 (not_lt.1 hp) 4
        linarith
    have h5 : a p ^ 2 ≤ δ ^ 2 + ia + A p ^ 4 / Λ := by
      have hd2 : 0 ≤ δ ^ 2 := by positivity
      have h8 : 0 ≤ A p ^ 4 / Λ := by positivity
      by_cases hp : δ < a p
      · have e : ia = Λ := Set.indicator_of_mem (s := Sa) hp _
        have : a p ^ 2 ≤ Λ + a p ^ 4 / Λ := by
          have e2 : Λ + a p ^ 4 / Λ - a p ^ 2 =
              ((Λ - a p ^ 2 / 2) ^ 2 + 3 / 4 * (a p ^ 2) ^ 2) / Λ := by field_simp; ring
          have : 0 ≤ ((Λ - a p ^ 2 / 2) ^ 2 + 3 / 4 * (a p ^ 2) ^ 2) / Λ := by positivity
          linarith
        have : a p ^ 4 / Λ ≤ A p ^ 4 / Λ :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0 haA 4) hΛ.le
        linarith
      · have := pow_le_pow_left₀ ha0 (not_lt.1 hp) 2
        linarith
    have hmain : m p ^ 2 * A p + m p ^ 4 + a p * A p ≤
        k + u * A p ^ 4 + v * m p ^ 8 + c * im + ia / (4 * θ) := by
      have h6 : c * m p ^ 4 ≤ c * (δ ^ 4 + im + m p ^ 8 / Λ) := mul_le_mul_of_nonneg_left h4 hc0
      have h7 : a p ^ 2 / (4 * θ) ≤ (δ ^ 2 + ia + A p ^ 4 / Λ) / (4 * θ) :=
        div_le_div_of_nonneg_right h5 (by positivity)
      have h8 : 2 * θ * A p ^ 2 ≤ 2 * θ * (1 + A p ^ 4) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have e1 : c * m p ^ 4 = m p ^ 4 + m p ^ 4 / (4 * θ) := by rw [hc]; ring
      have e2 : c * (δ ^ 4 + im + m p ^ 8 / Λ) = c * δ ^ 4 + c * im + v * m p ^ 8 := by
        rw [hv]; ring
      have e3 : (δ ^ 2 + ia + A p ^ 4 / Λ) / (4 * θ) =
          δ ^ 2 / (4 * θ) + ia / (4 * θ) + 1 / (4 * θ * Λ) * A p ^ 4 := by
        field_simp
      have e4 : k + u * A p ^ 4 = 2 * θ * (1 + A p ^ 4) + c * δ ^ 4 + δ ^ 2 / (4 * θ) +
          1 / (4 * θ * Λ) * A p ^ 4 := by rw [hk, hu]; ring
      linarith
    have hA4' : 0 ≤ A p ^ 4 := by positivity
    have hm8' : 0 ≤ m p ^ 8 := by positivity
    have eim : Sm.indicator (fun _ ↦ ENNReal.ofReal (c * Λ)) p = ENNReal.ofReal (c * im) := by
      by_cases hp : p ∈ Sm <;> simp [him, hp]
    have eia : Sa.indicator (fun _ ↦ ENNReal.ofReal (Λ / (4 * θ))) p =
        ENNReal.ofReal (ia / (4 * θ)) := by
      by_cases hp : p ∈ Sa <;> simp [hia, hp]
    have hcim : 0 ≤ c * im := mul_nonneg hc0 him0
    have hiaθ : 0 ≤ ia / (4 * θ) := div_nonneg hia0 (by positivity)
    rw [eim, eia, ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul hv0,
      ← ENNReal.ofReal_add hk0 (mul_nonneg hu0 hA4'),
      ← ENNReal.ofReal_add (add_nonneg hk0 (mul_nonneg hu0 hA4')) (mul_nonneg hv0 hm8'),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hk0 (mul_nonneg hu0 hA4'))
        (mul_nonneg hv0 hm8')) hcim,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hk0 (mul_nonneg hu0 hA4'))
        (mul_nonneg hv0 hm8')) hcim) hiaθ]
    exact ENNReal.ofReal_le_ofReal hmain
  refine (lintegral_mono_ae hpt).trans ?_
  have hAm : Measurable fun p ↦ ENNReal.ofReal (A p ^ 4) := (hA.pow_const 4).ennreal_ofReal
  have hmm : Measurable fun p ↦ ENNReal.ofReal (m p ^ 8) := (hm.pow_const 8).ennreal_ofReal
  rw [lintegral_add_right _ (measurable_const.indicator hSam),
    lintegral_add_right _ (measurable_const.indicator hSmm),
    lintegral_add_right _ (hmm.const_mul _), lintegral_add_right _ (hAm.const_mul _),
    lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hAm,
    lintegral_const_mul _ hmm, lintegral_indicator_const hSmm, lintegral_indicator_const hSam]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right hA4 _))
    (mul_le_mul_right hm8 _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul hv0,
    ← ENNReal.ofReal_add hk0 (mul_nonneg hu0 hC),
    ← ENNReal.ofReal_add (add_nonneg hk0 (mul_nonneg hu0 hC)) (mul_nonneg hv0 hC)]
  congr 1
  rw [hk, hu, hv]
  field_simp
  ring

end LagrangianIntermittency.PathLaw
