module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Families of random variables which tend to zero in `L^p`

The `L^p` norm of a random variable with values in `[0, ∞]`, and the rules for sums and products of families
which are bounded or tend to zero in `L^p`. They are used for Lemma 3.5, where the variables are uniform norms
of random fields on compact sets.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `L^p(P)` norm of a random variable with values in `[0, ∞]`. -/
@[expose] noncomputable def lpSize (P : Measure Ω) (p : ℝ) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, X ω ^ p ∂P) ^ (1 / p)

/-- The family `X` tends to zero in `L^p(P)` along `l`. -/
@[expose] def LpSmall {ι : Type*} (P : Measure Ω) (l : Filter ι) (p : ℝ) (X : ι → Ω → ℝ≥0∞) : Prop :=
  Tendsto (fun i => lpSize P p (X i)) l (𝓝 0)

/-- The family `X` is bounded in `L^p(P)` along `l`. -/
@[expose] def LpBdd {ι : Type*} (P : Measure Ω) (l : Filter ι) (p : ℝ) (X : ι → Ω → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in l, lpSize P p (X i) ≤ C

variable {P : Measure Ω} {p : ℝ} {X Y : Ω → ℝ≥0∞}

theorem lpSize_mono (hp : 0 ≤ p) (h : ∀ ω, X ω ≤ Y ω) : lpSize P p X ≤ lpSize P p Y := by
  unfold lpSize
  gcongr with ω
  exact h ω

theorem lpSize_add_le (hp : 1 ≤ p) (hX : Measurable X) (hY : Measurable Y) :
    lpSize P p (fun ω => X ω + Y ω) ≤ lpSize P p X + lpSize P p Y :=
  ENNReal.lintegral_Lp_add_le hX.aemeasurable hY.aemeasurable hp

theorem lpSize_mul_le (hp : 0 < p) (hX : Measurable X) (hY : Measurable Y) :
    lpSize P p (fun ω => X ω * Y ω) ≤ lpSize P (2 * p) X * lpSize P (2 * p) Y :=
  ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp (by linarith) (by field_simp; norm_num) P
    hX.aemeasurable hY.aemeasurable

theorem lpSize_const_mul (hp : 0 < p) (c : ℝ≥0∞) (hX : Measurable X) :
    lpSize P p (fun ω => c * X ω) = c * lpSize P p X := by
  unfold lpSize
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hX.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem lpSize_const [IsProbabilityMeasure P] (hp : 0 < p) (c : ℝ≥0∞) :
    lpSize P p (fun _ => c) = c := by
  unfold lpSize
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

theorem lpSize_le_two_mul [IsProbabilityMeasure P] (hp : 0 < p) (hX : Measurable X) :
    lpSize P p X ≤ lpSize P (2 * p) X := by
  have h := lpSize_mul_le (P := P) hp hX (measurable_const (a := (1 : ℝ≥0∞)))
  rw [lpSize_const (by linarith)] at h
  simpa only [mul_one] using h

section Families

variable {ι : Type*} {l : Filter ι} {A B : ι → Ω → ℝ≥0∞}

theorem LpSmall.mono (hB : LpSmall P l p B) (hp : 0 ≤ p) (h : ∀ᶠ i in l, ∀ ω, A i ω ≤ B i ω) :
    LpSmall P l p A :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _ => zero_le)
    (h.mono fun _ hi => lpSize_mono hp hi)

theorem LpSmall.add (hA : LpSmall P l p A) (hB : LpSmall P l p B) (hp : 1 ≤ p)
    (hAm : ∀ᶠ i in l, Measurable (A i)) (hBm : ∀ᶠ i in l, Measurable (B i)) :
    LpSmall P l p (fun i ω => A i ω + B i ω) := by
  have h : Tendsto (fun i => lpSize P p (A i) + lpSize P p (B i)) l (𝓝 0) := by
    simpa only [add_zero] using Tendsto.add hA hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hAm, hBm] with i h1 h2 using lpSize_add_le hp h1 h2

theorem LpBdd.add (hA : LpBdd P l p A) (hB : LpBdd P l p B) (hp : 1 ≤ p)
    (hAm : ∀ᶠ i in l, Measurable (A i)) (hBm : ∀ᶠ i in l, Measurable (B i)) :
    LpBdd P l p (fun i ω => A i ω + B i ω) := by
  obtain ⟨C, hC, h⟩ := hA
  obtain ⟨D, hD, k⟩ := hB
  refine ⟨C + D, ENNReal.add_ne_top.2 ⟨hC, hD⟩, ?_⟩
  filter_upwards [h, k, hAm, hBm] with i h1 h2 h3 h4
  exact (lpSize_add_le hp h3 h4).trans (add_le_add h1 h2)

theorem LpBdd.mono (hB : LpBdd P l p B) (hp : 0 ≤ p) (h : ∀ᶠ i in l, ∀ ω, A i ω ≤ B i ω) :
    LpBdd P l p A := by
  obtain ⟨C, hC, k⟩ := hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, k] with i h1 h2 using (lpSize_mono hp h1).trans h2

theorem LpSmall.bdd (hA : LpSmall P l p A) : LpBdd P l p A :=
  ⟨1, ENNReal.one_ne_top, hA.eventually_le_const zero_lt_one⟩

theorem LpSmall.mul_bdd (hA : LpSmall P l (2 * p) A) (hB : LpBdd P l (2 * p) B) (hp : 0 < p)
    (hAm : ∀ᶠ i in l, Measurable (A i)) (hBm : ∀ᶠ i in l, Measurable (B i)) :
    LpSmall P l p (fun i ω => A i ω * B i ω) := by
  obtain ⟨C, hC, k⟩ := hB
  have h : Tendsto (fun i => lpSize P (2 * p) (A i) * C) l (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hA (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [k, hAm, hBm] with i h1 h2 h3
  exact (lpSize_mul_le hp h2 h3).trans (mul_le_mul_right h1 _)

theorem LpBdd.mul (hA : LpBdd P l (2 * p) A) (hB : LpBdd P l (2 * p) B) (hp : 0 < p)
    (hAm : ∀ᶠ i in l, Measurable (A i)) (hBm : ∀ᶠ i in l, Measurable (B i)) :
    LpBdd P l p (fun i ω => A i ω * B i ω) := by
  obtain ⟨C, hC, h⟩ := hA
  obtain ⟨D, hD, k⟩ := hB
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, ?_⟩
  filter_upwards [h, k, hAm, hBm] with i h1 h2 h3 h4
  exact (lpSize_mul_le hp h3 h4).trans (mul_le_mul' h1 h2)

/-- Deterministic small factors make a bounded family small. -/
theorem LpBdd.small_const_mul (hA : LpBdd P l p A) (hp : 0 < p) {c : ι → ℝ≥0∞}
    (hc : Tendsto c l (𝓝 0)) (hAm : ∀ᶠ i in l, Measurable (A i)) :
    LpSmall P l p (fun i ω => c i * A i ω) := by
  obtain ⟨C, hC, h⟩ := hA
  have h' : Tendsto (fun i => c i * C) l (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hc (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, hAm] with i h1 h2
  rw [lpSize_const_mul hp _ h2]
  exact mul_le_mul_right h1 _

/-- Deterministic bounded factors keep a small family small. -/
theorem LpSmall.const_mul (hA : LpSmall P l p A) (hp : 0 < p) {c : ι → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hc : ∀ᶠ i in l, c i ≤ C) (hAm : ∀ᶠ i in l, Measurable (A i)) :
    LpSmall P l p (fun i ω => c i * A i ω) := by
  have h' : Tendsto (fun i => C * lpSize P p (A i)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hA (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hc, hAm] with i h1 h2
  rw [lpSize_const_mul hp _ h2]
  exact mul_le_mul_left h1 _

theorem LpSmall.of_two_mul [IsProbabilityMeasure P] (hA : LpSmall P l (2 * p) A) (hp : 0 < p)
    (hAm : ∀ᶠ i in l, Measurable (A i)) : LpSmall P l p A :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA (Eventually.of_forall fun _ => zero_le)
    (hAm.mono fun _ hi => lpSize_le_two_mul hp hi)

theorem LpBdd.of_const (hX : lpSize P p X ≠ ∞) : LpBdd P l p (fun _ => X) :=
  ⟨_, hX, Eventually.of_forall fun _ => le_rfl⟩

/-- Dominated convergence: a family dominated by one variable in `L^p` which tends to zero
pointwise is small. -/
theorem lpSmall_of_dominated [l.IsCountablyGenerated] (hp : 0 < p) (hX : lpSize P p X ≠ ∞)
    (hAm : ∀ᶠ i in l, Measurable (A i)) (hle : ∀ᶠ i in l, ∀ ω, A i ω ≤ X ω)
    (h : ∀ ω, Tendsto (fun i => A i ω) l (𝓝 0)) : LpSmall P l p A := by
  have hX' : ∫⁻ ω, X ω ^ p ∂P ≠ ∞ := fun h' => hX (by
    rw [lpSize, h', ENNReal.top_rpow_of_pos (by positivity)])
  have h1 : Tendsto (fun i => ∫⁻ ω, A i ω ^ p ∂P) l (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun ω => X ω ^ p)
      (hAm.mono fun i hi => hi.pow_const p)
      (hle.mono fun i hi => ae_of_all _ fun ω => ENNReal.rpow_le_rpow (hi ω) hp.le) hX'
      (ae_of_all _ fun ω => ?_)
    have := (h ω).ennrpow_const p
    rwa [ENNReal.zero_rpow_of_pos hp] at this
  rw [lintegral_zero] at h1
  have := h1.ennrpow_const (1 / p)
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

end Families

end MatrixChaos
