module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import QuenchedIntermittency.Common.Tail.Mgf
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Sums of independent variables with finitely many moments (`04-window.tex`, Lemma 6.1)

`(Z_ι)` independent, nonnegative, `‖Z_ι‖_{L^k} ≤ k σ` for `1 ≤ k ≤ q_max`, weights `w_ι ∈ (0,1]` with
`W = ∑ w_ι < ∞`, `λ = (2 e σ)⁻¹`, `T > 0` with `m₀ = ⌈2 λ T⌉ ≤ q_max`.

* `qitail_trunc_ennreal`, `qitail_trunc` (Lemma 6.1 (a)): `P[∑ min(w Z, T) > t] ≤ exp(-λ t + W)`; the first has
  the `ENNReal` sum, which is the paper's possibly infinite sum, the second the real `tsum` (`0` when not summable).
* `qitail_untrunc_ennreal`, `qitail_untrunc` (Lemma 6.1 (b), `λ T ≥ 2`):
  `P[∑ w Z > T] ≤ exp(-λ T + W) + 2^{-m₀} ∑ w^{m₀}`. The hypothesis `m₀ ≥ 2` of the paper follows from `λ T ≥ 2`. -/

public section

open MeasureTheory ProbabilityTheory Finset ENNReal

namespace QuenchedIntermittency.Common

variable {Ω ι : Type*} [MeasurableSpace Ω]

private theorem qitail_finite {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hZ0 : ∀ i ω, 0 ≤ Z i ω) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) {W : ℝ} (hW : ∀ s : Finset ι, ∑ i ∈ s, w i ≤ W) {σ : ℝ}
    (hσ : 0 < σ) {qmax : ℕ}
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    {T : ℝ} (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax) (t : ℝ) (s : Finset ι) :
    P {ω | ENNReal.ofReal t < ∑ i ∈ s, ENNReal.ofReal (min (w i * Z i ω) T)} ≤
      ENNReal.ofReal (Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * t) + W)) := by
  set l : ℝ := (2 * Real.exp 1 * σ)⁻¹ with hl
  have hlpos : 0 < l := by positivity
  set Y : ι → Ω → ℝ := fun i ω => min (w i * Z i ω) T with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => by simp only [hY]; have := hZm i; fun_prop
  have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => le_min (mul_nonneg (hw i).1.le (hZ0 i ω)) hT.le
  have hYT : ∀ i ω, Y i ω ≤ T := fun i ω => min_le_right _ _
  have hYind : iIndepFun Y P := hind.comp (fun i x => min (w i * x) T) (fun i => by fun_prop)
  have hsub : {ω | ENNReal.ofReal t < ∑ i ∈ s, ENNReal.ofReal (Y i ω)} ⊆
      {ω | t ≤ (∑ i ∈ s, Y i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hY0 i ω, ENNReal.ofReal_lt_ofReal_iff'] at hω
    simpa [Finset.sum_apply] using hω.1.le
  have hSm : Measurable (∑ i ∈ s, Y i) := by
    have := Finset.measurable_sum s fun i _ => hYm i
    simpa [← Finset.sum_fn] using this
  have hint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Y i) ω)) P := by
    refine Integrable.of_bound (C := Real.exp (l * (s.card * T))) (Real.measurable_exp.comp (measurable_const.mul hSm)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ hlpos.le
    simp only [Finset.sum_apply]
    exact (sum_le_sum fun i _ => hYT i ω).trans (by simp)
  have hchern := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, Y i) t hlpos.le hint
  rw [hYind.mgf_sum hYm] at hchern
  have hprod : ∏ i ∈ s, mgf (Y i) P l ≤ Real.exp (∑ i ∈ s, w i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => ?_
    have h1 := (qitail_mgf_trunc_le P (hZm i) (hZ0 i) (hw i).1 (hw i).2 hσ (hmom i) hT hm0).2
    exact h1.trans (by linarith [Real.add_one_le_exp (w i)])
  calc P {ω | ENNReal.ofReal t < ∑ i ∈ s, ENNReal.ofReal (Y i ω)}
      ≤ P {ω | t ≤ (∑ i ∈ s, Y i) ω} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | t ≤ (∑ i ∈ s, Y i) ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-l * t) * Real.exp (∑ i ∈ s, w i)) :=
        ENNReal.ofReal_le_ofReal (hchern.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le))
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have := hW s
        linarith

/-- **Lemma 6.1 (a)** (`04-window.tex`), with the `ENNReal` sum: `P[∑ min(w Z, T) > t] ≤ exp(-λ t + W)`,
`λ = (2 e σ)⁻¹`; the sum may be infinite. -/
theorem qitail_trunc_ennreal [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hZ0 : ∀ i ω, 0 ≤ Z i ω) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w) (σ : ℝ) (hσ : 0 < σ) (qmax : ℕ)
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    (T : ℝ) (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax) (t : ℝ) :
    P {ω | ENNReal.ofReal t < ∑' i, ENNReal.ofReal (min (w i * Z i ω) T)} ≤
      ENNReal.ofReal (Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * t) + ∑' i, w i)) := by
  have hU : {ω | ENNReal.ofReal t < ∑' i, ENNReal.ofReal (min (w i * Z i ω) T)} =
      ⋃ s : Finset ι, {ω | ENNReal.ofReal t < ∑ i ∈ s, ENNReal.ofReal (min (w i * Z i ω) T)} := by
    ext ω
    simp [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff]
  have hmono : Monotone fun s : Finset ι =>
      {ω | ENNReal.ofReal t < ∑ i ∈ s, ENNReal.ofReal (min (w i * Z i ω) T)} :=
    fun s s' h ω (hω : _ < _) => (lt_of_lt_of_le hω (Finset.sum_le_sum_of_subset
      (f := fun i => ENNReal.ofReal (min (w i * Z i ω) T)) h) :)
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun s => qitail_finite hZm hind hZ0 hw
    (fun s => hW.sum_le_tsum s fun i _ => (hw i).1.le) hσ hmom hT hm0 t s

/-- **Lemma 6.1 (a)** (`04-window.tex`, `(e.win.tail.trunc)`): for `Y_ι = min(w_ι Z_ι, T)`, `λ = (2 e σ)⁻¹` and
`m₀ = ⌈2 λ T⌉ ≤ q_max`, `P[∑ Y_ι > t] ≤ exp(-λ t + W)` for `t > 0`. (`hq` is not needed.) -/
theorem qitail_trunc [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hZ0 : ∀ i ω, 0 ≤ Z i ω) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w) (σ : ℝ) (hσ : 0 < σ) (qmax : ℕ)
    (_hq : 2 ≤ qmax)
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    (T : ℝ) (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax) (t : ℝ) (ht : 0 < t) :
    P {ω | t < ∑' i, min (w i * Z i ω) T} ≤
      ENNReal.ofReal (Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * t) + ∑' i, w i)) := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (qitail_trunc_ennreal P Z hZm hind hZ0 w hw hW σ hσ qmax hmom T hT hm0 t)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h0 : ∀ i, 0 ≤ min (w i * Z i ω) T := fun i =>
    le_min (mul_nonneg (hw i).1.le (hZ0 i ω)) hT.le
  by_cases hs : Summable fun i => min (w i * Z i ω) T
  · rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hω)).2 hω
  · rw [tsum_eq_zero_of_not_summable hs] at hω
    exact absurd hω (not_lt.2 ht.le)

/-- The event `{T < w Z}` has probability at most `(w/2)^{m₀}` when `λ T ≥ 2` (Markov of order `m₀`). -/
private theorem qitail_markov {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) {w : ℝ} (hw : 0 < w) {σ : ℝ} (hσ : 0 < σ) {qmax : ℕ}
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ qmax → eLpNorm Z k P ≤ ENNReal.ofReal (k * σ))
    {T : ℝ} (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax)
    (hlT : 2 ≤ (2 * Real.exp 1 * σ)⁻¹ * T) :
    P {ω | T < w * Z ω} ≤
      ENNReal.ofReal ((w / 2) ^ ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊) := by
  set l : ℝ := (2 * Real.exp 1 * σ)⁻¹ with hl
  set m : ℕ := ⌈2 * l * T⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by nlinarith)).ne'
  have hmle : (m : ℝ) ≤ 2 * l * T + 1 := (Nat.ceil_lt_add_one (by nlinarith)).le
  have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  -- `m σ / T ≤ 1/2`
  have hmσ : m * σ ≤ T / 2 := by
    have h1 : (m : ℝ) * σ ≤ (5 / 2 * l * T) * σ := by
      refine mul_le_mul_of_nonneg_right ?_ hσ.le
      linarith
    have h2 : l * σ = 1 / (2 * Real.exp 1) := by rw [hl]; field_simp
    calc (m : ℝ) * σ ≤ (5 / 2 * l * T) * σ := h1
      _ = 5 / 2 * (l * σ) * T := by ring
      _ = 5 / (4 * Real.exp 1) * T := by rw [h2]; field_simp; ring
      _ ≤ T / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hε : ENNReal.ofReal (T / w) ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, div_pos hT hw]
  have hmk := meas_ge_le_mul_pow_eLpNorm_enorm (μ := P) (f := Z) (p := (m : ℝ≥0∞))
    (by exact_mod_cast hm1.trans_lt' zero_lt_one |>.ne') (ENNReal.natCast_ne_top m) hε
    (fun h => absurd h ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at hmk
  have hsub : {ω | T < w * Z ω} ⊆ {ω | ENNReal.ofReal (T / w) ≤ ‖Z ω‖ₑ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.enorm_of_nonneg (hZ0 ω)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).2 (by linarith))
  refine (measure_mono hsub).trans (hmk.trans ?_)
  have hnorm : eLpNorm Z m P ≤ ENNReal.ofReal (m * σ) := hmom m hm1 hm0
  calc (ENNReal.ofReal (T / w))⁻¹ ^ m * eLpNorm Z m P ^ m
      ≤ ENNReal.ofReal (w / T) ^ m * ENNReal.ofReal (m * σ) ^ m := by
        gcongr
        rw [← ENNReal.ofReal_inv_of_pos (div_pos hT hw), inv_div]
    _ = ENNReal.ofReal ((w / T * (m * σ)) ^ m) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    _ ≤ ENNReal.ofReal ((w / 2) ^ m) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ m)
        calc w / T * (m * σ) ≤ w / T * (T / 2) := by gcongr
          _ = w / 2 := by field_simp

/-- **Lemma 6.1 (b)** (`04-window.tex`, `(e.win.tail)`), with the `ENNReal` sum: if `λ T ≥ 2`, then
`P[∑ w Z > T] ≤ exp(-λ T + W) + 2^{-m₀} ∑ w^{m₀}`, `m₀ = ⌈2 λ T⌉`. -/
theorem qitail_untrunc_ennreal [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hZ0 : ∀ i ω, 0 ≤ Z i ω) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w) (σ : ℝ) (hσ : 0 < σ) (qmax : ℕ)
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    (T : ℝ) (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax)
    (hlT : 2 ≤ (2 * Real.exp 1 * σ)⁻¹ * T) :
    P {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (w i * Z i ω)} ≤
      ENNReal.ofReal (Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * T) + ∑' i, w i)) +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ *
          ∑' i, w i ^ ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊) := by
  set m : ℕ := ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by nlinarith)).ne'
  have hsub : {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (w i * Z i ω)} ⊆
      {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (min (w i * Z i ω) T)} ∪
        ⋃ i, {ω | T < w i * Z i ω} := by
    intro ω hω
    by_cases h : ∃ i, T < w i * Z i ω
    · exact Or.inr (Set.mem_iUnion.2 h)
    · push Not at h
      refine Or.inl ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [tsum_congr fun i => by rw [min_eq_left (h i)]]
  have hsumm : Summable fun i => (w i / 2) ^ m := by
    refine Summable.of_nonneg_of_le (fun i => by have := (hw i).1; positivity) (fun i => ?_) hW
    calc (w i / 2) ^ m ≤ w i ^ m := pow_le_pow_left₀ (by have := (hw i).1; positivity)
          (by linarith [(hw i).1]) m
      _ ≤ w i := pow_le_of_le_one (hw i).1.le (hw i).2 (Nat.one_le_iff_ne_zero.1 hm1)
  have hmk : ∀ i, P {ω | T < w i * Z i ω} ≤ ENNReal.ofReal ((w i / 2) ^ m) := fun i =>
    qitail_markov (hZ0 i) (hw i).1 hσ (hmom i) hT hm0 hlT
  calc P {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (w i * Z i ω)}
      ≤ P ({ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (min (w i * Z i ω) T)} ∪
        ⋃ i, {ω | T < w i * Z i ω}) := measure_mono hsub
    _ ≤ P {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (min (w i * Z i ω) T)} +
        P (⋃ i, {ω | T < w i * Z i ω}) := measure_union_le _ _
    _ ≤ _ := by
        refine add_le_add (qitail_trunc_ennreal P Z hZm hind hZ0 w hw hW σ hσ qmax hmom T hT hm0 T)
          ((measure_iUnion_le _).trans ?_)
        calc ∑' i, P {ω | T < w i * Z i ω} ≤ ∑' i, ENNReal.ofReal ((w i / 2) ^ m) :=
              ENNReal.tsum_le_tsum hmk
          _ = ENNReal.ofReal (∑' i, (w i / 2) ^ m) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun i => by have := (hw i).1; positivity) hsumm).symm
          _ = _ := by
              congr 1
              rw [← tsum_mul_left]
              exact tsum_congr fun i => by rw [div_pow, inv_pow]; ring

/-- **Lemma 6.1 (b)** (`04-window.tex`, `(e.win.tail)`): if `λ T ≥ 2`, then
`P[∑ w Z > T] ≤ exp(-λ T + W) + 2^{-m₀} ∑ w^{m₀}`, `λ = (2 e σ)⁻¹`, `m₀ = ⌈2 λ T⌉ ≤ q_max`; the real `tsum`
is `0` when not summable (see `qitail_untrunc_ennreal` for the possibly infinite sum). -/
theorem qitail_untrunc [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hZ0 : ∀ i ω, 0 ≤ Z i ω) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w) (σ : ℝ) (hσ : 0 < σ) (qmax : ℕ)
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    (T : ℝ) (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax)
    (hlT : 2 ≤ (2 * Real.exp 1 * σ)⁻¹ * T) :
    P {ω | T < ∑' i, w i * Z i ω} ≤
      ENNReal.ofReal (Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * T) + ∑' i, w i)) +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ *
          ∑' i, w i ^ ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊) := by
  refine le_trans (measure_mono fun ω hω => ?_)
    (qitail_untrunc_ennreal P Z hZm hind hZ0 w hw hW σ hσ qmax hmom T hT hm0 hlT)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h0 : ∀ i, 0 ≤ w i * Z i ω := fun i => mul_nonneg (hw i).1.le (hZ0 i ω)
  by_cases hs : Summable fun i => w i * Z i ω
  · rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact (ENNReal.ofReal_lt_ofReal_iff (hT.trans hω)).2 hω
  · rw [tsum_eq_zero_of_not_summable hs] at hω
    exact absurd hω (not_lt.2 hT.le)

end QuenchedIntermittency.Common
