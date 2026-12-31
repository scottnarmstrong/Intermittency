module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Thin.Rates.Logs

/-! # Convergence in probability and the partition exponent (Theorem 3.14, Step 4)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 4. Markov's inequality and the upper bound for the mean give
the upper bound in probability, and the lower bound with probability at least `1/2` gives the lower bound for the mean.
The partition exponent is a decreasing function of `E_N(q)`, with `(T_N - d(q - 1))/γ = q - A + O(1/H)` when
`H⁻¹ log E_N(q) = A - q`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

/-- **Step 4.** The limits in probability and of the means. -/
theorem tendsto_of_bounds {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {X : ℕ → Ω → ℝ≥0∞} {H : ℕ → ℝ} {c : ℝ} (hH : Tendsto H atTop atTop) (hX : ∀ᶠ n in atTop, AEMeasurable (X n) (P n))
    (hup : limsup (fun n ↦ ENNReal.log (∫⁻ ω, X n ω ∂P n) * (((H n)⁻¹ : ℝ) : EReal)) atTop ≤ (c : EReal))
    (hlow : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | ¬ ((c - η : ℝ) : EReal) ≤
      ENNReal.log (X n ω) * (((H n)⁻¹ : ℝ) : EReal)}) atTop (𝓝 0)) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | ¬ (
      ((c - η : ℝ) : EReal) ≤ ENNReal.log (X n ω) * (((H n)⁻¹ : ℝ) : EReal) ∧
      ENNReal.log (X n ω) * (((H n)⁻¹ : ℝ) : EReal) ≤ ((c + η : ℝ) : EReal))}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ ENNReal.log (∫⁻ ω, X n ω ∂P n) * (((H n)⁻¹ : ℝ) : EReal)) atTop (𝓝 (c : EReal)) := by
  constructor
  · intro η hη
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-(η / 2 * H n)))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hH.const_mul_atTop (half_pos hη))))
      rwa [ENNReal.ofReal_zero] at h
    have h2 := (hlow η hη).add h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun _ ↦ zero_le) ?_
    have h3 : (c : EReal) < ((c + η / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith only [hη])
    filter_upwards [hX, hH.eventually_gt_atTop 0, eventually_lt_of_limsup_lt (hup.trans_lt h3)] with n hXn hn hmean
    have hmean' := (rate_le_iff hn).1 hmean.le
    refine (measure_mono (t := {ω | ¬ ((c - η : ℝ) : EReal) ≤ ENNReal.log (X n ω) * (((H n)⁻¹ : ℝ) : EReal)} ∪
      {ω | ENNReal.ofReal (Real.exp ((c + η) * H n)) ≤ X n ω}) fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    · by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      exact hω ⟨not_not.1 hcon.1, (rate_le_iff hn).2 (le_of_lt (not_le.1 hcon.2))⟩
    · have h4 := (mul_meas_ge_le_lintegral₀ hXn (ENNReal.ofReal (Real.exp ((c + η) * H n)))).trans hmean'
      have h5 : ENNReal.ofReal (Real.exp ((c + η / 2) * H n)) =
          ENNReal.ofReal (Real.exp ((c + η) * H n)) * ENNReal.ofReal (Real.exp (-(η / 2 * H n))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      rw [h5] at h4
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 h4
  · refine tendsto_of_le_liminf_of_limsup_le (le_liminf_rate fun η hη ↦ ?_) hup (by isBoundedDefault)
      (by isBoundedDefault)
    have h1 := (hlow (η / 2) (half_pos hη)).eventually_le_const (show (0 : ℝ≥0∞) < 2⁻¹ by simp)
    filter_upwards [hX, hH.eventually_gt_atTop 0, h1, hH.eventually_ge_atTop (-Real.log 2⁻¹ / (η / 2))] with
      n hXn hn hbad hHn
    refine (le_rate_iff hn).2 ?_
    simp only [le_rate_iff hn] at hbad
    set S : Set Ω := {ω | ENNReal.ofReal (Real.exp ((c - η / 2) * H n)) ≤ X n ω} with hS
    have h2 : 2⁻¹ ≤ P n S := by
      have h3 : 1 ≤ P n S + P n Sᶜ := by
        rw [← measure_univ (μ := P n)]
        exact measure_univ_le_add_compl S
      have h4 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ≤ P n S + 2⁻¹ := by
        rw [ENNReal.inv_two_add_inv_two]
        exact h3.trans (add_le_add le_rfl hbad)
      exact (ENNReal.add_le_add_iff_right (by simp)).1 h4
    have h5 := exp_le_mul_exp (a := c - η / 2) (by norm_num : (0 : ℝ) < 2⁻¹) (half_pos hη) hHn
    rw [sub_sub, add_halves] at h5
    calc ENNReal.ofReal (Real.exp ((c - η) * H n)) ≤ ENNReal.ofReal (2⁻¹ * Real.exp ((c - η / 2) * H n)) :=
          ENNReal.ofReal_le_ofReal h5
      _ = ENNReal.ofReal (Real.exp ((c - η / 2) * H n)) * 2⁻¹ := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_comm, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (Real.exp ((c - η / 2) * H n)) * P n S := mul_le_mul' le_rfl h2
      _ ≤ _ := mul_meas_ge_le_lintegral₀ hXn _

/-- The normalized deviation `(T_N - d(q - 1))/γ` as a function of `E_N(q)`. -/
@[expose] noncomputable def partRate (d : ℕ) (q : ℝ) (N : ℕ) (γ : ℝ) (x : ℝ≥0∞) : EReal :=
  (((d * (q - 1) + 2 * d / N : ℝ) : EReal) - ENNReal.log x * ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) -
    ((d * (q - 1) : ℝ) : EReal)) * ((γ⁻¹ : ℝ) : EReal)

/-- The partition exponent in terms of `E_N(q)`. -/
theorem partitionExponent_eq_partRate {d : ℕ} (m : Measure (Vec d)) {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N)
    (h : -(N : ℤ) ≤ -2) (γ : ℝ) :
    (partitionExponent m q (cubeCells 0 (-2) (-(N : ℤ)) h) N hN hq.ne' (cubeCells_nonempty _ _ _ _)
      (cubeCells_measurableSet _ _ _ _) - ((d * (q - 1) : ℝ) : EReal)) * ((γ⁻¹ : ℝ) : EReal) =
      partRate d q N γ (cellDensityAvg m q hq 0 (-2) (-(N : ℤ)) h) := by
  have h1 := Cells.log_cellDensityAvg m q hq 0 (-2) N hN h
  rw [show (d : ℝ) * (q - 1) - d * ((-2 : ℤ) : ℝ) / N = d * (q - 1) + 2 * d / N by push_cast; ring] at h1
  rw [partRate, h1]
  congr 2
  generalize partitionExponent m q (cubeCells 0 (-2) (-(N : ℤ)) h) N hN hq.ne' (cubeCells_nonempty _ _ _ _)
    (cubeCells_measurableSet _ _ _ _) = t
  generalize (d : ℝ) * (q - 1) + 2 * d / N = a
  induction t using EReal.rec with
  | bot => simp
  | top => simp
  | coe t =>
    norm_cast
    ring

theorem measurable_partRate (d : ℕ) (q : ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 < γ) : Measurable (partRate d q N γ) := by
  refine Antitone.measurable fun x y hxy ↦ ?_
  have h1 : (0 : EReal) ≤ ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    exact EReal.coe_nonneg.2 (by positivity)
  have h2 : (0 : EReal) ≤ ((γ⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.2 (inv_nonneg.2 hγ.le)
  exact mul_le_mul_of_nonneg_right (EReal.sub_le_sub (EReal.sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right (ENNReal.log_le_log hxy) h1)) le_rfl) h2

/-- The rate of `E_N(q)` gives that of the partition exponent, when `H` is large. -/
theorem partRate_bounds {d : ℕ} {q γ c η H : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hH : H = ((N : ℝ) - 2) * γ * Real.log 3) (hH0 : 0 < H) (hHη : 4 * (d + |c|) * Real.log 3 / η ≤ H) {x : ℝ≥0∞}
    (h1 : ((c - η / 2 : ℝ) : EReal) ≤ ENNReal.log x * ((H⁻¹ : ℝ) : EReal))
    (h2 : ENNReal.log x * ((H⁻¹ : ℝ) : EReal) ≤ ((c + η / 2 : ℝ) : EReal)) :
    ((-c - η : ℝ) : EReal) ≤ partRate d q N γ x ∧ partRate d q N γ x ≤ ((-c + η : ℝ) : EReal) := by
  rw [le_rate_iff hH0] at h1
  rw [rate_le_iff hH0] at h2
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h1
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ x = ENNReal.ofReal r :=
    ⟨x.toReal, ENNReal.toReal_pos hx0.ne' hxt, (ENNReal.ofReal_toReal hxt).symm⟩
  have h1' := (Real.le_log_iff_exp_le hr).2 ((ENNReal.ofReal_le_ofReal_iff hr.le).1 h1)
  have h2' := (Real.log_le_iff_le_exp hr).2 ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : partRate d q N γ (ENNReal.ofReal r) =
      (((2 * d * Real.log 3 - Real.log r) / (H + 2 * γ * Real.log 3) : ℝ) : EReal) := by
    rw [partRate, ENNReal.log_ofReal_of_pos hr]
    norm_cast
    rw [show H + 2 * γ * Real.log 3 = N * γ * Real.log 3 by rw [hH]; ring]
    field_simp
    ring
  have hG : 0 < H + 2 * γ * Real.log 3 := by positivity
  rw [div_le_iff₀ hη] at hHη
  have h3 : |c| * (2 * γ * Real.log 3) ≤ 2 * (|c| * Real.log 3) := by
    have := mul_le_mul_of_nonneg_right hγ1 (show 0 ≤ 2 * (|c| * Real.log 3) by positivity)
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self c) (show 0 ≤ 2 * γ * Real.log 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right (neg_abs_le c) (show 0 ≤ 2 * γ * Real.log 3 by positivity)
  have h6 : 0 ≤ η * (2 * γ * Real.log 3) := by positivity
  have h7 : 0 ≤ d * Real.log 3 := by positivity
  have h8 : 0 ≤ |c| * Real.log 3 := by positivity
  rw [e, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀ hG, div_le_iff₀ hG]
  constructor
  · linarith only [h2', hHη, h3, h4, h5, h6, h7, h8]
  · linarith only [h1', hHη, h3, h4, h5, h6, h7, h8]

end ScalarMultifractal.Thin.Rates
