module

public import MatrixChaos.Common.Euler.Defs.Driver
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Euler.MomentsQ.DetExpansion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Matrix

/-! # Determinants of dyadic Euler products

The quadratic variation of a Gaussian driver converges along dyadic meshes. The sum of
cubic errors is almost surely summable, which also makes all factors eventually positive.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal Interval

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Λ : ℝ≥0} {C₀ : ℝ}

omit [MeasurableSpace Ω] in
/-- The determinant of the Euler product is the product of the determinants of its factors. -/
theorem det_eulerProd (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (π : List ℝ≥0) (ω : Ω) :
    det (eulerProd B π ω) = ((π.zip π.tail).map fun t => det (1 + (B t.2 ω - B t.1 ω))).prod := by
  have he := (detMonoidHom : Matrix (Fin d) (Fin d) ℝ →* ℝ).map_list_prod
    (((π.zip π.tail).reverse.map fun t => 1 + (B t.2 ω - B t.1 ω)))
  simp only [coe_detMonoidHom, List.map_map, Function.comp_def] at he
  conv at he => rhs; rw [List.map_reverse, List.prod_reverse]
  exact he

private noncomputable def dyadicTime (Λ : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min ((i : ℝ≥0) * Λ / (2 ^ n : ℕ)) Λ

private theorem dyadicTime_le (Λ : ℝ≥0) (n i : ℕ) : dyadicTime Λ n i ≤ Λ := min_le_right _ _

private theorem dyadicTime_mono (Λ : ℝ≥0) (n : ℕ) : Monotone (dyadicTime Λ n) := by
  intro i j hij
  dsimp only [dyadicTime]
  gcongr

private theorem dyadicTime_eq {n i : ℕ} (hi : i ≤ 2 ^ n) :
    dyadicTime Λ n i = (i : ℝ≥0) * Λ / (2 ^ n : ℕ) := by
  apply min_eq_left
  have hn : (0 : ℝ≥0) < ((2 ^ n : ℕ) : ℝ≥0) := by positivity
  apply (div_le_iff₀ hn).2
  rw [mul_comm Λ]
  gcongr

private theorem dyadicTime_step {n i : ℕ} (hi : i < 2 ^ n) :
    (dyadicTime Λ n (i + 1) : ℝ) - (dyadicTime Λ n i : ℝ) = (Λ : ℝ) / (2 : ℝ) ^ n := by
  rw [dyadicTime_eq hi.le, dyadicTime_eq (Nat.succ_le_of_lt hi)]
  push_cast
  ring

private noncomputable def dyadicIncrement
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ≥0) (n i : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  B (dyadicTime Λ n (i + 1)) ω - B (dyadicTime Λ n i) ω

private theorem normalized_sum_scale (n : ℕ) (r : ℝ) :
    (2 : ℝ) ^ n * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ r = (Λ : ℝ) ^ r * ((2 : ℝ) ^ (1 - r)) ^ n := by
  let N := (2 : ℝ) ^ n
  have hN : 0 < N := by positivity
  have hh : N / N ^ r = ((2 : ℝ) ^ (1 - r)) ^ n := by
    calc
      _ = N ^ (1 - r) := by rw [Real.rpow_sub hN, Real.rpow_one]
      _ = _ := by
        dsimp only [N]
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [Real.div_rpow Λ.coe_nonneg hN.le, ← hh]
  ring

private theorem ae_tendsto_zero_of_integral_summable {f : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n ω, 0 ≤ f n ω)
    (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ b n) (hs : Summable b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hf (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (f n ω)) P :=
    (hi n).aemeasurable.ennreal_ofReal
  have hsum : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂P) ≤ ENNReal.ofReal (∑' n, b n) := by
    rw [lintegral_tsum hf, ENNReal.ofReal_tsum_of_nonneg
      (fun n => (integral_nonneg (hn n)).trans (hb n)) hs]
    exact ENNReal.tsum_le_tsum fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))]
      exact ENNReal.ofReal_le_ofReal (hb n)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf) (hsum.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hh : Tendsto (fun n => (ENNReal.ofReal (f n ω)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simpa only [ENNReal.toReal_ofReal (hn _ ω), ENNReal.toReal_zero] using hh

private theorem integral_rpow_dyadicIncrement (q : ℝ) (hq : 2 ≤ q) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ},
      IsEulerDriver P Λ C₀ B Sig → ∀ n i : ℕ, i < 2 ^ n →
      Integrable (fun ω => frobNorm (dyadicIncrement B Λ n i ω) ^ q) P ∧
        (∫ ω, frobNorm (dyadicIncrement B Λ n i ω) ^ q ∂P) ≤
          C * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ (q / 2) := by
  obtain ⟨C, hC, HC⟩ :=
    IsEulerDriver.integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) q hq C₀
  refine ⟨C, hC, fun h n i hi => ?_⟩
  simpa only [dyadicIncrement, dyadicTime_step hi] using
    HC h (dyadicTime_mono _ n (Nat.le_succ i)) (dyadicTime_le _ n (i + 1))

private theorem summable_dyadic_geometric (C : ℝ) {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => C * ((2 : ℝ) ^ (1 - r)) ^ n) :=
  (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr))).mul_left _

private theorem ae_cubic_bound (h : IsEulerDriver P Λ C₀ B Sig) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (2 ^ n),
      frobNorm (dyadicIncrement B Λ n i ω) ^ 3) atTop (𝓝 0) := by
  obtain ⟨C, _, HC⟩ := integral_rpow_dyadicIncrement (Ω := Ω) (d := d) 3 (by norm_num) C₀
  have him (n i : ℕ) (hi : i ∈ Finset.range (2 ^ n)) :
      Integrable (fun ω => frobNorm (dyadicIncrement B Λ n i ω) ^ 3) P ∧
        (∫ ω, frobNorm (dyadicIncrement B Λ n i ω) ^ 3 ∂P) ≤
          C * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ (3 / 2 : ℝ) := by
    have ep (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    simpa only [ep] using HC h n i (Finset.mem_range.mp hi)
  refine ae_tendsto_zero_of_integral_summable
    (fun n => integrable_finsetSum _ fun i hi => (him n i hi).1)
    (fun n ω => Finset.sum_nonneg fun i _ => pow_nonneg (frobNorm_nonneg _) _) ?_
    (summable_dyadic_geometric (C * (Λ : ℝ) ^ (3 / 2 : ℝ)) (r := 3 / 2) (by norm_num))
  intro n
  rw [integral_finsetSum _ fun i hi => (him n i hi).1]
  calc
    _ ≤ ∑ _i ∈ Finset.range (2 ^ n), C * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ (3 / 2 : ℝ) :=
      Finset.sum_le_sum fun i hi => (him n i hi).2
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_left_comm ((2 : ℝ) ^ n), normalized_sum_scale, ← mul_assoc]

private theorem intervalIntegrable_trace_density_entry (h : IsEulerDriver P Λ C₀ B Sig)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ)
    (i j : Fin d) : IntervalIntegrable (fun ρ => Sig ρ i j j i) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
    refine Measure.integrableOn_of_bounded (M := C₀) measure_Ioc_lt_top.ne
      (h.sig_measurable i j j i).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun ρ hρ =>
      h.sig_bound ρ ⟨a.coe_nonneg.trans hρ.1.le, hρ.2.trans (NNReal.coe_le_coe.mpr hb)⟩ i j j i)
private theorem intervalIntegrable_fun_finsetSum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun ρ => ∑ i ∈ s, f i ρ) volume a b := by
  convert IntervalIntegrable.sum s hf using 1
  funext ρ
  rw [Finset.sum_apply]

private theorem integral_trace_incr_mul (h : IsEulerDriver P Λ C₀ B Sig)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) :
    (∫ ω, trace ((B b ω - B a ω) * (B b ω - B a ω)) ∂P) =
      ∫ ρ in (a : ℝ)..(b : ℝ), ∑ i, ∑ j, Sig ρ i j j i := by
  have hi (i j : Fin d) : Integrable (fun ω => (B b ω - B a ω) i j * (B b ω - B a ω) j i) P :=
    (h.memLp_increment (hab.trans hb) hb i j (p := 2) ENNReal.ofNat_ne_top).integrable_mul
      (h.memLp_increment (hab.trans hb) hb j i (p := 2) ENNReal.ofNat_ne_top)
  have hI := intervalIntegrable_trace_density_entry h hab hb
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j,
    h.integral_increment_mul hab hb]
  have hj (i : Fin d) : IntervalIntegrable (fun ρ => ∑ j, Sig ρ i j j i) volume a b :=
    intervalIntegrable_fun_finsetSum Finset.univ (fun j _ => hI i j)
  have H := intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin d)))
    (f := fun i ρ => ∑ j, Sig ρ i j j i) (fun i _ => hj i)
  rw [H]
  exact Finset.sum_congr rfl fun i _ =>
    (intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j ρ => Sig ρ i j j i)
      (fun j _ => hI i j)).symm

private theorem integral_trace_density_additive (h : IsEulerDriver P Λ C₀ B Sig)
    (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    (∑ i ∈ Finset.range j, ∫ ρ in (dyadicTime Λ n i : ℝ)..(dyadicTime Λ n (i + 1) : ℝ),
      ∑ k, ∑ l, Sig ρ k l l k) =
        ∫ ρ in (0 : ℝ)..(dyadicTime Λ n j : ℝ), ∑ k, ∑ l, Sig ρ k l l k := by
  have hint {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) :
      IntervalIntegrable (fun ρ => ∑ k, ∑ l, Sig ρ k l l k) volume a b := by
    have H (k : Fin d) : IntervalIntegrable (fun ρ => ∑ l, Sig ρ k l l k) volume a b :=
      intervalIntegrable_fun_finsetSum Finset.univ
        (fun l _ => intervalIntegrable_trace_density_entry h hab hb k l)
    exact intervalIntegrable_fun_finsetSum Finset.univ (fun k _ => H k)
  induction j with
  | zero => simp [dyadicTime]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hj)]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint zero_le (dyadicTime_le Λ n j))
      (hint (dyadicTime_mono Λ n (Nat.le_succ j)) (dyadicTime_le Λ n (j + 1)))

private theorem trace_sq_measurable : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => trace (A * A)) := by
  have h : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => trace (A * A)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hentry (i j : Fin d) : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hentry i j).mul (hentry j i)
  exact h.measurable

private theorem trace_sq_moment {D : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable D) (hD : Integrable (fun ω => frobNorm (D ω) ^ 4) P) :
    MemLp (fun ω => trace (D ω * D ω)) 2 P ∧
      (∫ ω, trace (D ω * D ω) ^ 2 ∂P) ≤ (d : ℝ) ^ 2 * ∫ ω, frobNorm (D ω) ^ 4 ∂P := by
  have hle (A : Matrix (Fin d) (Fin d) ℝ) : trace (A * A) ^ 2 ≤ (d : ℝ) ^ 2 * frobNorm A ^ 4 := by
    have h := (abs_trace_le_frobNorm (A * A)).trans (mul_le_mul_of_nonneg_left
      (frobNorm_mul_le A A) (Nat.cast_nonneg d))
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    exact hh.trans_eq (by ring)
  have hc : Measurable (fun ω => trace (D ω * D ω)) := trace_sq_measurable.comp hm
  have hi : Integrable (fun ω => trace (D ω * D ω) ^ 2) P :=
    (hD.const_mul ((d : ℝ) ^ 2)).mono' (hc.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle (D ω))
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_rpow_iff hc.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hi
  · rw [← integral_const_mul]
    exact integral_mono hi (hD.const_mul _) fun ω => hle (D ω)

private theorem measurable_dyadicIncrement (h : IsEulerDriver P Λ C₀ B Sig) (n i : ℕ) :
    Measurable (dyadicIncrement B Λ n i) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  exact (h.measurable _).sub (h.measurable _)

private theorem ae_trace_quadratic_variation (h : IsEulerDriver P Λ C₀ B Sig) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (2 ^ n),
      trace (dyadicIncrement B Λ n i ω * dyadicIncrement B Λ n i ω)) atTop
      (𝓝 (∫ ρ in (0 : ℝ)..(Λ : ℝ), ∑ k, ∑ l, Sig ρ k l l k)) := by
  have := h.isProbabilityMeasure
  obtain ⟨C, hC, HC⟩ := integral_rpow_dyadicIncrement (Ω := Ω) (d := d) 4 (by norm_num) C₀
  let m := ∫ ρ in (0 : ℝ)..(Λ : ℝ), ∑ k, ∑ l, Sig ρ k l l k
  let Q := fun n i ω => trace (dyadicIncrement B Λ n i ω * dyadicIncrement B Λ n i ω)
  let S := fun n ω => ∑ i ∈ Finset.range (2 ^ n), Q n i ω
  let K := (d : ℝ) ^ 2 * C
  have hQ (n i : ℕ) (hi : i ∈ Finset.range (2 ^ n)) :
      MemLp (Q n i) 2 P ∧ (∫ ω, Q n i ω ^ 2 ∂P) ≤ K * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ 2 := by
    have ep (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := Real.rpow_natCast x 4
    have he (x : ℝ) : x ^ (4 / 2 : ℝ) = x ^ (2 : ℕ) := by norm_num [Real.rpow_two]
    have hh := HC h n i (Finset.mem_range.mp hi)
    simp only [ep, he] at hh
    obtain ⟨ih, hI⟩ := trace_sq_moment (measurable_dyadicIncrement h n i) hh.1
    refine ⟨ih, hI.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)
  have hM (n : ℕ) : (∫ ω, S n ω ∂P) = m := by
    dsimp only [S, Q, m]
    rw [integral_finsetSum _ fun i hi => ((hQ n i hi).1.integrable one_le_two)]
    calc
      _ = ∑ i ∈ Finset.range (2 ^ n), ∫ ρ in (dyadicTime Λ n i : ℝ)..(dyadicTime Λ n (i + 1) : ℝ),
          ∑ k, ∑ l, Sig ρ k l l k :=
        Finset.sum_congr rfl fun i _ =>
          integral_trace_incr_mul h (dyadicTime_mono Λ n (Nat.le_succ i)) (dyadicTime_le Λ n (i + 1))
      _ = _ := by
        rw [integral_trace_density_additive h n le_rfl, dyadicTime_eq le_rfl]
        have hn : (0 : ℝ≥0) < ((2 ^ n : ℕ) : ℝ≥0) := by positivity
        rw [mul_comm, mul_div_cancel_right₀ _ hn.ne']
  have hS (n : ℕ) : MemLp (S n) 2 P := memLp_finsetSum _ fun i hi => (hQ n i hi).1
  have hVar (n : ℕ) : Var[S n; P] ≤ K * (Λ : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - 2 : ℝ)) ^ n := by
    let u : ℕ → Set.Iic Λ := fun i => ⟨dyadicTime Λ n i, dyadicTime_le Λ n i⟩
    have hu : Monotone u := fun _ _ hab => Subtype.mk_le_mk.mpr (dyadicTime_mono Λ n hab)
    have hind := h.indepIncrements.nat hu
    have hI : Set.Pairwise (↑(Finset.range (2 ^ n)) : Set ℕ) (fun i j => IndepFun (Q n i) (Q n j) P) :=
      fun _ _ _ _ hij => (hind.indepFun hij).comp trace_sq_measurable trace_sq_measurable
    have he := IndepFun.variance_sum (fun i hi => (hQ n i hi).1) hI
    have hse : (∑ i ∈ Finset.range (2 ^ n), Q n i) = S n := by
      funext ω
      rw [Finset.sum_apply]
    rw [hse] at he
    rw [he]
    calc
      _ ≤ ∑ _i ∈ Finset.range (2 ^ n), K * ((Λ : ℝ) / (2 : ℝ) ^ n) ^ 2 :=
        Finset.sum_le_sum fun i hi => by
          rw [variance_eq_sub (hQ n i hi).1]
          exact (sub_le_self _ (sq_nonneg _)).trans (hQ n i hi).2
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_left_comm ((2 : ℝ) ^ n), ← Real.rpow_two, normalized_sum_scale,
          Real.rpow_two, ← mul_assoc]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => (S n ω - m) ^ 2) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_integral_summable (fun n => ?_) (fun _ _ => sq_nonneg _) (fun n => ?_)
      (summable_dyadic_geometric (K * (Λ : ℝ) ^ 2) (r := 2) (by norm_num))
    · have hp := (hS n).sub (memLp_const m : MemLp (fun _ => m) 2 P)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofNat, Real.rpow_two]
        using hp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    · have hh := hVar n
      rw [variance_eq_integral (hS n).aemeasurable, hM n] at hh
      exact hh
  filter_upwards [hae] with ω hw
  have hh : Tendsto (fun n => ‖S n ω - m‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero] using hw.sqrt
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr hh

private theorem dyadic_pairs (Λ : ℝ≥0) (n : ℕ) :
    (uniformPartition Λ (2 ^ n)).zip (uniformPartition Λ (2 ^ n)).tail =
      (List.range (2 ^ n)).map fun i => (dyadicTime Λ n i, dyadicTime Λ n (i + 1)) := by
  rw [zip_tail_uniformPartition]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [dyadicTime_eq hi'.le, dyadicTime_eq (Nat.succ_le_of_lt hi')]
  push_cast
  rfl

private theorem list_range_toFinset_eq (n : ℕ) : (List.range n).toFinset = Finset.range n := by
  ext i
  simp only [List.mem_toFinset, List.mem_range, Finset.mem_range]

omit [MeasurableSpace Ω] in
private theorem det_dyadic (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ≥0) (n : ℕ) (ω : Ω) :
    det (eulerProd B (uniformPartition Λ (2 ^ n)) ω) =
      ∏ i ∈ Finset.range (2 ^ n), det (1 + dyadicIncrement B Λ n i ω) := by
  rw [det_eulerProd, dyadic_pairs, List.map_map]
  change ((List.range (2 ^ n)).map fun i => det (1 + dyadicIncrement B Λ n i ω)).prod = _
  rw [← List.prod_toFinset _ List.nodup_range, list_range_toFinset_eq]

omit [MeasurableSpace Ω] in
private theorem sum_log_det_dyadic (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ≥0) (n : ℕ) (ω : Ω) :
    (((uniformPartition Λ (2 ^ n)).zip (uniformPartition Λ (2 ^ n)).tail).map
      fun t => Real.log (det (1 + (B t.2 ω - B t.1 ω)))).sum =
      ∑ i ∈ Finset.range (2 ^ n), Real.log (det (1 + dyadicIncrement B Λ n i ω)) := by
  rw [dyadic_pairs, List.map_map]
  change ((List.range (2 ^ n)).map fun i => Real.log (det (1 + dyadicIncrement B Λ n i ω))).sum = _
  rw [← List.sum_toFinset _ List.nodup_range, list_range_toFinset_eq]

/-- For a traceless Gaussian driver, dyadic Euler determinants are eventually positive almost
surely, and the sum of step log determinants and the product log determinant converge to
minus one half of the integrated contracted covariance. -/
theorem IsEulerDriver.ae_log_det_eulerProd (h : IsEulerDriver P Λ C₀ B Sig)
    (htr : ∀ t ≤ Λ, ∀ᵐ ω ∂P, trace (B t ω) = 0) :
    ∀ᵐ ω ∂P, (∀ᶠ n : ℕ in atTop, 0 < det (eulerProd B (uniformPartition Λ (2 ^ n)) ω)) ∧
      Tendsto (fun n : ℕ => Real.log (det (eulerProd B (uniformPartition Λ (2 ^ n)) ω))) atTop
        (𝓝 (-(1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..(Λ : ℝ), ∑ k, ∑ l, Sig ρ k l l k)) ∧
      Tendsto (fun n : ℕ =>
        (((uniformPartition Λ (2 ^ n)).zip (uniformPartition Λ (2 ^ n)).tail).map
          fun t => Real.log (det (1 + (B t.2 ω - B t.1 ω)))).sum) atTop
        (𝓝 (-(1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..(Λ : ℝ), ∑ k, ∑ l, Sig ρ k l l k)) := by
  obtain ⟨ε, K, hε, _, H⟩ := log_det_one_add_cubic d
  have htrace : ∀ᵐ ω ∂P, ∀ n i, trace (B (dyadicTime Λ n i) ω) = 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => htr _ (dyadicTime_le Λ n i)
  filter_upwards [ae_cubic_bound h, ae_trace_quadratic_variation h, htrace] with ω hc hq ht
  let R := fun n => ∑ i ∈ Finset.range (2 ^ n), frobNorm (dyadicIncrement B Λ n i ω) ^ 3
  let Q := fun n => ∑ i ∈ Finset.range (2 ^ n), trace (dyadicIncrement B Λ n i ω * dyadicIncrement B Λ n i ω)
  let G := fun n => ∑ i ∈ Finset.range (2 ^ n), Real.log (det (1 + dyadicIncrement B Λ n i ω))
  let m := ∫ ρ in (0 : ℝ)..(Λ : ℝ), ∑ k, ∑ l, Sig ρ k l l k
  have hsm : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (2 ^ n), frobNorm (dyadicIncrement B Λ n i ω) < ε := by
    have hc' : Tendsto R atTop (𝓝 0) := hc
    filter_upwards [hc'.eventually (gt_mem_nhds (pow_pos hε 3))] with n hn i hi
    have hh : frobNorm (dyadicIncrement B Λ n i ω) ^ 3 ≤ R n :=
      Finset.single_le_sum (f := fun j => frobNorm (dyadicIncrement B Λ n j ω) ^ 3)
        (fun _ _ => pow_nonneg (frobNorm_nonneg _) 3) hi
    exact lt_of_not_ge fun hge => (not_lt_of_ge ((pow_le_pow_left₀ hε.le hge 3).trans hh)) hn
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < det (eulerProd B (uniformPartition Λ (2 ^ n)) ω) := by
    filter_upwards [hsm] with n hn
    rw [det_dyadic]
    exact Finset.prod_pos fun i hi => (H _ (hn i hi)).1
  have htend : Tendsto (fun n => G n + Q n / 2) atTop (𝓝 0) := by
    have hR : Tendsto R atTop (𝓝 0) := hc
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hR.const_mul K)
    filter_upwards [hsm] with n hn
    let a := fun i => Real.log (det (1 + dyadicIncrement B Λ n i ω)) +
      trace (dyadicIncrement B Λ n i ω * dyadicIncrement B Λ n i ω) / 2
    have he : G n + Q n / 2 = ∑ i ∈ Finset.range (2 ^ n), a i := by
      simp only [G, Q, a, Finset.sum_add_distrib, Finset.sum_div]
    rw [he, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hzero : trace (dyadicIncrement B Λ n i ω) = 0 := by
      simp only [dyadicIncrement, trace_sub, ht, sub_self]
    simpa only [a, hzero, sub_zero] using (H _ (hn i hi)).2
  have hG : Tendsto G atTop (𝓝 (-(1 / 2 : ℝ) * m)) := by
    have hQ : Tendsto Q atTop (𝓝 m) := hq
    have hh := htend.sub (hQ.div_const 2)
    convert hh using 1
    · funext n
      ring
    · congr 1
      ring
  refine ⟨hpos, hG.congr' ?_, ?_⟩
  · filter_upwards [hsm] with n hn
    rw [det_dyadic, Real.log_prod (fun i hi => (H _ (hn i hi)).1.ne')]
  · simpa only [sum_log_det_dyadic, m, G] using hG


end MatrixChaos
