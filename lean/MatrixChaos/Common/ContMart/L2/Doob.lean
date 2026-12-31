module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.PartialSups
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Doob's `L²` inequality for continuous martingales on `ℝ≥0`

The discrete inequality follows from the pathwise bound
`max_{k ≤ n} x_k² ≤ 4 x_n² - 4 ∑_{i < n} (max_{k ≤ i} x_k) (x_{i+1} - x_i)`, and the continuous one
from dyadic skeletons of `[0, T]`. -/

public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace MatrixChaos.ContMart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

omit [IsFiniteMeasure P] in
/-- A martingale which is square integrable at time `t` is square integrable at earlier times. -/
theorem memLp_two_of_martingale (hM : Martingale M 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : MemLp (M t) 2 P) : MemLp (M s) 2 P :=
  (ht.condExp one_le_two).ae_eq (hM.condExp_ae_eq hst)

/-- Against a square integrable `𝓕 s`-measurable weight, a martingale can be moved from time `t`
to time `s ≤ t`. -/
theorem integral_mul_eq_of_martingale (hM : Martingale M 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : MemLp (M t) 2 P) {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 s] g) (hg2 : MemLp g 2 P) :
    ∫ ω, g ω * M t ω ∂P = ∫ ω, g ω * M s ω ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hg (hg2.integrable_mul ht)
    (ht.integrable one_le_two)
  calc ∫ ω, g ω * M t ω ∂P = ∫ ω, (P[g * M t | 𝓕 s]) ω ∂P := (integral_condExp (𝓕.le s)).symm
    _ = ∫ ω, g ω * M s ω ∂P := integral_congr_ae <| by
      filter_upwards [h, hM.condExp_ae_eq hst] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]

/-- Pathwise form of Doob's `L²` inequality. -/
private theorem partialSups_sq_le (x : ℕ → ℝ) (n : ℕ) :
    partialSups x n ^ 2 ≤
      4 * x n ^ 2 - 4 * ∑ i ∈ range n, partialSups x i * (x (i + 1) - x i) := by
  have key : 4 * ∑ i ∈ range n, partialSups x i * (x (i + 1) - x i) ≤
      4 * x n * partialSups x n - 2 * partialSups x n ^ 2 := by
    induction n with
    | zero =>
      simp only [range_zero, sum_empty, mul_zero, partialSups_zero]
      nlinarith [sq_nonneg (x 0)]
    | succ n ih =>
      rw [sum_range_succ, partialSups_add_one]
      rcases le_total (x (n + 1)) (partialSups x n) with h | h
      · rw [sup_eq_left.2 h]
        linear_combination ih
      · rw [sup_eq_right.2 h]
        nlinarith [sq_nonneg (x (n + 1) - partialSups x n)]
  nlinarith [sq_nonneg (2 * x n - partialSups x n)]

/-- Doob's `L²` inequality along an increasing sequence of times. -/
private theorem lintegral_iSup_sq_le_of_monotone (hM : Martingale M 𝓕 P) {τ : ℕ → ℝ≥0}
    (hτ : Monotone τ) (N : ℕ) (hN : MemLp (M (τ N)) 2 P) :
    ∫⁻ ω, ⨆ k ∈ Iic N, ‖M (τ k) ω‖ₑ ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖M (τ N) ω‖ₑ ^ 2 ∂P := by
  let x (ω : Ω) (k : ℕ) : ℝ := |M (τ k) ω|
  let m (n : ℕ) (ω : Ω) : ℝ := partialSups (x ω) n
  have hle {k n : ℕ} (h : k ≤ n) (ω : Ω) : x ω k ≤ m n ω := le_partialSups_of_le (x ω) h
  have hm0 (n : ℕ) (ω : Ω) : 0 ≤ m n ω := (abs_nonneg _).trans (hle n.zero_le ω)
  have hM2 {k : ℕ} (hk : k ≤ N) : MemLp (M (τ k)) 2 P := memLp_two_of_martingale hM (hτ hk) hN
  have hx2 {k : ℕ} (hk : k ≤ N) : MemLp (fun ω => x ω k) 2 P := (hM2 hk).abs
  have hmm : ∀ n, Measurable[𝓕 (τ n)] (m n) := by
    have hxm (n : ℕ) : Measurable[𝓕 (τ n)] fun ω => x ω n :=
      (hM.stronglyMeasurable (τ n)).norm.measurable
    intro n
    induction n with
    | zero => simpa only [m, partialSups_zero] using hxm 0
    | succ n ih =>
      have : m (n + 1) = fun ω => m n ω ⊔ x ω (n + 1) :=
        funext fun ω => partialSups_add_one (x ω) n
      rw [this]
      exact (ih.mono (𝓕.mono (hτ n.le_succ)) le_rfl).sup (hxm (n + 1))
  have hm2 : ∀ n ≤ N, MemLp (m n) 2 P := by
    intro n
    induction n with
    | zero => intro h; simpa only [m, partialSups_zero] using hx2 h
    | succ n ih =>
      intro h
      have : m (n + 1) = (m n) ⊔ fun ω => x ω (n + 1) :=
        funext fun ω => partialSups_add_one (x ω) n
      rw [this]
      exact (ih (n.le_succ.trans h)).sup (hx2 h)
  have hprod {i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) : Integrable (fun ω => m i ω * x ω k) P :=
    (hm2 i hi).integrable_mul (hx2 hk)
  have hinc {i : ℕ} (hi : i < N) :
      Integrable (fun ω => m i ω * (x ω (i + 1) - x ω i)) P ∧
        0 ≤ ∫ ω, m i ω * (x ω (i + 1) - x ω i) ∂P := by
    have h1 := hprod hi.le (Nat.succ_le_of_lt hi)
    have h0 := hprod hi.le hi.le
    simp only [mul_sub]
    refine ⟨h1.sub h0, ?_⟩
    rw [integral_sub h1 h0, sub_nonneg]
    let g (ω : Ω) : ℝ := if 0 ≤ M (τ i) ω then m i ω else -m i ω
    have hg : StronglyMeasurable[𝓕 (τ i)] g :=
      StronglyMeasurable.ite
        (measurableSet_le measurable_const (hM.stronglyMeasurable (τ i)).measurable)
        (hmm i).stronglyMeasurable (hmm i).stronglyMeasurable.neg
    have hgm (ω : Ω) : |g ω| = m i ω := by
      simp only [g]
      split <;> simp [abs_of_nonneg (hm0 i ω)]
    have hg2 : MemLp g 2 P :=
      (hm2 i hi.le).of_le (hg.mono (𝓕.le _)).aestronglyMeasurable <| .of_forall fun ω => by
        simp only [Real.norm_eq_abs, hgm, abs_of_nonneg (hm0 i ω), le_refl]
    have heq (ω : Ω) : m i ω * x ω i = g ω * M (τ i) ω := by
      simp only [g, x]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.1 h), neg_mul, mul_neg]
    calc ∫ ω, m i ω * x ω i ∂P = ∫ ω, g ω * M (τ i) ω ∂P := integral_congr_ae (.of_forall heq)
      _ = ∫ ω, g ω * M (τ (i + 1)) ω ∂P :=
        (integral_mul_eq_of_martingale hM (hτ i.le_succ) (hM2 (Nat.succ_le_of_lt hi)) hg hg2).symm
      _ ≤ ∫ ω, m i ω * x ω (i + 1) ∂P :=
        integral_mono (hg2.integrable_mul (hM2 (Nat.succ_le_of_lt hi))) h1 fun ω =>
          (le_abs_self _).trans_eq (by rw [abs_mul, hgm])
  have hmN : Integrable (fun ω => m N ω ^ 2) P := (hm2 N le_rfl).integrable_sq
  have hxN : Integrable (fun ω => x ω N ^ 2) P := (hx2 le_rfl).integrable_sq
  have hsum : Integrable (fun ω => ∑ i ∈ range N, m i ω * (x ω (i + 1) - x ω i)) P :=
    integrable_finsetSum _ fun i hi => (hinc (mem_range.1 hi)).1
  have hint : ∫ ω, m N ω ^ 2 ∂P ≤ 4 * ∫ ω, M (τ N) ω ^ 2 ∂P := by
    have h := integral_mono (μ := P) hmN ((hxN.const_mul 4).sub (hsum.const_mul 4)) fun ω =>
      partialSups_sq_le (x ω) N
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hxN.const_mul 4) (hsum.const_mul 4), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i hi => (hinc (mem_range.1 hi)).1] at h
    have : 0 ≤ ∑ i ∈ range N, ∫ ω, m i ω * (x ω (i + 1) - x ω i) ∂P :=
      sum_nonneg fun i hi => (hinc (mem_range.1 hi)).2
    simp only [x, sq_abs] at h this ⊢
    linarith
  have he (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
  calc ∫⁻ ω, ⨆ k ∈ Iic N, ‖M (τ k) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal (m N ω ^ 2) ∂P := by
        refine lintegral_mono fun ω => iSup₂_le fun k hk => ?_
        rw [he, ← sq_abs]
        exact ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (abs_nonneg _) (hle (mem_Iic.1 hk) ω) 2)
    _ = ENNReal.ofReal (∫ ω, m N ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hmN (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * ∫ ω, M (τ N) ω ^ 2 ∂P) := ENNReal.ofReal_le_ofReal hint
    _ = 4 * ∫⁻ ω, ‖M (τ N) ω‖ₑ ^ 2 ∂P := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ofReal_integral_eq_lintegral_ofReal hN.integrable_sq (.of_forall fun _ => sq_nonneg _)]
        simp only [he]

/-- **Doob's `L²` inequality** for an a.s. continuous martingale on `ℝ≥0`. -/
theorem lintegral_iSup_sq_le_of_martingale (hM : Martingale M 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) (T : ℝ≥0) (hT : MemLp (M T) 2 P) :
    ∫⁻ ω, ⨆ t ≤ T, ‖M t ω‖ₑ ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := by
  -- the dyadic skeletons of `[0, T]`
  let τ (n k : ℕ) : ℝ≥0 := T * (min k (2 ^ n) : ℕ) / 2 ^ n
  let F (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ k ∈ Iic (2 ^ n), ‖M (τ n k) ω‖ₑ ^ 2
  have hτ (n : ℕ) : Monotone (τ n) := fun a b hab => by
    simp only [τ]
    gcongr
  have hτT (n : ℕ) : τ n (2 ^ n) = T := by
    simp [τ]
  have hFm (n : ℕ) : Measurable (F n) :=
    .iSup fun k => .iSup fun _ =>
      ((hM.stronglyMeasurable (τ n k)).mono (𝓕.le _)).enorm.pow_const 2
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun n ω => iSup₂_le fun k hk => ?_
    rw [mem_Iic] at hk
    have h2 : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
    have heq : τ (n + 1) (2 * k) = τ n k := by
      simp only [τ]
      rw [min_eq_left h2, min_eq_left hk, Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_left_comm]
      exact mul_div_mul_left _ _ two_ne_zero
    rw [← heq]
    exact le_iSup₂ (f := fun j (_ : j ∈ Iic (2 ^ (n + 1))) => ‖M (τ (n + 1) j) ω‖ₑ ^ 2)
      (2 * k) (mem_Iic.2 h2)
  have hFle (n : ℕ) : ∫⁻ ω, F n ω ∂P ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := by
    have := lintegral_iSup_sq_le_of_monotone (P := P) hM (hτ n) (2 ^ n) (by rwa [hτT])
    rwa [hτT] at this
  have hae : ∀ᵐ ω ∂P, (⨆ t ≤ T, ‖M t ω‖ₑ ^ 2) ≤ ⨆ n, F n ω := by
    filter_upwards [hc] with ω hω
    refine iSup₂_le fun t ht => ?_
    let a : ℝ := t / T
    let k (n : ℕ) : ℕ := ⌊a * 2 ^ n⌋₊
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (NNReal.coe_le_coe.2 ht) T.2
    have hk (n : ℕ) : k n ≤ 2 ^ n := by
      refine Nat.floor_le_of_le ?_
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_left (by positivity) ha1
    have hlim : Tendsto (fun n => τ n (k n)) atTop (𝓝 t) := by
      have ht' : (T : ℝ) * a = t := by
        rcases eq_or_ne T 0 with h0 | h0
        · have : t = 0 := le_antisymm (h0 ▸ ht) zero_le
          simp [this, a]
        · exact mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 h0)
      have h := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := a) (by positivity)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul (T : ℝ)
      rw [ht'] at h
      refine NNReal.tendsto_coe.1 (h.congr fun n => ?_)
      simp only [τ, Function.comp_apply, min_eq_left (hk n), NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, k, mul_div_assoc]
    have h := ((ENNReal.continuous_pow 2).tendsto _).comp
      (((hω.tendsto t).comp hlim).enorm)
    refine le_of_tendsto' h fun n => le_iSup_of_le n ?_
    exact le_iSup₂ (f := fun j (_ : j ∈ Iic (2 ^ n)) => ‖M (τ n j) ω‖ₑ ^ 2)
      (k n) (mem_Iic.2 (hk n))
  calc ∫⁻ ω, ⨆ t ≤ T, ‖M t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ⨆ n, F n ω ∂P := lintegral_mono_ae hae
    _ = ⨆ n, ∫⁻ ω, F n ω ∂P := lintegral_iSup hFm hFmono
    _ ≤ 4 * ∫⁻ ω, ‖M T ω‖ₑ ^ 2 ∂P := iSup_le hFle

end MatrixChaos.ContMart
