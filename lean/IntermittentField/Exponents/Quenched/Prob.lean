module

public import IntermittentField.Exponents.Quenched.Interp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Defs.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Probability.BorelCantelli

/-!
# Probability tools: Markov and Borel–Cantelli (08:284), a.s. convergence along a subsequence and closed conditions in the limit (08:297).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 1: Markov's inequality and the Borel–Cantelli lemma (08:284) -/
open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Markov and Borel–Cantelli: `E X_N ≤ 3^{N(a+ε/2)}` eventually gives `X_N ≤ 3^{N(a+ε)}` eventually, a.s. -/
theorem quenched_ae_eventually_le (μ : Measure Ω) {X : ℕ → Ω → ℝ} (hX : ∀ᶠ N : ℕ in atTop, AEMeasurable (X N) μ)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmean : ∀ᶠ N : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (X N ω) ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (a + ε / 2)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, X N ω ≤ (3 : ℝ) ^ ((N : ℝ) * (a + ε)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hmean.and hX)
  set r : ℝ := (3 : ℝ) ^ (-(ε / 2)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let s : ℕ → Set Ω := fun N ↦ {ω | N₀ ≤ N ∧ (3 : ℝ) ^ ((N : ℝ) * (a + ε)) < X N ω}
  have hbound : ∀ N, μ (s N) ≤ if N₀ ≤ N then ENNReal.ofReal (r ^ N) else 0 := by
    intro N
    by_cases hN : N₀ ≤ N
    · simp only [hN, ↓reduceIte]
      set t : ℝ := (3 : ℝ) ^ ((N : ℝ) * (a + ε)) with ht
      have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
      have hsub : s N ⊆ {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (X N ω)} := fun ω hω ↦
        ENNReal.ofReal_le_ofReal hω.2.le
      calc μ (s N) ≤ μ {ω | ENNReal.ofReal t ≤ ENNReal.ofReal (X N ω)} := measure_mono hsub
        _ ≤ (∫⁻ ω, ENNReal.ofReal (X N ω) ∂μ) / ENNReal.ofReal t :=
            meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable (hN₀ N hN).2)
              (by simpa using ht0) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (a + ε / 2))) / ENNReal.ofReal t :=
            ENNReal.div_le_div_right (hN₀ N hN).1 _
        _ = ENNReal.ofReal (r ^ N) := by
            rw [← ENNReal.ofReal_div_of_pos ht0]
            congr 1
            rw [hr, ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num)]
            congr 1
            ring
    · simp only [hN, ↓reduceIte]
      have : s N = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hN hω.1
      simp [this]
  have hsum : ∑' N, μ (s N) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' N : ℕ, ENNReal.ofReal (r ^ N)) ?_ (ENNReal.tsum_le_tsum fun N ↦
      (hbound N).trans (by split_ifs <;> simp))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) (summable_geometric_of_lt_one hr0.le hr1)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N hN hN'
  by_contra h
  exact hN ⟨hN', not_le.1 h⟩

end

section
/-! ### Quenched exponents, Step 2: almost sure convergence along a subsequence (08:297) -/
open MeasureTheory Filter Topology
open scoped ENNReal

theorem quenched_seq_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) {e : ℕ → ι → Ω → ℝ} (hnn : ∀ k y ω, 0 ≤ e k y ω) (hmeas : ∀ k y, Measurable (e k y))
    (hL1 : ∀ y ∈ s, Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (e k y ω) ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ y ∈ s, Tendsto (fun i ↦ e (ns i) y ω) atTop (𝓝 0) := by
  set f : ℕ → Ω → ℝ := fun k ω ↦ ∑ y ∈ s, e k y ω with hf
  have hf0 : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ Finset.sum_nonneg fun y _ ↦ hnn k y ω
  have hL : Tendsto (fun k ↦ eLpNorm (f k - fun _ ↦ (0 : ℝ)) 1 P) atTop (𝓝 0) := by
    have h1 : ∀ k, eLpNorm (f k - fun _ ↦ (0 : ℝ)) 1 P = ∑ y ∈ s, ∫⁻ ω, ENNReal.ofReal (e k y ω) ∂P := fun k ↦ by
      rw [eLpNorm_one_eq_lintegral_enorm ((Finset.measurable_sum _ fun y _ ↦ hmeas k y).sub measurable_const).aestronglyMeasurable]
      rw [← lintegral_finsetSum _ fun y _ ↦ (hmeas k y).ennreal_ofReal]
      refine lintegral_congr fun ω ↦ ?_
      simp only [Pi.sub_apply, sub_zero]
      rw [Real.enorm_eq_ofReal (hf0 k ω), hf]
      exact ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn k y ω
    simp_rw [h1]
    simpa using tendsto_finsetSum s hL1
  have hmeasure : TendstoInMeasure P f atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hL
  obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨ns, hns, hae.mono fun ω hω y hy ↦ ?_⟩
  refine squeeze_zero (fun i ↦ hnn _ y ω) (fun i ↦ ?_) hω
  exact Finset.single_le_sum (f := fun y ↦ e (ns i) y ω) (fun y _ ↦ hnn _ y ω) hy

end

section
/-! ### Quenched exponents, Step 2: a closed condition passes to the limit (08:297) -/
open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]

theorem quenched_closed_limit (μ : Measure Ω) {F : Set E} (hF : IsClosed F) {X : ℕ → Ω → E}
    {X' : Ω → E} (hconv : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (X' ω))) {δ : ℝ≥0∞}
    (hδ : ∀ᶠ k : ℕ in atTop, μ {ω | X k ω ∉ F} ≤ δ) : μ {ω | X' ω ∉ F} ≤ δ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hδ
  let s : ℕ → Set Ω := fun n ↦ ⋂ k ≥ n + n₀, {ω | X k ω ∉ F}
  have hmono : Monotone s := fun m n hmn ↦ Set.iInter₂_mono' fun k hk ↦
    ⟨k, by omega, subset_rfl⟩
  have hsub : {ω | X' ω ∉ F} ≤ᵐ[μ] ⋃ n, s n := by
    filter_upwards [hconv] with ω hω hX
    have : ∀ᶠ k in atTop, X k ω ∈ Fᶜ := hω (hF.isOpen_compl.mem_nhds hX)
    obtain ⟨n, hn⟩ := eventually_atTop.1 this
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 fun k hk ↦ hn k (by omega)⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n ↦ (measure_mono (Set.iInter₂_subset (n + n₀) (by omega))).trans
    (hn₀ _ (by omega))

end

section
/-! ### Quenched exponents, Step 1: a bound from the exponent (08:284) -/
open Filter Topology
open scoped ENNReal

/-- If `k ↦ (k+2)⁻¹ log₃ T_k` tends to `a > 0`, then `T_k ≤ 3^{(k+2)(a+ε/4)}` for large `k`. -/
theorem quenched_le_exp_of_logb {T : ℕ → ℝ≥0∞} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (T k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) :
    ∀ᶠ k : ℕ in atTop, T k ≤ ENNReal.ofReal ((3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4))) := by
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : a / 2 < a)),
    hlim.eventually (gt_mem_nhds (by linarith : a < a + ε / 4))] with k hk1 hk2
  have hk0 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog : 0 < Real.logb 3 (T k).toReal := by
    have := (lt_div_iff₀ hk0).1 (lt_trans (by linarith : 0 < a / 2) hk1)
    linarith
  have hpos : 0 < (T k).toReal := by
    rcases (T k).toReal_nonneg.eq_or_lt with h | h
    · rw [← h] at hlog; simp at hlog
    · exact h
  have hfin : T k ≠ ⊤ := fun h ↦ by rw [h] at hpos; simp at hpos
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.logb_le_iff_le_rpow (by norm_num) hpos]
  have := (div_lt_iff₀ hk0).1 hk2
  linarith

end

section
/-! ### Quenched exponents, Step 1: all orders at once (08:284-285) -/
open MeasureTheory Filter AnomalousScaling

/-- If for every order `r ∈ [a,b]` the cell averages of `x^{r/c}` are a.s. eventually `≤ 3^{N(ξ r+ε)}`, then
a.s. this holds for all orders at once (interpolation from a countable dense set of orders). -/
theorem quenched_interp_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} {S : ℕ → Set (Fin d → ℤ)}
    (hS : ∀ N, (S N).Finite) {x : Ω → (N : ℕ) → S N → ℝ} (hx : ∀ᵐ ω ∂μ, ∀ N y, 0 ≤ x ω N y)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) {ξ : ℝ → ℝ} (hξ : ConvexOn ℝ (Set.Icc a b) ξ)
    (hξ0 : ∀ p ∈ Set.Icc a b, 0 ≤ ξ p)
    (H : ∀ r ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      cellAvg (S N) (fun y ↦ x ω N y ^ (r / c)) ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ r + ε))) :
    ∀ᵐ ω ∂μ, ∀ p ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (S N) (fun y ↦ x ω N y ^ (p / c)) ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ p + ε)) := by
  set R : Set ℝ := insert b (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc a b) with hR
  have hRc : R.Countable := ((Set.countable_range _).mono Set.inter_subset_left).insert b
  have hRsub : R ⊆ Set.Icc a b := by
    rintro r (rfl | ⟨-, hr⟩)
    exacts [⟨hab, le_rfl⟩, hr]
  have hae : ∀ᵐ ω ∂μ, ∀ r ∈ R, ∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
      cellAvg (S N) (fun y ↦ x ω N y ^ (r / c)) ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ r + 1 / ((m : ℝ) + 1))) := by
    rw [ae_ball_iff hRc]
    intro r hr
    rw [ae_all_iff]
    exact fun m ↦ H r (hRsub hr) _ (by positivity)
  filter_upwards [hae, hx] with ω hω hx0
  exact quenched_interp (a := a) (b := b) (ξ := ξ) (R := R)
    (f := fun N r ↦ cellAvg (S N) (fun y ↦ x ω N y ^ (r / c))) ha
    (fun N r _ ↦ div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (hx0 N y) _) (Nat.cast_nonneg _))
    (fun N p hp r _ hpr ↦ by
      have := quenched_cellAvg_rpow_le (hS N) (fun y ↦ hx0 N y) (div_pos (ha.trans_le hp.1) hc)
        (div_le_div_of_nonneg_right hpr hc.le)
      rwa [show p / c / (r / c) = p / r by field_simp] at this)
    hξ hξ0 (Set.mem_insert _ _) hRsub
    (fun p hp hpb δ hδ ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : p < p + δ) hpb)
      exact ⟨(q : ℝ), Or.inr ⟨⟨q, rfl⟩, by linarith, (hq2.trans_le (min_le_right _ _)).le⟩, hq1,
        hq2.trans_le (min_le_left _ _)⟩)
    (fun r hr ε hε ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [hω r hr m] with N hN
      refine hN.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith)

end

end IntermittentField
