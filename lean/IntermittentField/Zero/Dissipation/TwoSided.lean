module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin

/-! # The two-sided bound on an average of ratios between two box sums (09:10)

Abstract form of `dpair_two_sided`: if, for each `N`, the ratio `r_N(y)` of the cell `y` lies a.s.
between `∑_{p ∈ L_N} X_p(y) / |H_N|` and `∑_{p ∈ H_N} X_p(y) / |L_N|`, with `|H_N| ≤ (1 + κ) |L_N|`,
and the averages over the cells of the expectations of `X_p` are within `ε` of `Es`, then
`E ⨍ r_N` lies between `(Es - ε)/(1 + κ)` and `(1 + κ)(Es + ε)`.
-/

public section

open MeasureTheory Filter Topology AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]

theorem zdiss_two_sided [DecidableEq ι] {P : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (P N)]
    {I : ℕ → Set (Fin d → ℤ)} (hI : ∀ N, (I N).Finite) {L H : ℕ → Finset ι}
    {X : ℕ → ι → (Fin d → ℤ) → Ω → ℝ} {r : ℕ → (Fin d → ℤ) → Ω → ℝ} {κ Es ε : ℝ} (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hεE : ε ≤ Es) (hL : ∀ N, 0 < (L N).card) (hLH : ∀ N, L N ⊆ H N)
    (hcard : ∀ N, ((H N).card : ℝ) ≤ (1 + κ) * (L N).card) (hnn : ∀ N p y ω, 0 ≤ X N p y ω)
    (hbox : ∀ᶠ N in atTop, ∀ p ∈ H N, (∀ y ∈ I N, Integrable (X N p y) (P N)) ∧
      |cellAvg (I N) (fun y ↦ ∫ ω, X N p y.1 ω ∂P N) - Es| ≤ ε)
    (hr : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ y ∈ I N, (∑ p ∈ L N, X N p y ω) / (H N).card ≤ r N y ω ∧
      r N y ω ≤ (∑ p ∈ H N, X N p y ω) / (L N).card) :
    ∀ᶠ N in atTop, ENNReal.ofReal ((Es - ε) / (1 + κ)) ≤
        ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ r N y ω) ∂P N ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ r N y ω) ∂P N ≤
        ENNReal.ofReal ((1 + κ) * (Es + ε)) := by
  filter_upwards [hbox, hr] with N hbox hrN
  have hS := hI N
  set μ := P N with hμ
  set Lf := L N
  set Hf := H N
  have hval : ∀ s ⊆ Hf, ∀ c : ℝ, 0 < c →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ (∑ p ∈ s, X N p y.1 ω) / c) ∂μ =
      ENNReal.ofReal ((∑ p ∈ s, cellAvg (I N) fun y ↦ ∫ ω, X N p y.1 ω ∂μ) / c) := by
    intro s hs c hc
    have hint : ∀ y : I N, Integrable (fun ω ↦ (∑ p ∈ s, X N p y.1 ω) / c) μ := fun y ↦
      (integrable_finsetSum _ fun p hp ↦ (hbox p (hs hp)).1 y.1 y.2).div_const c
    rw [dpair_lintegral_cellAvg hS (fun y ω ↦ (∑ p ∈ s, X N p y.1 ω) / c) hint
      (fun y ω ↦ div_nonneg (Finset.sum_nonneg fun p _ ↦ hnn N p y.1 ω) hc.le)]
    congr 1
    have : ∀ y : I N, ∫ ω, (∑ p ∈ s, X N p y.1 ω) / c ∂μ =
        (∑ p ∈ s, ∫ ω, X N p y.1 ω ∂μ) / c := fun y ↦ by
      rw [integral_div, integral_finsetSum _ fun p hp ↦ (hbox p (hs hp)).1 y.1 y.2]
    simp_rw [this]
    exact dpair_cellAvg_finset_sum hS s (fun p y ↦ ∫ ω, X N p y.1 ω ∂μ) c
  have hbd : ∀ p ∈ Hf, |cellAvg (I N) (fun y ↦ ∫ ω, X N p y.1 ω ∂μ) - Es| ≤ ε :=
    fun p hp ↦ (hbox p hp).2
  have hLpos : (0 : ℝ) < Lf.card := by exact_mod_cast hL N
  have hHL : Lf.card ≤ Hf.card := Finset.card_le_card (hLH N)
  have hHpos : (0 : ℝ) < Hf.card := lt_of_lt_of_le hLpos (by exact_mod_cast hHL)
  have hκ' := hcard N
  have hsumL : (Lf.card : ℝ) * (Es - ε) ≤ ∑ p ∈ Lf, cellAvg (I N) fun y ↦ ∫ ω, X N p y.1 ω ∂μ := by
    calc (Lf.card : ℝ) * (Es - ε) = ∑ _p ∈ Lf, (Es - ε) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
        have := (abs_le.1 (hbd p (hLH N hp))).1
        linarith
  have hsumH : ∑ p ∈ Hf, cellAvg (I N) (fun y ↦ ∫ ω, X N p y.1 ω ∂μ) ≤ (Hf.card : ℝ) * (Es + ε) := by
    calc _ ≤ ∑ _p ∈ Hf, (Es + ε) := Finset.sum_le_sum fun p hp ↦ by
          have := (abs_le.1 (hbd p hp)).2
          linarith
      _ = _ := by simp; ring
  have hκ1 : 0 < 1 + κ := by linarith
  constructor
  · calc ENNReal.ofReal ((Es - ε) / (1 + κ)) ≤ ENNReal.ofReal
          ((∑ p ∈ Lf, cellAvg (I N) fun y ↦ ∫ ω, X N p y.1 ω ∂μ) / Hf.card) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff₀ hκ1 hHpos]
          have h1 : (Es - ε) * Hf.card ≤ (Es - ε) * ((1 + κ) * Lf.card) :=
            mul_le_mul_of_nonneg_left hκ' (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hsumL hκ1.le]
      _ = _ := (hval Lf (hLH N) _ hHpos).symm
      _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hrN] with ω h
          exact ENNReal.ofReal_le_ofReal (dpair_cellAvg_mono hS fun y ↦ (h y.1 y.2).1)
  · calc _ ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦
            (∑ p ∈ Hf, X N p y.1 ω) / Lf.card) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hrN] with ω h
          exact ENNReal.ofReal_le_ofReal (dpair_cellAvg_mono hS fun y ↦ (h y.1 y.2).2)
      _ = ENNReal.ofReal ((∑ p ∈ Hf, cellAvg (I N) fun y ↦ ∫ ω, X N p y.1 ω ∂μ) / Lf.card) :=
          hval Hf subset_rfl _ hLpos
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hLpos]
          nlinarith [mul_le_mul_of_nonneg_left hκ' (by linarith : (0 : ℝ) ≤ Es + ε)]

/-- **The limit from the two-sided bounds** (09:10): letting `N₀ → ∞` and `ε → 0`. -/
theorem zdiss_tendsto_of_two_sided {a : ℕ → ℝ≥0∞} {Es C : ℝ} (hEs0 : 0 < Es)
    (h : ∀ j : ℕ, 2 ≤ j → C ≤ (3 : ℝ) ^ j → ∀ ε : ℝ, 0 < ε → ε ≤ Es → ∀ᶠ N in atTop,
      ENNReal.ofReal ((Es - ε) / (1 + C / (3 : ℝ) ^ j)) ≤ a N ∧
        a N ≤ ENNReal.ofReal ((1 + C / (3 : ℝ) ^ j) * (Es + ε))) :
    Tendsto a atTop (𝓝 (ENNReal.ofReal Es)) := by
  have hκ : Tendsto (fun j : ℕ ↦ C / (3 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hε : Tendsto (fun j : ℕ ↦ Es / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun j : ℕ ↦ (Es - Es / ((j : ℝ) + 1)) / (1 + C / (3 : ℝ) ^ j)) atTop
      (𝓝 Es) := by
    have := ((tendsto_const_nhds (x := Es)).sub hε).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hκ) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [sub_zero, add_zero, div_one] at this
    exact this
  have hh : Tendsto (fun j : ℕ ↦ (1 + C / (3 : ℝ) ^ j) * (Es + Es / ((j : ℝ) + 1))) atTop
      (𝓝 Es) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hκ).mul ((tendsto_const_nhds (x := Es)).add hε)
    simpa using this
  have hCj : ∀ᶠ j : ℕ in atTop, C ≤ (3 : ℝ) ^ j := by
    filter_upwards [hκ.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
    have h3 : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    exact (div_le_one h3).1 hj
  have hε0 : ∀ j : ℕ, 0 < Es / ((j : ℝ) + 1) := fun j ↦ by positivity
  have hεE : ∀ j : ℕ, Es / ((j : ℝ) + 1) ≤ Es := fun j ↦ by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine tendsto_order.2 ⟨fun a' ha ↦ ?_, fun a' ha ↦ ?_⟩
  · obtain ⟨r, -, har, hrE⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    have hr : r < Es := (ENNReal.ofReal_lt_ofReal_iff hEs0).1 hrE
    obtain ⟨j, hj1, hj2, hj3⟩ := ((eventually_ge_atTop 2).and
      (hCj.and (hg.eventually (lt_mem_nhds hr)))).exists
    filter_upwards [h j hj1 hj2 _ (hε0 j) (hεE j)] with N hN
    exact har.trans_le ((ENNReal.ofReal_le_ofReal hj3.le).trans hN.1)
  · obtain ⟨r, -, hEr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    have hr : Es < r := ((ENNReal.ofReal_lt_ofReal_iff').1 hEr).1
    obtain ⟨j, hj1, hj2, hj3⟩ := ((eventually_ge_atTop 2).and
      (hCj.and (hh.eventually (gt_mem_nhds hr)))).exists
    filter_upwards [h j hj1 hj2 _ (hε0 j) (hεE j)] with N hN
    exact (hN.2.trans (ENNReal.ofReal_le_ofReal hj3.le)).trans_lt hra

end IntermittentField
