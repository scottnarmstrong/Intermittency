module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Convergence in law is stable under deterministic rescaling

`sections/11-law.tex:77-79`: the third limit of Corollary 3.19(a) is `Ã_1` times the deterministic
factor `σ̄_n/(2σ̄_m)`, which converges. Here convergence in law is the test-function form and the
"expectations" are arbitrary monotone functionals (`lagExpect` is an iterated lower integral), so no
measurability of the variables is needed: the rescaled test is sandwiched between the suprema and
infima of `f (c ·)` over `c` near the limit.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

/-- If `a_N → Y` in law, tested through monotone functionals `E N`, and `c_N → c₀`, then
`c_N a_N → c₀ Y` in law. -/
theorem llcmix_tendsto_mul {S Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (E : ℕ → (S → ℝ≥0∞) → ℝ≥0∞) (hE : ∀ N, Monotone (E N)) (a : ℕ → S → ℝ) {Y : Ω → ℝ}
    (hY : AEMeasurable Y ν)
    (hlim : ∀ h : ℝ →ᵇ ℝ≥0,
      Tendsto (fun N ↦ E N fun s ↦ h (a N s)) atTop (𝓝 (∫⁻ x, h (Y x) ∂ν)))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (f : ℝ →ᵇ ℝ≥0) :
    Tendsto (fun N ↦ E N fun s ↦ f (c N * a N s)) atTop (𝓝 (∫⁻ x, f (c₀ * Y x) ∂ν)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ x, f x ≤ B :=
    ⟨nndist f 0, fun x ↦ BoundedContinuousFunction.NNReal.upper_bound f x⟩
  set I : ℕ → Set ℝ := fun k ↦ Icc (c₀ - 1 / (k + 1)) (c₀ + 1 / (k + 1)) with hI
  have hk0 : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ Nat.one_div_pos_of_nat
  have hc₀ : ∀ k, c₀ ∈ I k := fun k ↦
    ⟨sub_le_self _ (hk0 k).le, le_add_of_nonneg_right (hk0 k).le⟩
  have hbdd : ∀ k y, BddAbove ((fun t ↦ f (t * y)) '' I k) := fun k y ↦
    ⟨B, by rintro _ ⟨t, -, rfl⟩; exact hB _⟩
  have hbdd' : ∀ k y, BddBelow ((fun t ↦ f (t * y)) '' I k) := fun k y ↦ OrderBot.bddBelow _
  have hne : ∀ k y, ((fun t ↦ f (t * y)) '' I k).Nonempty := fun k y ↦ ⟨_, c₀, hc₀ k, rfl⟩
  have hjoint : Continuous ↿(fun y t : ℝ ↦ f (t * y)) :=
    f.continuous.comp (continuous_snd.mul continuous_fst)
  -- the upper and lower envelopes are test functions
  have mk : ∀ g : ℝ → ℝ≥0, Continuous g → (∀ x, g x ≤ B) → ∃ h : ℝ →ᵇ ℝ≥0, ⇑h = g := by
    intro g hg hgB
    refine ⟨BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ B fun x y ↦ ?_, rfl⟩
    have h : ∀ z, (g z : ℝ) ∈ Icc (0 : ℝ) B := fun z ↦
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hgB z)⟩
    have := Real.dist_le_of_mem_Icc (h x) (h y)
    rwa [sub_zero] at this
  have hup : ∀ k, ∃ h : ℝ →ᵇ ℝ≥0, ⇑h = fun y ↦ sSup ((fun t ↦ f (t * y)) '' I k) := fun k ↦
    mk _ (isCompact_Icc.continuous_sSup hjoint) fun y ↦
      csSup_le (hne k y) (by rintro _ ⟨t, -, rfl⟩; exact hB _)
  have hlo : ∀ k, ∃ h : ℝ →ᵇ ℝ≥0, ⇑h = fun y ↦ sInf ((fun t ↦ f (t * y)) '' I k) := fun k ↦
    mk _ (isCompact_Icc.continuous_sInf hjoint) fun y ↦
      (csInf_le (hbdd' k y) ⟨c₀, hc₀ k, rfl⟩).trans (hB _)
  choose F hF using hup
  choose G hG using hlo
  -- both envelopes converge to `f (c₀ y)`
  have hnear : ∀ y : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ I k, dist (f (t * y)) (f (c₀ * y)) < ε := by
    intro y ε hε
    have hct : Continuous fun t : ℝ ↦ f (t * y) :=
      f.continuous.comp (continuous_id.mul continuous_const)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hct.continuousAt ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with k hk t ht
    refine h ?_
    rw [Real.dist_eq]
    exact (abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_lt hk
  have hlimF : ∀ y, Tendsto (fun k ↦ F k y) atTop (𝓝 (f (c₀ * y))) := by
    intro y
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hnear y (ε / 2) (half_pos hε)] with k hk
    have h1 : f (c₀ * y) ≤ F k y := by
      rw [hF]
      exact le_csSup (hbdd k y) ⟨c₀, hc₀ k, rfl⟩
    have h2 : F k y ≤ f (c₀ * y) + (ε / 2).toNNReal := by
      rw [hF]
      refine csSup_le (hne k y) ?_
      rintro _ ⟨t, ht, rfl⟩
      have := (abs_lt.1 ((NNReal.dist_eq _ _).symm.trans_lt (hk t ht))).2
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le]
      dsimp only
      linarith
    rw [← NNReal.coe_le_coe] at h1 h2
    rw [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le] at h2
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith
  have hlimG : ∀ y, Tendsto (fun k ↦ G k y) atTop (𝓝 (f (c₀ * y))) := by
    intro y
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hnear y (ε / 2) (half_pos hε)] with k hk
    have h1 : G k y ≤ f (c₀ * y) := by
      rw [hG]
      exact csInf_le (hbdd' k y) ⟨c₀, hc₀ k, rfl⟩
    have h2 : f (c₀ * y) - (ε / 2).toNNReal ≤ G k y := by
      rw [hG]
      refine le_csInf (hne k y) ?_
      rintro _ ⟨t, ht, rfl⟩
      have := (abs_lt.1 ((NNReal.dist_eq _ _).symm.trans_lt (hk t ht))).1
      rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add,
        Real.coe_toNNReal _ (half_pos hε).le]
      dsimp only
      linarith
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (half_pos hε).le] at h2
    rw [← NNReal.coe_le_coe] at h1
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith
  have hint : ∀ H : ℕ → ℝ →ᵇ ℝ≥0, (∀ k y, H k y ≤ B) →
      (∀ y, Tendsto (fun k ↦ H k y) atTop (𝓝 (f (c₀ * y)))) →
      Tendsto (fun k ↦ ∫⁻ x, H k (Y x) ∂ν) atTop (𝓝 (∫⁻ x, f (c₀ * Y x) ∂ν)) := by
    intro H hHB hH
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ (B : ℝ≥0∞)) (fun k ↦ ?_)
      (fun k ↦ ae_of_all _ fun x ↦ ENNReal.coe_le_coe.2 (hHB _ _)) ?_
      (ae_of_all _ fun x ↦ ENNReal.tendsto_coe.2 (hH _))
    · exact (H k).continuous.measurable.coe_nnreal_ennreal.comp_aemeasurable hY
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hFI := hint F (fun k y ↦ by
    rw [hF]
    exact csSup_le (hne k y) (by rintro _ ⟨t, -, rfl⟩; exact hB _)) hlimF
  have hGI := hint G (fun k y ↦ by
    rw [hG]
    exact (csInf_le (hbdd' k y) ⟨c₀, hc₀ k, rfl⟩).trans (hB _)) hlimG
  have hmem : ∀ k, ∀ᶠ N in atTop, c N ∈ I k := fun k ↦
    hc.eventually (Icc_mem_nhds (sub_lt_self _ (hk0 k)) (lt_add_of_pos_right _ (hk0 k)))
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hGI.eventually_const_lt hb).exists
    filter_upwards [(hlim (G k)).eventually_const_lt hk, hmem k] with N hN hcN
    refine hN.trans_le (hE N fun s ↦ ENNReal.coe_le_coe.2 ?_)
    rw [hG]
    exact csInf_le (hbdd' k _) ⟨c N, hcN, rfl⟩
  · obtain ⟨k, hk⟩ := (hFI.eventually_lt_const hb).exists
    filter_upwards [(hlim (F k)).eventually_lt_const hk, hmem k] with N hN hcN
    refine (hE N fun s ↦ ENNReal.coe_le_coe.2 ?_).trans_lt hN
    rw [hF]
    exact le_csSup (hbdd k _) ⟨c N, hcN, rfl⟩

end LagrangianIntermittency.PathLaw
