module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Uniform integrability gives convergence of moments

`sections/11-law.tex:81`: the `p`th powers are eventually bounded in `L^2`, "hence uniformly
integrable, and their expectations converge". Convergence in law is in the test-function form (lower
integrals of `ℝ →ᵇ ℝ≥0`), and the moments are lower integrals.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

/-- Truncation: `a ≤ min a K + K^{1−r} a^r` for `r > 1`. -/
private theorem le_min_add (a : ℝ≥0∞) {K : ℝ≥0∞} (hK : K ≠ ∞) {r : ℝ} (hr : 1 < r) :
    a ≤ min a K + K ^ (1 - r) * a ^ r := by
  rcases le_or_gt a K with h | h
  · rw [min_eq_left h]
    exact le_self_add
  refine le_add_left ?_
  rcases eq_or_ne a ∞ with rfl | ha
  · have h0 : K ^ (1 - r) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact hK h
    rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top h0]
  have ha0 : a ≠ 0 := (zero_le.trans_lt h).ne'
  calc a = a ^ (1 - r) * a ^ r := by
        rw [← ENNReal.rpow_add _ _ ha0 ha, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ K ^ (1 - r) * a ^ r := by
        gcongr ?_ * _
        rw [← neg_sub, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h.le (by linarith))

/-- If `X_N → Y` in law (test-function form) and `|X_N|^q` is eventually bounded in `L^1` for some
`q > p > 0`, then `𝔼|X_N|^p → 𝔼|Y|^p` (and nothing is assumed on the moments of `Y`). -/
theorem llmix_tendsto_lintegral_rpow {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} {ν : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}
    (hX : ∀ N, AEMeasurable (X N) (μ N)) (hY : AEMeasurable Y ν)
    (hlim : ∀ f : ℝ →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (X N ω) ∂μ N) atTop (𝓝 (∫⁻ x, f (Y x) ∂ν)))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ᶠ N in atTop, ∫⁻ ω, ENNReal.ofReal |X N ω| ^ q ∂μ N ≤ C) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal |X N ω| ^ p ∂μ N) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal |Y x| ^ p ∂ν)) := by
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |x| ^ p with hg
  have hgc : Continuous g := ENNReal.continuous_rpow_const.comp
    (ENNReal.continuous_ofReal.comp continuous_abs)
  -- the truncations are test functions
  have htr : ∀ K : ℕ, Tendsto (fun N ↦ ∫⁻ ω, min (g (X N ω)) K ∂μ N) atTop
      (𝓝 (∫⁻ x, min (g (Y x)) K ∂ν)) := by
    intro K
    have hfin : ∀ x, min (g x) K ≠ ∞ := fun x ↦
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) (min_le_right _ _)
    have hcont : Continuous fun x ↦ (min (g x) K).toNNReal :=
      ENNReal.continuousOn_toNNReal.comp_continuous (hgc.min continuous_const) hfin
    let f : ℝ →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ K fun x y ↦ by
      have h : ∀ z, ((min (g z) K).toNNReal : ℝ) ∈ Set.Icc (0 : ℝ) K := fun z ↦
        ⟨NNReal.coe_nonneg _, by
          have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top K) (min_le_right (g z) K)
          exact_mod_cast this⟩
      have := Real.dist_le_of_mem_Icc (h x) (h y)
      rwa [sub_zero] at this
    have hf : ∀ x, (f x : ℝ≥0∞) = min (g x) K := fun x ↦ ENNReal.coe_toNNReal (hfin x)
    simpa only [hf] using hlim f
  have hsup : ⨆ K : ℕ, ∫⁻ x, min (g (Y x)) K ∂ν = ∫⁻ x, g (Y x) ∂ν := by
    have hm : ∀ K : ℕ, AEMeasurable (fun x ↦ min (g (Y x)) (K : ℝ≥0∞)) ν := fun K ↦
      (hgc.measurable.comp_aemeasurable hY).min aemeasurable_const
    rw [← lintegral_iSup' hm
      (Filter.Eventually.of_forall fun _ _ _ h ↦ min_le_min_left _ (Nat.cast_le.2 h))]
    refine lintegral_congr fun x ↦ ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  -- the tails are uniformly small
  have hr : 1 < q / p := (one_lt_div hp).2 hpq
  have htail : Tendsto (fun K : ℕ ↦ (K : ℝ≥0∞) ^ (1 - q / p) * C) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_rpow_at_top (sub_pos.2 hr)).comp ENNReal.tendsto_nat_nhds_top
    have h' := ENNReal.Tendsto.mul_const h.inv (Or.inr hC)
    simp only [ENNReal.inv_top, zero_mul] at h'
    refine h'.congr fun K ↦ ?_
    rw [Function.comp_apply, ← ENNReal.rpow_neg, neg_sub]
  have hupper : ∀ K : ℕ, 0 < K → ∀ᶠ N in atTop,
      ∫⁻ ω, g (X N ω) ∂μ N ≤ ∫⁻ ω, min (g (X N ω)) K ∂μ N + (K : ℝ≥0∞) ^ (1 - q / p) * C := by
    intro K hK
    filter_upwards [hbound] with N hN
    have hK' : (K : ℝ≥0∞) ^ (1 - q / p) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top K)
    refine (lintegral_mono fun ω ↦
      le_min_add (g (X N ω)) (ENNReal.natCast_ne_top K) hr).trans ?_
    have hm : AEMeasurable (fun ω ↦ min (g (X N ω)) (K : ℝ≥0∞)) (μ N) :=
      (hgc.measurable.comp_aemeasurable (hX N)).min aemeasurable_const
    rw [lintegral_add_left' hm, lintegral_const_mul' _ _ hK']
    gcongr
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) hN
    rw [hg, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [← hsup]
    refine iSup_le fun K ↦ ?_
    rw [← (htr K).liminf_eq]
    exact liminf_le_liminf (Filter.Eventually.of_forall fun N ↦ lintegral_mono fun ω ↦ min_le_left _ _)
  · refine ge_of_tendsto (x := atTop) (f := fun K : ℕ ↦
      ∫⁻ x, g (Y x) ∂ν + (K : ℝ≥0∞) ^ (1 - q / p) * C) ?_ ?_
    · simpa using (tendsto_const_nhds (x := ∫⁻ x, g (Y x) ∂ν)).add htail
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK' : (K : ℝ≥0∞) ^ (1 - q / p) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top K)
    refine (limsup_le_limsup (hupper K hK)).trans ?_
    rw [((htr K).add_const _).limsup_eq]
    gcongr
    exact min_le_left _ _

end LagrangianIntermittency.PathLaw
