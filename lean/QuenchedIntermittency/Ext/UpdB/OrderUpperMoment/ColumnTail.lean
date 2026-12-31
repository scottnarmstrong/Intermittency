module

public import AnomalousScaling.Model.Core.Model
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import AnomalousScaling.Ext.HighOrder.Count.ClippedMoments
import AnomalousScaling.Prelim.HomogModel.ResponseTail
import AnomalousScaling.Exports.LagrangianP2Reg
public import AnomalousScaling.Prelim.HomogModel.Observables

/-! # Stretched exponential tails of weighted maxima

For Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). A column of the Whitney array is a
series `∑_n 3^{-s(n+1)} max_{y ∈ S_n} U_{n,y}` with at most `D 3^{θ(n+1)}` terms in the `n`-th
maximum. If all variables have the tail `exp(-u^β)` at `σ u`, then so has the column, up to a
constant: a union bound at the levels `σ 3^{s(n+1)/2} ζ` gives this at once, for every `β > 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3.Provider.Orlicz (isBigOWith_gammaSigma_sq_iff_of_nonneg)
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem measure_le_of_isBigOWith [IsFiniteMeasure μ] {β σ u : ℝ} {X : Ω → ℝ}
    (h : IsBigOWith μ (gammaSigma β) X σ) (hu : 1 ≤ u) :
    μ {ω | σ * u < X ω} ≤ ENNReal.ofReal (Real.exp (-(u ^ β))) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (isBigOWith_gammaSigma_iff.1 h hu)

/-- The levels of the union bound: the entropy `3^{θ x}` is paid by the growth of the levels. -/
private theorem exists_level (β s θ : ℝ) (hβ : 0 < β) (hs : 0 < s) (hθ : 0 ≤ θ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ζ : ℝ, 0 ≤ x → 1 ≤ ζ →
      Real.exp (-((K * (3 : ℝ) ^ (s / 2 * x) * ζ) ^ β)) ≤
        Real.exp (-(ζ ^ β)) * (3 : ℝ) ^ (-((θ + 1) * x)) := by
  let a := 2 * (θ + 1) / (β * s)
  have ha : 0 < a := by positivity
  refine ⟨max 1 (a ^ β⁻¹), le_max_left _ _, fun x ζ hx hζ ↦ ?_⟩
  have hK : max 1 a ≤ max 1 (a ^ β⁻¹) ^ β := by
    refine max_le (Real.one_le_rpow (le_max_left _ _) hβ.le) ?_
    calc a = (a ^ β⁻¹) ^ β := (Real.rpow_inv_rpow ha.le hβ.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hβ.le
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hz : 1 ≤ ζ ^ β := Real.one_le_rpow hζ hβ.le
  have hgrow : 1 + β * s / 2 * x * Real.log 3 ≤ (3 : ℝ) ^ (s / 2 * x * β) := by
    rw [Real.rpow_def_of_pos three_pos]
    have := Real.add_one_le_exp (Real.log 3 * (s / 2 * x * β))
    linarith only [this]
  have hy : 0 ≤ β * s / 2 * x * Real.log 3 := by positivity
  have hmain : 1 + (θ + 1) * x * Real.log 3 ≤
      max 1 (a ^ β⁻¹) ^ β * (3 : ℝ) ^ (s / 2 * x * β) := by
    calc _ = 1 + a * (β * s / 2 * x * Real.log 3) := by
          dsimp only [a]
          field_simp
      _ ≤ max 1 a * (1 + β * s / 2 * x * Real.log 3) := by
          rw [mul_add, mul_one]
          exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)
      _ ≤ _ := mul_le_mul hK hgrow (by positivity) (by positivity)
  rw [Real.rpow_def_of_pos three_pos (-_), ← Real.exp_add, Real.exp_le_exp,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul zero_le_three]
  have h₁ := mul_le_mul_of_nonneg_right hmain (zero_le_one.trans hz)
  have h₂ : (θ + 1) * x * Real.log 3 ≤ (θ + 1) * x * Real.log 3 * ζ ^ β :=
    le_mul_of_one_le_right (by positivity) hz
  linarith only [h₁, h₂]

/-- The tail of a column of weighted maxima. -/
theorem exists_column_tail (β s D θ : ℝ) (hβ : 0 < β) (hs : 0 < s) (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (S : ℕ → Set κ) (U : ℕ → κ → Ω → ℝ) (σ : ℝ), 0 < σ →
      (∀ n, (S n).Finite ∧ ((S n).ncard : ℝ) ≤ D * (3 : ℝ) ^ (θ * ((n : ℝ) + 1))) →
      (∀ n, ∀ y ∈ S n, IsBigOWith μ (gammaSigma β) (U n y) σ) → ∀ z : ℝ, 0 ≤ z →
      μ {ω | ENNReal.ofReal z < ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
        ⨆ y ∈ S n, ENNReal.ofReal (U n y ω)} ≤
        ENNReal.ofReal (C * Real.exp (-((z / (C * σ)) ^ β))) := by
  obtain ⟨K, hK, hlevel⟩ := exists_level β s θ hβ hs hθ
  let ρ : ℝ := (3 : ℝ) ^ (-(s / 2))
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  let G := (1 - ρ)⁻¹
  have hG : 0 < G := inv_pos.2 (sub_pos.2 hρ₁)
  have hK₀ := zero_lt_one.trans_le hK
  let C := max (K * G) (max D (Real.exp 1))
  have hCe : Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := (Real.one_le_exp zero_le_one).trans hCe
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun {Ω κ} _ μ _ S U σ hσ hS hU z hz ↦ ?_⟩
  let ζ := z / (K * G * σ)
  have hζ₀ : 0 ≤ ζ := by positivity
  have hζC : z / (C * σ) ≤ ζ :=
    div_le_div_of_nonneg_left hz (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
  have hζC' : (z / (C * σ)) ^ β ≤ ζ ^ β := Real.rpow_le_rpow (by positivity) hζC hβ.le
  rcases lt_or_ge ζ 1 with hζ | hζ
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (z / (C * σ)) ^ β ≤ 1 := hζC'.trans (Real.rpow_le_one hζ₀ hζ.le hβ.le)
    calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul hCe (Real.exp_le_exp.2 (neg_le_neg h₁)) (Real.exp_pos _).le hC₀.le
  let u (n : ℕ) := K * (3 : ℝ) ^ (s / 2 * ((n : ℝ) + 1)) * ζ
  have hu (n : ℕ) : 1 ≤ u n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (by norm_num) (by positivity))) hζ
  have hsub : {ω | ENNReal.ofReal z < ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
      ⨆ y ∈ S n, ENNReal.ofReal (U n y ω)} ⊆ ⋃ n, ⋃ y ∈ S n, {ω | σ * u n < U n y ω} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    refine (not_lt.2 ?_) (show ENNReal.ofReal z < _ from hω)
    have hterm (n : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
        ⨆ y ∈ S n, ENNReal.ofReal (U n y ω) ≤ ENNReal.ofReal (σ * K * ζ * ρ ^ n) := by
      refine (mul_le_mul_right (iSup₂_le fun y hy ↦
        ENNReal.ofReal_le_ofReal (hcon n y hy)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (3 : ℝ) ^ (-(s * ((n : ℝ) + 1))) * (3 : ℝ) ^ (s / 2 * ((n : ℝ) + 1)) =
          ρ ^ (n + 1) := by
        rw [← Real.rpow_add three_pos, ← Real.rpow_mul_natCast zero_le_three]
        congr 1
        push_cast
        ring
      calc _ = σ * K * ζ * ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1))) *
            (3 : ℝ) ^ (s / 2 * ((n : ℝ) + 1))) := by dsimp only [u]; ring
        _ ≤ _ := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ₁.le n.le_succ)
            (by positivity)
    refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one hρ.le hρ₁).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hρ.le hρ₁]
    congr 1
    change σ * K * (z / (K * G * σ)) * G = z
    field_simp
  let E := Real.exp (-(ζ ^ β))
  have hcell (n : ℕ) : μ (⋃ y ∈ S n, {ω | σ * u n < U n y ω}) ≤
      ENNReal.ofReal (D * E * ((1 / 3) * (1 / 3) ^ n)) := by
    let F := (hS n).1.toFinset
    have e : (⋃ y ∈ S n, {ω | σ * u n < U n y ω}) = ⋃ y ∈ F, {ω | σ * u n < U n y ω} := by
      simp only [F, Set.Finite.mem_toFinset]
    rw [e]
    refine (measure_biUnion_finset_le F _).trans ?_
    refine (Finset.sum_le_card_nsmul F _ (ENNReal.ofReal (Real.exp (-(u n ^ β)))) fun y hy ↦
      measure_le_of_isBigOWith (hU n y ((hS n).1.mem_toFinset.1 hy)) (hu n)).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (F.card : ℝ) ≤ D * (3 : ℝ) ^ (θ * ((n : ℝ) + 1)) := by
      rw [← Set.ncard_eq_toFinset_card _ (hS n).1]
      exact (hS n).2
    refine (mul_le_mul hcard (hlevel ((n : ℝ) + 1) ζ (by positivity) hζ) (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    have e₃ : (3 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (3 : ℝ) ^ (-((θ + 1) * ((n : ℝ) + 1))) =
        1 / 3 * (1 / 3) ^ n := by
      rw [← Real.rpow_add three_pos, ← pow_succ', one_div, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg zero_le_three]
      congr 1
      push_cast
      ring
    rw [← e₃]
    ring
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hcell).trans ?_))
  have hgeo := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) ((hgeo.mul_left _).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE : E ≤ Real.exp (-((z / (C * σ)) ^ β)) := Real.exp_le_exp.2 (neg_le_neg hζC')
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  calc _ = D * E * (1 / 2) := by norm_num
    _ ≤ D * E := mul_le_of_le_one_right (by positivity) (by norm_num)
    _ ≤ _ := mul_le_mul hDC hE (Real.exp_pos _).le hC₀.le

/-- A sum of at most `N` variables with a common tail. -/
theorem exists_sum_isBigOWith (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Finset κ) (X : κ → Ω → ℝ) (σ : ℝ), 0 < σ → F.card ≤ N →
      (∀ i ∈ F, IsBigOWith μ (gammaSigma β) (X i) σ) →
      IsBigOWith μ (gammaSigma β) (fun ω ↦ ∑ i ∈ F, X i ω) (C * σ) := by
  let a : ℝ := 1 + Real.log (N + 1)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Real.log_nonneg (by simp))
  let b := a ^ β⁻¹
  have hb : 1 ≤ b := Real.one_le_rpow ha (by positivity)
  have hN : (1 : ℝ) ≤ N + 1 := by simp
  refine ⟨(N + 1) * b, one_le_mul_of_one_le_of_one_le hN hb,
    fun {Ω κ} _ μ _ F X σ hσ hF hX ↦ isBigOWith_gammaSigma_iff.2 fun u hu ↦ ?_⟩
  have hu₀ := zero_lt_one.trans_le hu
  have hb₀ := zero_lt_one.trans_le hb
  have hsub : upperTailEvent (fun ω ↦ ∑ i ∈ F, X i ω) ((N + 1) * b * σ * u) ⊆
      ⋃ i ∈ F, {ω | σ * (b * u) < X i ω} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    have h₁ := Finset.sum_le_card_nsmul F (fun i ↦ X i ω) _ hcon
    rw [nsmul_eq_mul] at h₁
    have h₂ : (F.card : ℝ) * (σ * (b * u)) ≤ (N + 1) * (σ * (b * u)) :=
      mul_le_mul_of_nonneg_right (by have : (F.card : ℝ) ≤ N := by exact_mod_cast hF
                                     linarith only [this]) (by positivity)
    have h₃ : (N + 1) * b * σ * u < ∑ i ∈ F, X i ω := hω
    linarith only [h₁, h₂, h₃]
  have hmeas : μ (upperTailEvent (fun ω ↦ ∑ i ∈ F, X i ω) ((N + 1) * b * σ * u)) ≤
      ENNReal.ofReal (Real.exp (-(u ^ β))) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le F _).trans ?_)
    refine (Finset.sum_le_card_nsmul F _ _ fun i hi ↦ measure_le_of_isBigOWith (hX i hi)
      (one_le_mul_of_one_le_of_one_le hb hu)).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN' : (F.card : ℝ) ≤ Real.exp (Real.log (N + 1)) := by
      rw [Real.exp_log (by positivity)]
      have : (F.card : ℝ) ≤ N := by exact_mod_cast hF
      linarith only [this]
    refine (mul_le_mul_of_nonneg_right hN' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, Real.mul_rpow hb₀.le hu₀.le,
      Real.rpow_inv_rpow (zero_le_one.trans ha) hβ.ne']
    have h₄ : 1 ≤ u ^ β := Real.one_le_rpow hu hβ.le
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ Real.log (N + 1) from Real.log_nonneg hN)
    dsimp only [a]
    linarith only [h₅]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hmeas

/-- The positive part of the square of a variable has the square root of the tail exponent. -/
theorem isBigOWith_sq {β σ : ℝ} (hσ : 0 < σ) {X : Ω → ℝ} [IsFiniteMeasure μ]
    (h : IsBigOWith μ (gammaSigma (2 * β)) X σ) :
    IsBigOWith μ (gammaSigma β) (fun ω ↦ max 0 (X ω) ^ 2) (σ ^ 2) := by
  have h₁ := (isBigOWith_gammaSigma_sq_iff_of_nonneg hσ.le fun ω ↦ le_max_left 0 (X ω)).1
    (isBigOWith_gammaSigma_iff.2 fun u hu ↦ le_trans (measureReal_mono fun ω (hω : σ * u < max 0 (X ω)) ↦
      (lt_max_iff.1 hω).resolve_left (not_lt.2 (by positivity))) (isBigOWith_gammaSigma_iff.1 h hu))
  rwa [mul_div_cancel_left₀ β two_ne_zero] at h₁

/-- An exponential tail bounds an exponential moment. -/
theorem lintegral_exp_div_le_two {C σ : ℝ} (hC : 1 ≤ C) (hσ : 0 < σ) {V : Ω → ℝ}
    [IsProbabilityMeasure μ] (hm : Measurable V) (hV : ∀ ω, 0 ≤ V ω)
    (h : ∀ z : ℝ, 0 ≤ z → μ {ω | z < V ω} ≤ ENNReal.ofReal (C * Real.exp (-(z / (C * σ))))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω / (6 * C ^ 2 * σ))) ∂μ ≤ 2 := by
  have hC₀ := zero_lt_one.trans_le hC
  have e₁ : Real.exp (-(-Real.log (C * σ) * 1) / 1) = C * σ := by
    rw [mul_one, neg_neg, div_one, Real.exp_log (by positivity)]
  have e₂ : (6 * C ^ 2 * σ)⁻¹ * (C * σ) = (6 * C)⁻¹ := by field_simp
  have h6 : (6 * C)⁻¹ ≤ 1 / 6 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hC])
  have key := AnomalousScaling.clipped_rare_moment (μ := μ) (β := 1) (δ := 1) (C₁ := C)
    (c₁ := -Real.log (C * σ)) (γ := 1) (q := (6 * C ^ 2 * σ)⁻¹) one_pos one_pos le_rfl hC₀.le
    (by positivity) (by rw [e₁, e₂]; linarith only [h6]) hm hV fun z hz ↦ by
      refine (h z hz).trans_eq ?_
      rw [div_one, Real.exp_neg (Real.log _), Real.exp_log (by positivity), Real.rpow_one,
        div_eq_mul_inv]
  rw [e₁, mul_assoc (1 + 2 * C), e₂] at key
  refine le_trans (lintegral_mono fun ω ↦ ?_) (key.trans ?_)
  · rw [Real.rpow_one, div_eq_inv_mul]
  · rw [← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (1 + 2 * C) * (6 * C)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith only [hC]
    refine (Real.exp_le_exp.2 h₁).trans ?_
    have h₂ := Real.exp_one_lt_d9
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith only [h₂]

/-- A variable with a decaying tail is finite almost surely. -/
theorem ae_ne_top_of_tail {β b σ C : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hb : 0 < b) {W : Ω → ℝ≥0∞}
    (h : ∀ z : ℝ, 0 ≤ z → μ {ω | ENNReal.ofReal z < W ω} ≤
      ENNReal.ofReal (C * Real.exp (-((z / (b * σ)) ^ β)))) : ∀ᵐ ω ∂μ, W ω ≠ ∞ := by
  have hlim : Filter.Tendsto (fun z : ℝ ↦ ENNReal.ofReal (C * Real.exp (-((z / (b * σ)) ^ β))))
      Filter.atTop (nhds 0) := by
    have h₁ : Filter.Tendsto (fun z : ℝ ↦ (z / (b * σ)) ^ β) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hβ).comp (Filter.tendsto_id.atTop_div_const (by positivity))
    have h₂ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).const_mul C
    rw [mul_zero] at h₂
    exact ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal h₂
  refine ae_iff.2 (le_antisymm (ge_of_tendsto hlim ?_) zero_le)
  filter_upwards [Filter.eventually_ge_atTop 0] with z hz
  refine (measure_mono fun ω hω ↦ ?_).trans (h z hz)
  have h₁ : W ω = ∞ := not_not.1 hω
  change ENNReal.ofReal z < W ω
  rw [h₁]
  exact ENNReal.ofReal_lt_top

end QuenchedIntermittency.OrderMoment
