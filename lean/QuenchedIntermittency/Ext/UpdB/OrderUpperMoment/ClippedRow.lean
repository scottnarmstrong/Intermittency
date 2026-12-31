module

public import AnomalousScaling.Ext.HighOrder.Count.ClippedColumns
import AnomalousScaling.Ext.HighOrder.Count.ClippedMoments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Clipped row sums

For Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The sum `Ξ_r = ∑_{ι ≤ r}
3^{-a(r-ι)} Z_ι` enters clipped at one. We clip every term instead, which gives the row sum
`∑_{ι ≤ r} min(1, 3^{-a(r-ι)} Z_ι)`; it dominates the clipped sum, and a weighted sum of rows is a
sum over `ι` of the clipped columns of AZ, so that the exponential moment of AZ applies.
-/

public section

open MeasureTheory ProbabilityTheory
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- `∑_{ι ≤ r} min(1, 3^{-a(r-ι)} y_ι)`, with `ι = r - n`. -/
@[expose] noncomputable def clippedRow (a : ℝ) (y : ℤ → ℝ) (r : ℤ) : ℝ :=
  ∑' n : ℕ, min 1 ((3 : ℝ) ^ (-(a * (n : ℝ))) * y (r - n))

/-- The terms of the row are summable. -/
@[expose] def ClippedRowSummable (a : ℝ) (y : ℤ → ℝ) (r : ℤ) : Prop :=
  Summable fun n : ℕ ↦ min 1 ((3 : ℝ) ^ (-(a * (n : ℝ))) * y (r - n))

theorem clippedRow_nonneg (a : ℝ) {y : ℤ → ℝ} (hy : ∀ i, 0 ≤ y i) (r : ℤ) : 0 ≤ clippedRow a y r :=
  tsum_nonneg fun _ ↦ le_min zero_le_one (mul_nonneg (by positivity) (hy _))

/-- Exchange of the weighted sum of the rows and of the columns. -/
theorem sum_mul_clippedRow (a : ℝ) (y : ℤ → ℝ) (I : Finset ℤ) (w : ℤ → ℝ)
    (h : ∀ r ∈ I, ClippedRowSummable a y r) :
    ∑ r ∈ I, w r * clippedRow a y r = ∑' i : ℤ, clippedCountColumn I w a i (y i) := by
  let g (r i : ℤ) : ℝ := if i ≤ r then min 1 ((3 : ℝ) ^ (-a * ((r : ℝ) - i)) * y i) else 0
  let e (r : ℤ) (n : ℕ) : ℤ := r - n
  have hinj (r : ℤ) : Function.Injective (e r) := fun n m hnm ↦ by
    simp only [e] at hnm
    lia
  have hsupp (r : ℤ) : ∀ i ∉ Set.range (e r), g r i = 0 := fun i hi ↦ by
    refine ite_eq_right fun hir ↦ hi ⟨(r - i).toNat, ?_⟩
    simp only [e]
    lia
  have hcomp (r : ℤ) : g r ∘ e r = fun n : ℕ ↦ min 1 ((3 : ℝ) ^ (-(a * (n : ℝ))) * y (r - n)) := by
    funext n
    simp only [g, e, Function.comp_apply]
    rw [ite_eq_left (by lia)]
    push_cast
    rw [sub_sub_cancel, neg_mul]
  have hsum (r : ℤ) (hr : r ∈ I) : Summable (g r) :=
    ((hinj r).summable_iff (hsupp r)).1 (by rw [hcomp]; exact h r hr)
  have htsum (r : ℤ) : clippedRow a y r = ∑' i, g r i := by
    rw [clippedRow, ← hcomp]
    exact (hinj r).tsum_eq (Function.support_subset_iff'.2 (hsupp r))
  calc _ = ∑ r ∈ I, ∑' i, w r * g r i :=
        Finset.sum_congr rfl fun r _ ↦ by rw [htsum, tsum_mul_left]
    _ = ∑' i, ∑ r ∈ I, w r * g r i :=
        (Summable.tsum_finsetSum fun r hr ↦ (hsum r hr).mul_left _).symm
    _ = _ := tsum_congr fun i ↦ by
        rw [clippedCountColumn, Finset.sum_filter]
        exact Finset.sum_congr rfl fun r _ ↦ by simp only [g, mul_ite, mul_zero]

/-- A sum which exceeds `t ≤ 1` has a clipped row at least `t`. -/
theorem le_clippedRow {a t : ℝ} (ht₁ : t ≤ 1) {Z : ℤ → ℝ≥0∞} (hZ : ∀ i, Z i ≠ ∞)
    {r : ℤ} (hs : ClippedRowSummable a (fun i ↦ (Z i).toReal) r)
    (h : ENNReal.ofReal t < ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n)) :
    t ≤ clippedRow a (fun i ↦ (Z i).toReal) r := by
  have hnn (n : ℕ) : 0 ≤ min 1 ((3 : ℝ) ^ (-(a * (n : ℝ))) * (Z (r - n)).toReal) :=
    le_min zero_le_one (by positivity)
  by_cases hall : ∀ n : ℕ, (3 : ℝ) ^ (-(a * (n : ℝ))) * (Z (r - n)).toReal ≤ 1
  · have e : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n) =
        ENNReal.ofReal (clippedRow a (fun i ↦ (Z i).toReal) r) := by
      rw [clippedRow, ENNReal.ofReal_tsum_of_nonneg hnn hs]
      refine tsum_congr fun n ↦ ?_
      rw [min_eq_right (hall n), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hZ _)]
    rw [e] at h
    exact le_of_not_ge fun hcon ↦ absurd (ENNReal.ofReal_le_ofReal hcon) (not_le.2 h)
  · push Not at hall
    obtain ⟨n, hn⟩ := hall
    refine ht₁.trans (le_trans ?_ (hs.le_tsum n fun m _ ↦ hnn m))
    exact le_min le_rfl hn.le

/-- The square root of `Ξ_r ≤ 1` is at most the row of the square roots with half the exponent. -/
theorem sqrt_toReal_tsum_le_clippedRow {a : ℝ} {Z : ℤ → ℝ≥0∞} {r : ℤ}
    (hs : ClippedRowSummable (a / 2) (fun i ↦ Real.sqrt (Z i).toReal) r)
    (h : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n) ≤ 1) :
    Real.sqrt (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n)).toReal ≤
      clippedRow (a / 2) (fun i ↦ Real.sqrt (Z i).toReal) r := by
  have hterm (n : ℕ) := (ENNReal.le_tsum (f := fun n : ℕ ↦
    ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n)) n).trans h
  let v (n : ℕ) : ℝ := min 1 ((3 : ℝ) ^ (-(a / 2 * (n : ℝ))) * Real.sqrt (Z (r - n)).toReal)
  have hv (n : ℕ) : 0 ≤ v n := le_min zero_le_one (by positivity)
  have hR := clippedRow_nonneg (a / 2) (fun i ↦ Real.sqrt_nonneg (Z i).toReal) r
  refine Real.sqrt_le_iff.2 ⟨hR, ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) ?_⟩
  have hsq (n : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(a * (n : ℝ)))) * Z (r - n) =
      ENNReal.ofReal (v n ^ 2) := by
    have h0 := ne_top_of_le_ne_top ENNReal.one_ne_top (hterm n)
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hterm n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h1
    have h2 : ((3 : ℝ) ^ (-(a / 2 * (n : ℝ))) * Real.sqrt (Z (r - n)).toReal) ^ 2 =
        (3 : ℝ) ^ (-(a * (n : ℝ))) * (Z (r - n)).toReal := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← Real.rpow_mul_natCast zero_le_three]
      congr 2
      push_cast
      ring
    have h3 : (3 : ℝ) ^ (-(a / 2 * (n : ℝ))) * Real.sqrt (Z (r - n)).toReal ≤ 1 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
      rwa [h2, one_pow]
    rw [show v n = _ from min_eq_right h3, h2, ← ENNReal.toReal_ofReal (Real.rpow_nonneg
      zero_le_three (-(a * (n : ℝ)))), ← ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.ofReal_toReal h0]
  calc _ = ∑' n, ENNReal.ofReal (v n ^ 2) := tsum_congr hsq
    _ ≤ ∑' n, ENNReal.ofReal (v n * clippedRow (a / 2) (fun i ↦ Real.sqrt (Z i).toReal) r) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hs.le_tsum n fun m _ ↦ hv m) (hv n)
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hv n) hR) (hs.mul_right _),
          tsum_mul_right, sq]
        rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Almost surely, the terms of all rows are summable. -/
theorem ae_clippedRowSummable [IsProbabilityMeasure μ] {a β C₁ c₁ γ σ : ℝ} (ha : 0 < a)
    (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) (hγ : 0 < γ) (hσ : 0 < σ) {j : ℕ}
    (hj : j = 1 ∨ j = 2) {Y U V : ℤ → Ω → ℝ} (hU : ∀ i, Measurable (U i))
    (hV : ∀ i, Measurable (V i)) (hY0 : ∀ i ω, 0 ≤ Y i ω) (hU0 : ∀ i ω, 0 ≤ U i ω)
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hle : ∀ i ω, Y i ω ≤ U i ω + V i ω)
    (hUm : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp ((U i ω / σ) ^ j)) ∂μ ≤ 2)
    (hVt : ∀ i (z : ℝ), 0 ≤ z → μ {ω | z < V i ω} ≤
      ENNReal.ofReal (C₁ * Real.exp (-((z * Real.exp (c₁ / γ)) ^ β)))) :
    ∀ᵐ ω ∂μ, ∀ r, ClippedRowSummable a (fun i ↦ Y i ω) r := by
  refine ae_all_iff.2 fun r ↦ ?_
  let δ := min 1 β
  have hδ : 0 < δ := lt_min one_pos hβ
  let B := Real.exp ((1 + 2 * C₁) * (1 / 2) * Real.exp (-(c₁ * δ) / γ))
  let ρ (b : ℝ) (n : ℕ) : ℝ := (3 : ℝ) ^ (-(b * (n : ℝ)))
  have hρ0 (b : ℝ) (n : ℕ) : 0 ≤ ρ b n := by positivity
  have hgeo {b : ℝ} (hb : 0 < b) : ∑' n, ENNReal.ofReal (ρ b n) ≠ ∞ := by
    have h1 : Summable (ρ b) := by
      refine (summable_geometric_of_lt_one (r := (3 : ℝ) ^ (-b)) (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb))).congr fun n ↦ ?_
      rw [← Real.rpow_mul_natCast zero_le_three, neg_mul]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hρ0 b) h1]
    exact ENNReal.ofReal_ne_top
  have hUi (i : ℤ) : ∫⁻ ω, ENNReal.ofReal (U i ω) ∂μ ≤ ENNReal.ofReal σ * 2 := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) ((lintegral_const_mul _
      (((hU i).div_const σ).pow_const j).exp.ennreal_ofReal).trans_le (mul_le_mul_right (hUm i) _))
    rw [← ENNReal.ofReal_mul hσ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : U i ω / σ ≤ Real.exp ((U i ω / σ) ^ j) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have h0 : 0 ≤ U i ω / σ := div_nonneg (hU0 i ω) hσ.le
      rcases hj with rfl | rfl
      · rw [pow_one]
        linarith only
      · nlinarith only [sq_nonneg (U i ω / σ - 1), h0]
    rwa [div_le_iff₀' hσ] at h1
  have hVi (i : ℤ) : ∫⁻ ω, ENNReal.ofReal (V i ω ^ δ) ∂μ ≤ 2 * ENNReal.ofReal B := by
    have h1 := clipped_rare_moment (μ := μ) (q := 1 / 2) hβ hδ (min_le_right _ _) hC₁
      (by norm_num) (by
        refine mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hγ.le)
      (hV i) (hV0 i) (hVt i)
    refine le_trans (lintegral_mono fun ω ↦ ?_) ((lintegral_const_mul _
      (((hV i).pow_const δ).const_mul (1 / 2)).exp.ennreal_ofReal).trans_le
        (mul_le_mul_right h1 2))
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.add_one_le_exp (1 / 2 * V i ω ^ δ)
    linarith only [h2]
  have hterm (n : ℕ) (ω : Ω) : ENNReal.ofReal (min 1 (ρ a n * Y (r - n) ω)) ≤
      ENNReal.ofReal (ρ a n) * ENNReal.ofReal (U (r - n) ω) +
        ENNReal.ofReal (ρ (a * δ) n) * ENNReal.ofReal (V (r - n) ω ^ δ) := by
    rw [← ENNReal.ofReal_mul (hρ0 a n), ← ENNReal.ofReal_mul (hρ0 _ n),
      ← ENNReal.ofReal_add (mul_nonneg (hρ0 a n) (hU0 _ ω))
        (mul_nonneg (hρ0 _ n) (Real.rpow_nonneg (hV0 _ ω) _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ρ (a * δ) n * V (r - n) ω ^ δ = (ρ a n * V (r - n) ω) ^ δ := by
      rw [Real.mul_rpow (hρ0 a n) (hV0 _ ω)]
      dsimp only [ρ]
      rw [← Real.rpow_mul zero_le_three]
      congr 2
      ring
    have h0 := mul_nonneg (hρ0 a n) (hU0 (r - n) ω)
    have h2 := mul_nonneg (hρ0 a n) (hV0 (r - n) ω)
    rw [h1]
    by_cases h : ρ a n * V (r - n) ω ≤ 1
    · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (hle _ ω) (hρ0 a n)).trans ?_)
      rw [mul_add]
      exact add_le_add le_rfl (Real.self_le_rpow_of_le_one h2 h (min_le_left _ _))
    · exact (min_le_left _ _).trans ((Real.one_le_rpow (not_le.1 h).le hδ.le).trans
        (le_add_of_nonneg_left h0))
  let F (ω : Ω) : ℝ≥0∞ := ∑' n : ℕ, (ENNReal.ofReal (ρ a n) * ENNReal.ofReal (U (r - n) ω) +
        ENNReal.ofReal (ρ (a * δ) n) * ENNReal.ofReal (V (r - n) ω ^ δ))
  have hmU (n : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (ρ a n) * ENNReal.ofReal (U (r - n) ω) :=
    (hU _).ennreal_ofReal.const_mul _
  have hmV (n : ℕ) : Measurable fun ω ↦
      ENNReal.ofReal (ρ (a * δ) n) * ENNReal.ofReal (V (r - n) ω ^ δ) :=
    ((hV _).pow_const δ).ennreal_ofReal.const_mul _
  have hF : ∫⁻ ω, F ω ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (calc
      _ = ∑' n : ℕ, ∫⁻ ω, (ENNReal.ofReal (ρ a n) * ENNReal.ofReal (U (r - n) ω) +
          ENNReal.ofReal (ρ (a * δ) n) * ENNReal.ofReal (V (r - n) ω ^ δ)) ∂μ :=
        lintegral_tsum fun n ↦ ((hmU n).add (hmV n)).aemeasurable
      _ ≤ ∑' n : ℕ, (ENNReal.ofReal (ρ a n) * (ENNReal.ofReal σ * 2) +
          ENNReal.ofReal (ρ (a * δ) n) * (2 * ENNReal.ofReal B)) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        rw [lintegral_add_left (hmU n), lintegral_const_mul _ (hU _).ennreal_ofReal,
          lintegral_const_mul _ ((hV _).pow_const δ).ennreal_ofReal]
        exact add_le_add (mul_le_mul_right (hUi _) _) (mul_le_mul_right (hVi _) _)
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right])
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hgeo ha)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top),
      ENNReal.mul_ne_top (hgeo (mul_pos ha hδ))
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)⟩
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦ (hmU n).add (hmV n)) hF] with ω hω
  have h1 : ∑' n : ℕ, ENNReal.ofReal (min 1 (ρ a n * Y (r - n) ω)) ≠ ∞ :=
    ne_top_of_le_ne_top hω.ne (ENNReal.tsum_le_tsum fun n ↦ hterm n ω)
  refine (ENNReal.summable_toReal h1).congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (le_min zero_le_one (mul_nonneg (hρ0 a n) (hY0 _ ω)))

end QuenchedIntermittency.OrderMoment
