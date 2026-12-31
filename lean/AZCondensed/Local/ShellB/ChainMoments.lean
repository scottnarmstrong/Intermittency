module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

/-! Summation of the comparison errors over a finite chain. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace AZCondensed.Local

/-- The identity from the completed space preserves the original law. -/
theorem measurePreserving_shellB_completion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    let Ω' := NullMeasurableSpace Ω μ
    let j : Ω' → Ω := id
    MeasurePreserving j μ.completion μ := by
  intro Ω' j
  have hj : Measurable j := fun _ h ↦ h.nullMeasurableSet
  refine ⟨hj, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hj hs]
  rfl

/-- Completing the measure leaves measurable nonnegative moments unchanged. -/
theorem eLpNorm'_ennreal_completion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ) :
    let Ω' := NullMeasurableSpace Ω μ
    let f' : Ω' → ℝ≥0∞ := f
    eLpNorm' f' r μ.completion = eLpNorm' f r μ := by
  intro Ω' f'
  let j : Ω' → Ω := id
  have hmp : MeasurePreserving j μ.completion μ := measurePreserving_shellB_completion μ
  have hf' : AEMeasurable (fun ω : Ω ↦ f ω ^ r) (Measure.map j μ.completion) := by
    rw [hmp.map_eq]
    exact hf.pow_const _
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  congr 1
  change (∫⁻ ω, (fun a : Ω ↦ f a ^ r) (j ω) ∂μ.completion) = _
  rw [← lintegral_map' hf' hmp.measurable.aemeasurable, hmp.map_eq]

/-- A constant factor in a nonnegative measurable field factors out of its moment. -/
theorem eLpNorm'_ennreal_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (C : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm' (fun ω ↦ C * f ω) p μ = C * eLpNorm' f p μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- A pointwise upper bound by a finite sum gives the corresponding moment
bound by Minkowski, even when only the summands have been realized measurably. -/
theorem eLpNorm'_le_finset_sum_of_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {F : Ω → ℝ≥0∞} (g : ι → Ω → ℝ≥0∞) (C : ℝ≥0)
    (hg : ∀ a ∈ s, AEMeasurable (g a) μ) {q : ℝ} (hq : 1 ≤ q)
    (h : ∀ ω, F ω ≤ (C : ℝ≥0∞) * ∑ a ∈ s, g a ω) :
    eLpNorm' F q μ ≤ (C : ℝ≥0∞) * ∑ a ∈ s, eLpNorm' (g a) q μ := by
  have hq' : 0 < q := by linarith
  have hsum : eLpNorm' (fun ω ↦ ∑ a ∈ s, g a ω) q μ ≤ ∑ a ∈ s, eLpNorm' (g a) q μ := by
    clear h
    classical
    induction s using Finset.induction_on with
    | empty => simp [eLpNorm'_eq_lintegral_enorm, ENNReal.zero_rpow_of_pos hq', hq']
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        simp_rw [Finset.sum_insert ha]
        refine (show eLpNorm' (fun ω ↦ g a ω + ∑ i ∈ s, g i ω) q μ ≤
            eLpNorm' (g a) q μ + eLpNorm' (fun ω ↦ ∑ i ∈ s, g i ω) q μ from ?_).trans
          (add_le_add_right (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))) _)
        simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Pi.add_apply] using
          ENNReal.lintegral_Lp_add_le (hg a (Finset.mem_insert_self _ _))
            (s.aemeasurable_fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hq
  have hconst := eLpNorm'_ennreal_const_mul (s.aemeasurable_fun_sum hg) (C : ℝ≥0∞) hq'
  refine le_trans ?_ ((hconst.trans_le (mul_le_mul' le_rfl hsum)))
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (h ω) hq'.le) (by positivity)

/-- A finite sum of measurable nonnegative majorants controls a weighted
moment by the sum of their weighted moments. -/
theorem weighted_lintegral_le_finset_sum_of_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ζ : Ω → ℝ≥0∞) (hζ : AEMeasurable ζ μ) {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ℤ) (F : Ω → ℝ≥0∞) (R : ℤ → Ω → ℝ≥0∞) (C : ℝ≥0)
    (hR : ∀ i ∈ s, AEMeasurable (R i) μ)
    (hF : ∀ ω, F ω ≤ (C : ℝ≥0∞) * ∑ i ∈ s, R i ω) :
    (∫⁻ ω, ζ ω * F ω ^ q ∂μ) ^ (1 / q) ≤
      (C : ℝ≥0∞) * ∑ i ∈ s, (∫⁻ ω, ζ ω * R i ω ^ q ∂μ) ^ (1 / q) := by
  let ν := μ.withDensity ζ
  have htilt (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y μ) :
      (∫⁻ ω, ζ ω * Y ω ^ q ∂μ) ^ (1 / q) = eLpNorm' Y q ν := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ν]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hζ (hY.pow_const q)]
    rfl
  let G := fun ω ↦ (C : ℝ≥0∞) * ∑ i ∈ s, R i ω
  have hG : AEMeasurable G μ :=
    aemeasurable_const.mul (s.aemeasurable_fun_sum hR)
  have hg (i : ℤ) (hi : i ∈ s) : AEMeasurable (R i) ν :=
    (hR i hi).mono_ac (withDensity_absolutelyContinuous μ ζ)
  have h := eLpNorm'_le_finset_sum_of_le ν s R C hg hq (fun _ ↦ le_rfl)
  calc
    _ ≤ (∫⁻ ω, ζ ω * G ω ^ q ∂μ) ^ (1 / q) :=
      ENNReal.rpow_le_rpow
        (lintegral_mono fun ω ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hF ω) (by linarith)))
        (by positivity)
    _ = eLpNorm' G q ν := htilt G hG
    _ ≤ _ := by
      refine h.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ (htilt (R i) (hR i hi)).symm

private theorem shellB_geometric_sum (J : ℕ) (hJ : 0 < J) (L j m : ℤ) :
    let r := (3 : ℝ) ^ (-1 / (J : ℝ))
    let g (i : ℤ) := (3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ))
    ∑ i ∈ Finset.Ioc j (m - 2), g i ≤ (1 - r)⁻¹ * g j := by
  intro r g
  let s := Finset.Ioc j (m - 2)
  let n (i : ℤ) := (i - j).toNat
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    exact div_neg_of_neg_of_pos (by norm_num) hJ')
  have hinj : Set.InjOn n s := by
    intro a ha b hb hab
    have hja := (Finset.mem_Ioc.mp ha).1
    have hjb := (Finset.mem_Ioc.mp hb).1
    dsimp [n] at hab
    omega
  have hterm (i : ℤ) (hi : i ∈ s) : g i = g j * r ^ (n i) := by
    have hij := (Finset.mem_Ioc.mp hi).1
    have hn : (↑(n i) : ℝ) = (i : ℝ) - (j : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hij.le))
    dsimp only [g, r]
    rw [← Real.rpow_mul_natCast (by norm_num) _, ← Real.rpow_add (by norm_num), hn]
    congr 1
    push_cast
    ring
  calc
    _ = g j * ∑ i ∈ s, r ^ (n i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    _ = g j * ∑ a ∈ s.image n, r ^ a := by
      rw [Finset.sum_image (fun _ ha _ hb h ↦ hinj ha hb h)]
    _ ≤ g j * ∑' a : ℕ, r ^ a :=
      mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun a _ ↦ pow_nonneg hr0 a))
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1, mul_comm]

/-- Summing the leading decay and the scale-independent forcing error gives
the leading decay at the starting scale and one additional factor of the
block length in the nonlinear error. -/
theorem shellB_chain_error_sum (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h γ q t : ℝ), 1 ≤ h → 0 < γ → 1 ≤ q → 1 ≤ t →
    ∀ (L j m : ℤ), L ≤ j → j ≤ m → ((m - L : ℤ) : ℝ) ≤ 3 * (J : ℝ) * h →
    let g (i : ℤ) := (3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ))
    let δ (i : ℤ) := Real.sqrt (t * γ) * (g i + Real.sqrt γ) + h ^ 3 * γ * Real.sqrt (t * q)
    δ m + ∑ i ∈ Finset.Ioc j (m - 2), δ i ≤
      C * (Real.sqrt (t * γ) * g j + h ^ 4 * γ * Real.sqrt (t * q)) := by
  let r := (3 : ℝ) ^ (-1 / (J : ℝ))
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) hJ')
  let A := 1 + (1 - r)⁻¹
  let B := 2 * (1 + 3 * (J : ℝ))
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro h γ q t hh hγ hq ht L j m hLj hjm hm g δ
  let S := Finset.Ioc j (m - 2)
  let e := Real.sqrt (t * γ) * Real.sqrt γ + h ^ 3 * γ * Real.sqrt (t * q)
  have he (i : ℤ) : δ i = Real.sqrt (t * γ) * g i + e := by dsimp [δ, e]; ring
  have heB : e ≤ 2 * (h ^ 3 * γ * Real.sqrt (t * q)) := by
    have h0 : Real.sqrt (t * γ) * Real.sqrt γ = γ * Real.sqrt t := by
      rw [Real.sqrt_mul (by linarith : 0 ≤ t), mul_assoc, Real.mul_self_sqrt hγ.le, mul_comm]
    have h1 : γ * Real.sqrt t ≤ h ^ 3 * γ * Real.sqrt (t * q) := calc
      _ ≤ γ * Real.sqrt (t * q) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) hq)) hγ.le
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh)
    dsimp [e]
    rw [h0, two_mul]
    exact add_le_add_left h1 _
  have hg (i : ℤ) : 0 ≤ g i := Real.rpow_nonneg (by norm_num) _
  have hgm : g m ≤ g j := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ hJ'.le
    exact neg_le_neg (by exact_mod_cast sub_le_sub_right hjm L)
  have hgeom : g m + ∑ i ∈ S, g i ≤ A * g j := by
    rw [add_mul, one_mul]
    exact add_le_add hgm (shellB_geometric_sum J hJ L j m)
  have hcard : (S.card : ℝ) + 1 ≤ (1 + 3 * (J : ℝ)) * h := by
    have hi : (S.card : ℝ) ≤ ((m - L : ℤ) : ℝ) := by
      have hh' : (S.card : ℤ) ≤ m - L := by
        dsimp [S]
        rw [Int.card_Ioc]
        omega
      exact_mod_cast hh'
    rw [add_mul, one_mul]
    linarith only [hi, hm, hh]
  have hE : ((S.card : ℝ) + 1) * e ≤ B * (h ^ 4 * γ * Real.sqrt (t * q)) := by
    refine (mul_le_mul hcard heB (by dsimp [e]; positivity) (by positivity)).trans_eq ?_
    dsimp [B]
    ring
  calc
    _ = Real.sqrt (t * γ) * (g m + ∑ i ∈ S, g i) + ((S.card : ℝ) + 1) * e := by
      change δ m + (∑ i ∈ S, δ i) = _
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ A * (Real.sqrt (t * γ) * g j) + B * (h ^ 4 * γ * Real.sqrt (t * q)) := by
      refine add_le_add ?_ hE
      exact (mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
        (mul_nonneg (Real.sqrt_nonneg _) (hg j)))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))

end AZCondensed.Local
