module

public import AZCondensed.Model.Obs.Bounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Model.Obs.Flux
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Moment bounds for cell and increment observations. -/

public section

open MeasureTheory Homogenization
open scoped ENNReal Pointwise

namespace AZCondensed.Model

private theorem eLpNorm_observation_face {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ] (ν : Measure X) [IsLocallyFiniteMeasure ν] {S : Set X}
    (hS : IsCompact S) (hSm : MeasurableSet S) (hS0 : ν S ≠ 0)
    (F : Ω → X → ℝ) (hF : Measurable (Function.uncurry F))
    (hFc : ∀ ω, ContinuousOn (F ω) S) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ x ∈ S, eLpNorm (fun ω ↦ F ω x) (ENNReal.ofReal q) μ ≤ B) :
    eLpNorm (fun ω ↦ ⨍ x in S, |F ω x| ∂ν) (ENNReal.ofReal q) μ ≤ B := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqne := (ENNReal.ofReal_pos.2 hq0).ne'
  let A (ω : Ω) := ⨍ x in S, |F ω x| ∂ν
  have hA : Measurable A := by
    have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
    simp only [A, setAverage_eq, smul_eq_mul]
    exact (continuous_abs.measurable.comp hF).stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hFq : Measurable (fun t : Ω × X ↦ ‖F t.1 t.2‖ₑ ^ q) := hF.enorm.pow_const _
  have hJ (ω : Ω) : ‖A ω‖ₑ ^ q ≤ (ν S)⁻¹ * ∫⁻ x in S, ‖F ω x‖ₑ ^ q ∂ν := by
    have hcont := Real.continuous_rpow_const hq0.le
    have hi : IntegrableOn (fun x ↦ |F ω x|) S ν :=
      (hFc ω).abs.integrableOn_compact hS
    have hiq : IntegrableOn (fun x ↦ |F ω x| ^ q) S ν :=
      (hcont.comp_continuousOn (hFc ω).abs).integrableOn_compact hS
    have h := (convexOn_rpow hq).map_set_average_le hcont.continuousOn isClosed_Ici
      hS0 hS.measure_lt_top.ne (Filter.Eventually.of_forall fun x ↦ abs_nonneg (F ω x)) hi hiq
    have hA0 : 0 ≤ A ω := by
      rw [show A ω = _ from setAverage_eq _ _ _]
      exact smul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
    calc
      ‖A ω‖ₑ ^ q = ENNReal.ofReal (A ω ^ q) := by
        rw [Real.enorm_eq_ofReal hA0, ENNReal.ofReal_rpow_of_nonneg hA0 hq0.le]
      _ ≤ ENNReal.ofReal (⨍ x in S, |F ω x| ^ q ∂ν) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
          Measure.real, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hS0 hS.measure_lt_top.ne),
          ENNReal.ofReal_toReal hS.measure_lt_top.ne,
          ofReal_integral_eq_lintegral_ofReal hiq
            (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (F ω x)) _)]
        congr 1
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← Real.enorm_eq_ofReal_abs]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqne ENNReal.ofReal_ne_top hA.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hpow (x : X) (hx : x ∈ S) : (∫⁻ ω, ‖F ω x‖ₑ ^ q ∂μ) ≤ B ^ q := by
    have hfx : Measurable (fun ω : Ω ↦ F ω x) := hF.comp (measurable_id.prodMk measurable_const)
    have hxB := ENNReal.rpow_le_rpow (hB x hx) hq0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqne ENNReal.ofReal_ne_top hfx.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne',
      ENNReal.rpow_one] at hxB
    exact hxB
  have houter : (∫⁻ ω, ‖A ω‖ₑ ^ q ∂μ) ≤ B ^ q := calc
    _ ≤ ∫⁻ ω, (ν S)⁻¹ * ∫⁻ x in S, ‖F ω x‖ₑ ^ q ∂ν ∂μ := lintegral_mono hJ
    _ = (ν S)⁻¹ * ∫⁻ x in S, ∫⁻ ω, ‖F ω x‖ₑ ^ q ∂μ ∂ν := by
      have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
      rw [lintegral_const_mul _ (hFq.lintegral_prod_right' (ν := ν.restrict S)),
        lintegral_lintegral_swap (μ := μ) (ν := ν.restrict S)
          (f := fun ω x ↦ ‖F ω x‖ₑ ^ q) hFq.aemeasurable]
    _ ≤ (ν S)⁻¹ * (B ^ q * ν S) := by
      apply mul_le_mul_right _ _
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hSm hpow
    _ = B ^ q := by
      rw [mul_comm (B ^ q), ← mul_assoc, ENNReal.inv_mul_cancel hS0 hS.measure_lt_top.ne, one_mul]
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow houter (by positivity : 0 ≤ 1 / q)

/-- Equation (3.29).
The moments of the two observations are controlled by the largest point-value moment
in the observation window. -/
theorem observation_eLpNorm_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℤ) (z y e' υ : Vec (d + 1)) (r : ℝ),
      n + 2 ≤ m →
      (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) → υ ∈ cube 0 0 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (u : Ω → H1Function (cube z m)),
        (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
        Measurable (fun t : Ω × Vec (d + 1) ↦ (u t.1).toFun t.2) →
        ∀ q : ℝ, 1 ≤ q →
          max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad))
            (ENNReal.ofReal q) μ)
            (eLpNorm (fun ω ↦ (u ω).toFun (y + (3 : ℝ) ^ n • υ + r • e') -
              (u ω).toFun (y + (3 : ℝ) ^ n • υ)) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
            ⨆ x : Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n),
              eLpNorm (fun ω ↦ (u ω).toFun x) (ENNReal.ofReal q) μ := by
  obtain ⟨C, hC, hpair⟩ := observation_boundary_pairing d
  refine ⟨3 * C, by positivity, ?_⟩
  intro n m z y e' υ r hm hz hy hyz he hr hr' hυ Ω _ μ _ u hu hU q hq
  let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
  let B := ⨆ x : K, eLpNorm (fun ω ↦ (u ω).toFun x) (ENNReal.ofReal q) μ
  let a := fun j : Fin (d + 1) ↦ y j - (3 : ℝ) ^ n / 2
  let b := fun j : Fin (d + 1) ↦ y j + (3 : ℝ) ^ n / 2
  let S (i : Fin (d + 1)) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let V := ((3 : ℝ) ^ n) ^ d
  let P (i : Fin (d + 1)) (t : ℝ) (ω : Ω) :=
    ⨍ x in S i, |(u ω).toFun (i.insertNth t x)| ∂volume
  let G (ω : Ω) := cubeBoundaryAverage y n (fun x ↦ |(u ω).toFun x|)
  let x₀ := y + (3 : ℝ) ^ n • υ
  let x₁ := x₀ + r • e'
  let f₀ (ω : Ω) := (u ω).toFun x₀
  let f₁ (ω : Ω) := (u ω).toFun x₁
  have hq' := ENNReal.one_le_ofReal.2 hq
  have hgeo := observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
  have hsub : cube z (m - 1) ⊆ cube z m := by
    rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hbox : Set.Icc a b ⊆ K :=
    (closedBox_subset_observationBall y n).trans Metric.ball_subset_closedBall
  have hab (i : Fin (d + 1)) : a i ≤ b i := by
    dsimp [a, b]; linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) n]
  have hV (i : Fin (d + 1)) : (volume (S i)).toReal = V := observation_face_volume y n i
  have hB (x : Vec (d + 1)) (hx : x ∈ K) :
      eLpNorm (fun ω ↦ (u ω).toFun x) (ENNReal.ofReal q) μ ≤ B := le_iSup_of_le ⟨x, hx⟩ le_rfl
  have hface (i : Fin (d + 1)) (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) :
      eLpNorm (P i t) (ENNReal.ofReal q) μ ≤ B := by
    have hT := observation_continuous_insertNth_real i t
    have hmap := observation_face_mapsTo_box a b i ht |>.mono_right hbox
    apply eLpNorm_observation_face μ volume isCompact_Icc isClosed_Icc.measurableSet
      (fun h ↦ (show 0 < V by positivity).ne' ((hV i).symm.trans (by rw [h, ENNReal.toReal_zero])))
    · exact hU.comp (measurable_fst.prodMk (hT.measurable.comp measurable_snd))
    · exact fun ω ↦ (hu ω).comp hT.continuousOn (hmap.mono_right (hgeo.1.trans hsub))
    · exact hq
    · exact fun x hx ↦ hB _ (hmap hx)
  let c : ℝ := (2 * (d + 1 : ℝ))⁻¹
  have hG : G = c • ∑ i, (P i (a i) + P i (b i)) := by
    funext ω
    have hPi (i : Fin (d + 1)) (t : ℝ) :
        (∫ x in S i, |(u ω).toFun (i.insertNth t x)|) = V * P i t ω := by
      dsimp only [P]
      rw [setAverage_eq, Measure.real, hV, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : V ≠ 0), one_mul]
    simp only [G, cubeBoundaryAverage, c, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
    change (∑ i, ((∫ x in S i, _) + ∫ x in S i, _)) / (2 * (d + 1 : ℝ) * V) = _
    simp_rw [hPi, ← mul_add, ← Finset.mul_sum]
    set T : ℝ := ∑ i, (P i (a i) ω + P i (b i) ω)
    change V * T / (2 * (d + 1 : ℝ) * V) = (2 * (d + 1 : ℝ))⁻¹ * T
    field_simp
    exact mul_div_cancel_left₀ T (by positivity)
  have hG' : eLpNorm G (ENNReal.ofReal q) μ ≤ B := by
    rw [hG, eLpNorm_const_smul]
    calc
      _ ≤ ‖c‖ₑ * ∑ i, eLpNorm (P i (a i) + P i (b i)) (ENNReal.ofReal q) μ :=
        mul_le_mul_right (eLpNorm_sum_le hq') _
      _ ≤ ‖c‖ₑ * ∑ _i : Fin (d + 1), (B + B) := by
        gcongr with i
        exact (eLpNorm_add_le hq').trans
          (add_le_add (hface i _ ⟨le_rfl, hab i⟩) (hface i _ ⟨hab i, le_rfl⟩))
      _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← two_mul, Real.enorm_eq_ofReal (by positivity : 0 ≤ c), ← mul_assoc, ← mul_assoc]
        have hc : ENNReal.ofReal c * (d + 1 : ℕ) * 2 = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          rw [show c * ((d + 1 : ℕ) : ℝ) * 2 = 1 by dsimp [c]; push_cast; field_simp,
            ENNReal.ofReal_one]
        rw [hc, one_mul]
  have hf₀ : Measurable f₀ := hU.comp (measurable_id.prodMk measurable_const)
  have hf₁ : Measurable f₁ := hU.comp (measurable_id.prodMk measurable_const)
  let D := C * (3 : ℝ) ^ (-n)
  let W := G + (fun ω ↦ |f₁ ω|) + (fun ω ↦ |f₀ ω|)
  have hW : eLpNorm (D • W) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (3 * C * (3 : ℝ) ^ (-n)) * B := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ D)]
    have h₀ : eLpNorm (fun ω ↦ |f₀ ω|) (ENNReal.ofReal q) μ ≤ B := by
      simp only [← Real.norm_eq_abs, eLpNorm_norm _ hf₀.aestronglyMeasurable]
      exact hB _ hgeo.2.2.1
    have h₁ : eLpNorm (fun ω ↦ |f₁ ω|) (ENNReal.ofReal q) μ ≤ B := by
      simp only [← Real.norm_eq_abs, eLpNorm_norm _ hf₁.aestronglyMeasurable]
      exact hB _ hgeo.2.2.2
    calc
      _ ≤ ENNReal.ofReal D * (B + B + B) := mul_le_mul_right
        ((eLpNorm_add_le hq').trans (add_le_add ((eLpNorm_add_le hq').trans (add_le_add hG' h₁)) h₀)) _
      _ = _ := by
        have hthree : B + B + B = 3 * B := by
          calc
            _ = 2 * B + 1 * B := by rw [two_mul, one_mul]
            _ = _ := by rw [← add_mul]; norm_num
        rw [hthree,
          ← mul_assoc, mul_comm (ENNReal.ofReal D), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [D]
        ring
  have hp (ω : Ω) := hpair n m z y e' υ r hm hz hy hyz he hr hr' hυ (u ω) (hu ω) 0
  have hr0 : 0 < r := (zpow_pos (by norm_num) _).trans hr
  apply max_le
  · have hmgrad : Measurable (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) := by
      apply Finset.measurable_sum
      intro i _
      have hi (t : ℝ) : Measurable (fun ω ↦ ∫ x in S i, (u ω).toFun (i.insertNth t x)) := by
        have : IsFiniteMeasure (volume.restrict (S i)) :=
          isFiniteMeasure_restrict.2 (isCompact_Icc.measure_lt_top).ne
        exact (hU.comp (measurable_fst.prodMk ((observation_continuous_insertNth_real i t).measurable.comp
          measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
      have heq : (fun ω ↦ volumeAverageVec (cube y n) (u ω).grad i) =
          fun ω ↦ ((3 : ℝ) ^ n) ^ (-(Int.ofNat (d + 1))) *
            ((∫ x in S i, (u ω).toFun (i.insertNth (b i) x)) -
              ∫ x in S i, (u ω).toFun (i.insertNth (a i) x)) :=
        funext fun ω ↦ cubeAverage_grad_eq_faces y n (u ω) (hu ω) (hgeo.1.trans hsub) i
      simp_rw [congrFun heq]
      exact (((hi (b i)).sub (hi (a i))).const_mul
        (((3 : ℝ) ^ n) ^ (-(Int.ofNat (d + 1))))).const_mul (e' i)
    exact (eLpNorm_mono_real hmgrad.aestronglyMeasurable
      (fun ω ↦ by
        simpa only [Real.norm_eq_abs, D, W, G, f₀, f₁, x₀, x₁, sub_zero, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] using le_trans (le_max_left _ _) (hp ω))).trans hW
  · have heq : eLpNorm (r⁻¹ • (f₁ - f₀)) (ENNReal.ofReal q) μ =
        eLpNorm (f₁ - f₀) (ENNReal.ofReal q) μ / ENNReal.ofReal r := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hr0.le),
        ENNReal.ofReal_inv_of_pos hr0, div_eq_mul_inv, mul_comm]
    change eLpNorm (f₁ - f₀) (ENNReal.ofReal q) μ / ENNReal.ofReal r ≤ _
    rw [← heq]
    exact (eLpNorm_mono_real ((hf₁.sub hf₀).const_smul r⁻¹).aestronglyMeasurable
      (fun ω ↦ by
        simpa only [Real.norm_eq_abs, D, W, G, f₀, f₁, x₀, x₁, sub_zero, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hr0.le), div_eq_inv_mul]
          using le_trans (le_max_right _ _) (hp ω))).trans hW

end AZCondensed.Model
