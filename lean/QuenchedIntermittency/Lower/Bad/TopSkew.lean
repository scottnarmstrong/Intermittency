module

public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Exports.ShellSets
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Shells.Tails
import IntermittentField.Exponents.Joining.Chain.Event
import Mathlib.MeasureTheory.Integral.MeanInequalities
import AnomalousScaling.Weighted.Shells.Measurability
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Projections.ShellWeights
import Mathlib.Probability.Independence.Integration

/-! # The failure tail for the top skew test

For Step 3 (sections/05-lower.tex:28), the geometric shell weights have
row and column sums at most one. Cauchy–Schwarz bounds the sum of the
squared window gauges, and independence gives the exponential estimate.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.TwoLevel IntermittentField
open scoped Classical ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d T : ℕ}

private theorem qilowB_measurable_shell_size (γ : ℝ) (k : ℤ)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    Measurable (fun j : ShellField d ↦ exprojShellSize γ U k (fun _ ↦ j)) := by
  have hsup {f : ShellField d → Vec d → ℝ} (hc : ∀ j, Continuous (f j))
      (hn : ∀ j x, 0 ≤ f j x) (hm : ∀ x, Continuous (fun j ↦ f j x)) :
      Measurable (fun j ↦ sSup (f j '' U)) :=
    shellMeasurable_sSup hc hn (fun j ↦
      (hU.isCompact_closure.bddAbove_image (hc j).continuousOn).mono
        (Set.image_mono subset_closure)) (fun x _ ↦ (hm x).measurable)
  unfold exprojShellSize
  exact measurable_const.mul
    (((hsup (fun j ↦ matrixDerivativeNorm_continuous.comp j.deriv.continuous)
      (fun _ _ ↦ matrixDerivativeNorm_nonneg _)
      (fun x ↦ matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x))).const_mul _).add
      ((hsup (fun j ↦ matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous)
        (fun _ _ ↦ matrixSecondDerivativeNorm_nonneg _)
        (fun x ↦ matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv x))).const_mul _))

private theorem qilowB_col_sum {γ : ℝ} (hγ : γ ≤ 1 / 4) {s : Fin T → ℤ}
    (hs : Function.Injective s) (k : ℤ) :
    ∑ t : Fin T, (if s t < k then (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - s t))) else 0) ≤ 1 := by
  classical
  let S := (Finset.univ : Finset (Fin T)).filter fun t ↦ s t < k
  let e (t : Fin T) := -s t
  let w (a : ℤ) : ℝ := (3 : ℝ) ^ (-((1 - γ) * ((a : ℝ) - (-k : ℤ))))
  have he : Function.Injective e := neg_injective.comp hs
  have hsub : S.image e ⊆ Finset.Ioc (-k) (∑ t : Fin T, |s t|) := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
    have hlt := (Finset.mem_filter.1 ht).2
    have hle : |s t| ≤ ∑ j : Fin T, |s j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ t)
    exact Finset.mem_Ioc.2 ⟨by dsimp [e]; omega, (neg_le_abs _).trans hle⟩
  calc
    _ = ∑ t ∈ S, w (e t) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [w, e]
      push_cast
      congr 2
      ring
    _ = ∑ a ∈ S.image e, w a := (Finset.sum_image (fun _ _ _ _ h ↦ he h)).symm
    _ ≤ ∑ a ∈ Finset.Ioc (-k) (∑ t : Fin T, |s t|), w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ Real.rpow_nonneg (by norm_num) _)
    _ ≤ 1 := shellWeights_sum_le_one hγ _ _

private theorem qilowB_skew_discount (M : ABKModel d) (x₀ : Vec d)
    {m l : ℤ} (hm : l + 2 ≤ m) (z : Fin d → ℤ)
    (hsub : ∀ k > l + 2, cube (latticePt l z) (l + 2) ⊆ cube x₀ (k + 1))
    (ω : ℤ → ShellField d) :
    lowSkewTop M ω m l z ≤ ENNReal.ofReal
      ((d : ℝ) ^ (3 / 2 : ℝ) * ∑ k ∈ Finset.Ioc (l + 2) m,
        (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - (l + 2 : ℤ)))) *
          exprojShellSize M.gamma (cube x₀ (k + 1)) k ω) := by
  let U := cube (latticePt l z) (l + 2)
  have hU := isOpenBoundedConvexDomain_rotCube
    (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (latticePt l z) (l + 2)
  rw [compare_rotCube_one] at hU
  have h := exproj_skewSize_discount_le (by norm_num : (0 : ℝ) < 1) M.gamma hm
    hU.1.measurableSet (cube_isDomain (latticePt l z) (l + 2)).2.1 hU.2.2 ω
  have hband : (fun y ↦ cutoffSum m ω y - cutoffSum (l + 2) ω y) = shellBand ω (l + 2) m := rfl
  unfold lowSkewTop
  rw [hband]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp only [inv_one, one_mul]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : (3 : ℝ) ^ (-M.gamma * ((l + 2 : ℤ) : ℝ)) *
      (3 : ℝ) ^ (M.gamma * ((l + 2 : ℤ) : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    rw [show -M.gamma * ((l + 2 : ℤ) : ℝ) + M.gamma * ((l + 2 : ℤ) : ℝ) = 0 by ring,
      Real.rpow_zero]
  rw [mul_assoc, ← mul_assoc ((3 : ℝ) ^ _), hcancel, one_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
  have hku := hsub k (Finset.mem_Ioc.1 hk).1
  have hmono (f : Vec d → ℝ) (hc : Continuous f) (hn : ∀ y, 0 ≤ f y) :
      sSup (f '' U) ≤ sSup (f '' cube x₀ (k + 1)) := by
    have hb := (((cube_isDomain x₀ (k + 1)).2.1).isCompact_closure.bddAbove_image hc.continuousOn).mono
      (Set.image_mono subset_closure)
    refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact le_csSup hb (Set.mem_image_of_mem _ (hku hx))
    · rintro _ ⟨x, _, rfl⟩
      exact hn x
  simp only [Int.cast_sub, neg_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
  unfold exprojShellSize
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hmono _ ?_ ?_) (by positivity))
    (mul_le_mul_of_nonneg_left (hmono _ ?_ ?_) (by positivity))) (by positivity)
  · exact matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous
  · exact fun _ ↦ matrixDerivativeNorm_nonneg _
  · exact matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous
  · exact fun _ ↦ matrixSecondDerivativeNorm_nonneg _

private theorem qilowB_gaussian_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hX : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X i ω ^ 2)) ∂μ ≤ 2)
    (K : Finset ι) (w : ι → ℝ) (hw₀ : ∀ i ∈ K, 0 ≤ w i) (hw₁ : ∀ i ∈ K, w i ≤ 1) (R : ℝ) :
    μ {ω | R ≤ ∑ k ∈ K, w k * X k ω ^ 2} ≤
      (2 : ℝ≥0∞) ^ (∑ k ∈ K, w k) * ENNReal.ofReal (Real.exp (-(c * R))) := by
  let F (i : ι) (ω : Ω) := ENNReal.ofReal (Real.exp (c * (w i * X i ω ^ 2)))
  let G (ω : Ω) := ∏ k ∈ K, F k ω
  let a := ENNReal.ofReal (Real.exp (c * R))
  have hf (i : ι) : Measurable (fun q : ℝ ↦ ENNReal.ofReal (Real.exp (c * (w i * q ^ 2)))) := by
    fun_prop
  have hF (i : ι) : Measurable (F i) := (hf i).comp (hm i)
  have hG : Measurable G := Finset.measurable_prod K fun k _ ↦ hF k
  have hsub : {ω | R ≤ ∑ k ∈ K, w k * X k ω ^ 2} ⊆ {ω | a ≤ G ω} := by
    intro ω hω
    change a ≤ G ω
    have hprod : G ω = ENNReal.ofReal (Real.exp (c * ∑ k ∈ K, w k * X k ω ^ 2)) := by
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    rw [hprod]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hc.le))
  have hmoment (i : ι) (hwi : 0 ≤ w i) (hwio : w i ≤ 1) :
      ∫⁻ ω, F i ω ∂μ ≤ (2 : ℝ≥0∞) ^ w i := by
    rcases hwi.eq_or_lt with h | h
    · simp [F, ← h]
    rcases hwio.eq_or_lt with h' | h'
    · simpa only [F, h', one_mul, ENNReal.rpow_one] using hX i
    let S (ω : Ω) := ENNReal.ofReal (Real.exp (c * X i ω ^ 2))
    have hS : Measurable S := ((hm i).pow_const 2 |>.const_mul c).exp.ennreal_ofReal
    have hp := Real.HolderConjugate.inv_one_sub_inv h h'
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
      (f := fun ω ↦ S ω ^ w i) (g := fun _ ↦ 1)
      (hS.pow_const _).aemeasurable aemeasurable_const
    have he (ω : Ω) : F i ω = S ω ^ w i := by
      dsimp only [F, S]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hwi, ← Real.exp_mul]
      congr 2
      ring
    simp only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul, mul_inv_cancel₀ h.ne',
      ENNReal.rpow_one, one_div, inv_inv, ENNReal.one_rpow, lintegral_one, measure_univ] at hH
    simp_rw [he]
    exact hH.trans (ENNReal.rpow_le_rpow (hX i) hwi)
  have hmean : ∫⁻ ω, G ω ∂μ ≤ (2 : ℝ≥0∞) ^ (∑ k ∈ K, w k) := by
    unfold G
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun K F (hi.comp (fun i q ↦
      ENNReal.ofReal (Real.exp (c * (w i * q ^ 2)))) hf) hF]
    refine (Finset.prod_le_prod fun i hi' ↦ hmoment i (hw₀ i hi') (hw₁ i hi')).trans_eq ?_
    have hprod (S : Finset ι) : (2 : ℝ≥0∞) ^ (∑ k ∈ S, w k) = ∏ i ∈ S, (2 : ℝ≥0∞) ^ w i := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons i S hi ih => rw [Finset.sum_cons, Finset.prod_cons,
          ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ih]
    exact (hprod K).symm
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hG.aemeasurable
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right hmean _

/-- The probability that (T2) fails on more than T/20 distinct scales
is at most 3⁻²ᵀ. Each selected cell contains the base centre, as in
sections/05-lower.tex:28. -/
theorem qilowB_top_skew {d : ℕ} [NeZero d] :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d), M.gamma ≤ γ₀ →
    ∀ {T : ℕ} (l : Fin T → ℤ) (z : Fin T → Fin d → ℤ) (x₀ : Vec d) (m : ℤ),
      Function.Injective l → (∀ t, l t + 2 ≤ m) →
      (∀ t, x₀ ∈ cube (latticePt (l t) (z t)) (l t)) →
      M.P.toMeasure {ω | T < 20 * (Finset.univ.filter fun t : Fin T ↦
        ¬ LowTopSkew M ω m (l t) (z t)).card} ≤ (1 / 9) ^ T := by
  classical
  obtain ⟨c, hc, -, HC⟩ := AnomalousScaling.Exports.shellSeries_gaussian_of_diam_le d
    (C₀ := 9 * Real.sqrt d) (by positivity)
  let B : ℝ := (d : ℝ) ^ (3 / 2 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos d)) _
  let b := c / (360 * B ^ 2)
  have hb : 0 < b := by positivity
  refine ⟨b ^ 4, pow_pos hb _, ?_⟩
  intro M hγ T l z x₀ m hl hm hx₀
  have hgeom (t : Fin T) (k : ℤ) (hk : l t + 2 < k) :
      cube (latticePt (l t) (z t)) (l t + 2) ⊆ cube x₀ (k + 1) := by
    intro x hx
    have hc := (mem_cube_iff_norm_sub_lt.1 (hx₀ t))
    rw [mem_cube_iff_norm_sub_lt] at hx ⊢
    rw [norm_sub_rev] at hc
    have htri := norm_sub_le_norm_sub_add_norm_sub x (latticePt (l t) (z t)) x₀
    have h₁ : (3 : ℝ) ^ l t ≤ 3 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : (3 : ℝ) ^ (l t + 2) ≤ 3 ^ k := zpow_le_zpow_right₀ (by norm_num) hk.le
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith only [htri, hc, hx, h₁, h₂, zpow_pos (by norm_num : (0 : ℝ) < 3) k]
  let s (t : Fin T) := l t + 2
  let K := (Finset.univ : Finset (Fin T)).biUnion fun t ↦ Finset.Ioc (s t) m
  let w (t : Fin T) (k : ℤ) : ℝ :=
    if s t < k then (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - s t))) else 0
  let X (k : ℤ) (ω : ℤ → ShellField d) := exprojShellSize M.gamma (cube x₀ (k + 1)) k ω
  have hw (t : Fin T) (k : ℤ) : 0 ≤ w t k :=
    ite_nonneg (Real.rpow_nonneg (by norm_num) _) le_rfl
  have hI (t : Fin T) : Finset.Ioc (s t) m ⊆ K :=
    fun k hk ↦ Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, hk⟩
  have hK (k : ℤ) (hk : k ∈ K) : k ≤ m := by
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hk
    exact (Finset.mem_Ioc.1 ht).2
  have hfilter (t : Fin T) : K.filter (fun k ↦ s t < k) = Finset.Ioc (s t) m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2, hK k h.1⟩, fun h ↦ ⟨hI t (Finset.mem_Ioc.2 h), h.1⟩⟩
  have hrow (t : Fin T) : ∑ k ∈ K, w t k ≤ 1 := by
    simp only [w, ← Finset.sum_filter, hfilter]
    exact shellWeights_sum_le_one M.shellPrefix.gamma_le_quarter _ _
  have hcol (k : ℤ) : ∑ t : Fin T, w t k ≤ 1 :=
    qilowB_col_sum M.shellPrefix.gamma_le_quarter (fun _ _ h ↦ hl (add_right_cancel h)) k
  let Y (t : Fin T) (ω : ℤ → ShellField d) := ∑ k ∈ K, w t k * X k ω
  have hY (t : Fin T) (ω : ℤ → ShellField d) : 0 ≤ Y t ω :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw t k) (exproj_shellSize_nonneg _ _ _ _)
  have hdisc (t : Fin T) (ω : ℤ → ShellField d) :
      lowSkewTop M ω m (l t) (z t) ≤ ENNReal.ofReal (B * Y t ω) := by
    refine (qilowB_skew_discount M x₀ (hm t) (z t) (hgeom t) ω).trans_eq ?_
    simp only [Y, w, ite_mul, zero_mul, ← Finset.sum_filter, hfilter, B, s, X]
  let a := M.gamma ^ (-(1 / 8 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos M.shellPrefix.gamma_pos _
  let W (k : ℤ) := ∑ t : Fin T, w t k
  have hW₀ (k : ℤ) : 0 ≤ W k := Finset.sum_nonneg fun t _ ↦ hw t k
  let R : ℝ := (T : ℝ) * a ^ 2 / (20 * B ^ 2)
  have hsub : {ω | T < 20 * (Finset.univ.filter fun t : Fin T ↦
      ¬ LowTopSkew M ω m (l t) (z t)).card} ⊆ {ω | R ≤ ∑ k ∈ K, W k * X k ω ^ 2} := by
    intro ω hω
    let J := Finset.univ.filter fun t : Fin T ↦ ¬ LowTopSkew M ω m (l t) (z t)
    have hfail (t : Fin T) (ht : t ∈ J) : a ≤ B * Y t ω := by
      have hh : ENNReal.ofReal a < lowSkewTop M ω m (l t) (z t) :=
        lt_of_not_ge (Finset.mem_filter.1 ht).2
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le (hY t ω))).1
        ((hh.trans_le (hdisc t ω)).le)
    have hcount : (T : ℝ) ≤ 20 * J.card := by
      exact_mod_cast (show T ≤ 20 * J.card from (show T < 20 * J.card from hω).le)
    have hsq (t : Fin T) :
        Y t ω ^ 2 ≤ ∑ k ∈ K, w t k * X k ω ^ 2 := by
      have hn (k : ℤ) : 0 ≤ w t k * X k ω ^ 2 := mul_nonneg (hw t k) (sq_nonneg _)
      exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul K
        (fun k _ ↦ hw t k) (fun k _ ↦ hn k)
        (fun k _ ↦ by rw [mul_pow]; ring_nf; exact le_rfl)).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg fun k _ ↦ hn k) (hrow t))
    have htotal : ∑ t : Fin T, Y t ω ^ 2 ≤ ∑ k ∈ K, W k * X k ω ^ 2 := by
      refine (Finset.sum_le_sum fun t _ ↦ hsq t).trans ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rfl
    change R ≤ _
    rw [div_le_iff₀ (by positivity : 0 < 20 * B ^ 2)]
    calc
      (T : ℝ) * a ^ 2 ≤ (20 * J.card) * a ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = 20 * ∑ t ∈ J, a ^ 2 := by simp [mul_assoc, nsmul_eq_mul]
      _ ≤ 20 * ∑ t ∈ J, (B * Y t ω) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
          pow_le_pow_left₀ ha.le (hfail t ht) 2) (by norm_num)
      _ = (∑ t ∈ J, Y t ω ^ 2) * (20 * B ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        ring
      _ ≤ (∑ k ∈ K, W k * X k ω ^ 2) * (20 * B ^ 2) :=
        mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          (fun t _ _ ↦ sq_nonneg (Y t ω))).trans htotal) (by positivity)
  let f (k : ℤ) (j : ShellField d) := exprojShellSize M.gamma (cube x₀ (k + 1)) k (fun _ ↦ j)
  have hf (k : ℤ) : Measurable (f k) :=
    qilowB_measurable_shell_size M.gamma k (cube_isDomain x₀ (k + 1)).2.1
  have hFm (k : ℤ) : Measurable (X k) := (hf k).comp (measurable_pi_apply k)
  have hFi : iIndepFun X M.P.toMeasure := M.shellPrefix.independent.comp f hf
  have hF (k : ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X k ω ^ 2)) ∂M.P.toMeasure ≤ 2 := by
    let k₀ : {j : ℤ // k - 1 < j} := ⟨k, by omega⟩
    let α : {j : ℤ // k - 1 < j} → ℝ := fun j ↦ if j = k₀ then 1 else 0
    have hα : Summable α := summable_of_ne_finset_zero (s := {k₀}) fun j hj ↦ by
      simp only [α, ite_eq_right (show j ≠ k₀ from fun h ↦ hj (h ▸ Finset.mem_singleton_self _))]
    have hsum : ∑' j, α j = 1 := by simp [α]
    have hdiam (x : Vec d) (hx : x ∈ cube x₀ (k + 1)) (y : Vec d) (hy : y ∈ cube x₀ (k + 1)) :
        vecNorm (x - y) ≤ 9 * Real.sqrt d * (3 : ℝ) ^ (k - 1) := by
      have h := vecNorm_sub_le_of_mem_cube x₀ (k + 1) hx hy
      rw [show k + 1 = k - 1 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at h
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    obtain ⟨-, H, -⟩ := HC M (k - 1) (cube x₀ (k + 1)) hdiam α
      (fun j ↦ ite_nonneg zero_le_one le_rfl) hα hsum.le
    simpa [α, X, exprojShellSize, k₀, ite_mul] using H
  refine (measure_mono hsub).trans ((qilowB_gaussian_sum hc X hFm hFi hF K W (fun k _ ↦ hW₀ k) (fun k _ ↦ hcol k) R).trans ?_)
  have ha2 : b⁻¹ ≤ a ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast M.shellPrefix.gamma_pos.le]
    norm_num
    have hb' : (b ^ 4 : ℝ) ^ (-(1 / 4 : ℝ)) = b⁻¹ := by
      rw [← Real.rpow_natCast_mul hb.le]
      norm_num [Real.rpow_neg_one]
    rw [← hb']
    exact Real.rpow_le_rpow_of_nonpos M.shellPrefix.gamma_pos hγ (by norm_num)
  have hrate : (18 : ℝ) * T ≤ c * R := by
    have hcb : c * b⁻¹ = 360 * B ^ 2 := by dsimp [b]; field_simp
    dsimp [R]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 20 * B ^ 2), mul_left_comm]
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha2 hc.le) (Nat.cast_nonneg (α := ℝ) T), hcb]
  have hsum : ∑ k ∈ K, W k ≤ T := by
    unfold W
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hrow t).trans_eq (by simp)
  have hexp : Real.exp (-18) ≤ 1 / 18 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (18 : ℝ) ≤ 18 + 1).trans (Real.add_one_le_exp _))
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (T : ℝ) * ENNReal.ofReal (Real.exp ((T : ℝ) * (-18))) :=
      mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hsum)
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith only [hrate])))
    _ ≤ (1 / 9) ^ T := by
      rw [ENNReal.rpow_natCast, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _), ← mul_pow]
      apply pow_le_pow_left'
      calc
        _ ≤ 2 * ENNReal.ofReal (1 / 18) := mul_le_mul_right (ENNReal.ofReal_le_ofReal hexp) _
        _ = _ := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num [ENNReal.ofReal_div_of_pos]

end QuenchedIntermittency
