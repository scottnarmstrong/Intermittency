module

public import SpontaneousStochasticity.Interfaces.Reversal
import SpontaneousStochasticity.Reversal.Moments
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.Reversal.RadialMoment
import SpontaneousStochasticity.Reversal.WeakExpectation
import Homogenization.Ambient.BlockMatrix
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Fixed-order estimates and polarization of the second moment -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

private theorem reversal_axis_dot {d : ℕ} (i : Fin d) (x : Vec d) :
    vecDot (Pi.single i (1 : ℝ)) x = x i :=
  vecDot_single_left i x

private theorem reversal_axis_unit {d : ℕ} (i : Fin d) :
    euclideanNorm (Pi.single i (1 : ℝ)) = 1 := by
  unfold euclideanNorm vecNormSq
  rw [reversal_axis_dot, Pi.single_eq_same, Real.sqrt_one]

private noncomputable def reversal_pair_direction {d : ℕ} (i k : Fin d) (a : ℝ) : Vec d :=
  (Real.sqrt 2)⁻¹ • (Pi.single i 1 + a • Pi.single k 1)

private theorem reversal_pair_dot {d : ℕ} (i k : Fin d) (a : ℝ) (x : Vec d) :
    vecDot (reversal_pair_direction i k a) x = (Real.sqrt 2)⁻¹ * (x i + a * x k) := by
  rw [reversal_pair_direction, vecDot_smul_left, vecDot_add_left, vecDot_smul_left,
    reversal_axis_dot, reversal_axis_dot]

private theorem reversal_pair_unit {d : ℕ} {i k : Fin d} (hik : i ≠ k)
    {a : ℝ} (ha : a ^ (2 : ℕ) = 1) :
    euclideanNorm (reversal_pair_direction i k a) = 1 := by
  have hs : (Real.sqrt 2)⁻¹ ^ (2 : ℕ) = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  unfold euclideanNorm vecNormSq
  rw [reversal_pair_dot]
  have hi : reversal_pair_direction i k a i = (Real.sqrt 2)⁻¹ := by
    simp only [reversal_pair_direction, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hik, mul_zero, add_zero, mul_one]
  have hk : reversal_pair_direction i k a k = (Real.sqrt 2)⁻¹ * a := by
    simp only [reversal_pair_direction, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hik.symm, mul_one, zero_add]
  rw [hi, hk, show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + a * ((Real.sqrt 2)⁻¹ * a)) =
    (Real.sqrt 2)⁻¹ ^ (2 : ℕ) * (1 + a ^ (2 : ℕ)) by ring, hs, ha]
  norm_num

private theorem reversal_pair_polarize {d : ℕ} (i k : Fin d) (x : Vec d) :
    vecDot (reversal_pair_direction i k 1) x ^ (2 : ℕ) -
      vecDot (reversal_pair_direction i k (-1)) x ^ (2 : ℕ) = 2 * (x i * x k) := by
  have hs : (Real.sqrt 2)⁻¹ ^ (2 : ℕ) = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [reversal_pair_dot, reversal_pair_dot, mul_pow, mul_pow, hs]
  ring

private theorem reversal_eLpNorm_nonneg {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} (hf : AEStronglyMeasurable f μ) (h0 : ∀ j, 0 ≤ f j)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ j, ENNReal.ofReal (f j) ^ p ∂μ) ^ p⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]
  congr 1
  exact lintegral_congr fun j => by rw [Real.enorm_eq_ofReal (h0 j)]

private theorem reversal_eLpNorm_abs {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ j, ENNReal.ofReal |f j| ^ p ∂μ) ^ p⁻¹ := by
  rw [← eLpNorm_norm _ hf.aestronglyMeasurable]
  exact reversal_eLpNorm_nonneg hf.norm.aestronglyMeasurable (fun _ => abs_nonneg _) hp

private theorem reversal_frobenius_le_sum_abs {d : ℕ} (M : Mat d) :
    Real.sqrt (∑ i, ∑ k, (M i k) ^ (2 : ℕ)) ≤ ∑ z : Fin d × Fin d, |M z.1 z.2| := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := (Finset.univ : Finset (Fin d × Fin d))) (f := fun z => |M z.1 z.2|) (fun _ _ => abs_nonneg _)
  simp_rw [sq_abs] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private theorem reversal_integrable_outer {d : ℕ} (Q : PathLaw d) (s : ℝ≥0)
    (h : Integrable (fun w => euclideanNorm (w s) ^ (2 : ℕ)) Q.toMeasure) :
    Integrable (fun w => Matrix.vecMulVec (w s) (w s)) Q.toMeasure := by
  apply Integrable.of_eval
  intro i
  apply Integrable.of_eval
  intro k
  have hm : Continuous (fun w : ContinuousPath (Vec d) => w s i * w s k) :=
    ((continuous_apply i).comp (ContinuousPath.continuous_eval s)).mul
      ((continuous_apply k).comp (ContinuousPath.continuous_eval s))
  refine h.mono' hm.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  change |w s i * w s k| ≤ euclideanNorm (w s) ^ (2 : ℕ)
  rw [abs_mul, pow_two]
  have hw : ‖w s‖ ≤ euclideanNorm (w s) :=
    Algsuperdiff.Section5.Support.norm_le_sqrt_vecNormSq _
  exact mul_le_mul ((norm_le_pi_norm _ i).trans hw) ((norm_le_pi_norm _ k).trans hw)
    (abs_nonneg _) (euclideanNorm_nonneg _)

private theorem reversal_fixed_log_factors {Λ p : ℝ} (hΛ : 1 ≤ Λ) (hp : p ≤ 4) :
    Real.sqrt (p + Λ) * Λ ^ (7 / 2 : ℝ) ≤ 3 * Λ ^ (4 : ℕ) ∧
    (Real.sqrt p + Real.sqrt Λ) * Λ ^ (4 : ℕ) ≤ 3 * Λ ^ (9 / 2 : ℝ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs : 1 ≤ Real.sqrt Λ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΛ
  have hsp : Real.sqrt p ≤ 2 := (Real.sqrt_le_sqrt hp).trans_eq
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num))
  have hspΛ : Real.sqrt (p + Λ) ≤ 3 * Real.sqrt Λ := by
    refine (Real.sqrt_le_sqrt (show p + Λ ≤ 9 * Λ by linarith)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
    rw [show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have h₁ : Real.sqrt Λ * Λ ^ (7 / 2 : ℝ) = Λ ^ (4 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hΛ0, ← Real.rpow_natCast]
    norm_num
  have h₂ : Real.sqrt Λ * Λ ^ (4 : ℕ) = Λ ^ (9 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hΛ0]
    norm_num
  constructor
  · rw [← h₁, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hspΛ (Real.rpow_nonneg hΛ0.le _)
  · rw [← h₂, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs, hsp]) (pow_nonneg hΛ0.le _)

/-- The finite-order quenched mean and full second-moment estimates (09-fixed-time.tex:330–336).
They follow directly from the proved inviscid moment estimates. -/
theorem limitMomentsFixedStmt_cond : Interfaces.Reversal.limitMomentsFixedStmt := by
  intro d hd cstar hcstar
  obtain ⟨g0, c, C, hc, hC, h⟩ := limitMomentsStmt_cond d hd cstar hcstar
  obtain ⟨delta, hdelta, horder⟩ := reversal_small_gamma_order hc (p := 4) (by norm_num)
  let gamma0 := min g0.1 delta
  have hg0 : 0 < gamma0 ∧ gamma0 ≤ (1 : ℝ) / 32 :=
    ⟨lt_min g0.2.1 hdelta, (min_le_left _ _).trans g0.2.2⟩
  let C' := 8 * C * ((d : ℝ) ^ (2 : ℕ) + 1)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨⟨gamma0, hg0⟩, C', hC', ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL hMeas μ negative s hs p hp hp4 Λ R b law outer
  have hγ : 0 < gamma ∧ gamma ≤ g0.1 := ⟨hgamma.1, hgamma.2.trans (min_le_left _ _)⟩
  have hpr : 4 ≤ c * gamma⁻¹ * Λ ^ (-6 : ℤ) := horder gamma hgamma.1 (hgamma.2.trans (min_le_right _ _))
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hR : 0 < R := by
    unfold R inviscidSpreadingLength
    exact Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos_of_pos (div_pos hcstar hg.1)) hs) _
  let Q (j : A) := L (Interfaces.Reversal.reversalSignedSample hL.1 negative j) 0
  have hQ : @Measurable _ _ inferInstance (borel (PathLaw d)) Q :=
    hMeas.comp ((measurable_reversalSignedSample hL.1 negative).prodMk measurable_const)
  let i₀ : Fin d := ⟨0, by omega⟩
  have H (e : Vec d) (he : euclideanNorm e = 1) (q : ℝ) (hq : 1 ≤ q) (hq4 : q ≤ 4) :=
    h gamma hγ P hP viscous hV A hAreg L hL hMeas negative s hs e he q hq (hq4.trans hpr)
  have h0 := H (Pi.single i₀ 1) (reversal_axis_unit i₀) 1 le_rfl (by norm_num)
  have hrad : (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (euclideanNorm (w s) ^ (2 : ℕ)) ∂(law j) ∂μ) < ⊤ := by
    have hpow (x : Vec d) : ENNReal.ofReal (euclideanNorm x) ^ (2 * (1 : ℝ)) =
        ENNReal.ofReal (euclideanNorm x ^ (2 : ℕ)) := by
      rw [mul_one, ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg _) (by norm_num), Real.rpow_two]
    have hbnd := h0.2.2.2
    simp_rw [hpow] at hbnd
    exact ((ENNReal.rpow_inv_le_iff (by norm_num : 0 < (2 : ℝ) * 1)).1 hbnd).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hnormCont : Continuous (fun w : ContinuousPath (Vec d) => euclideanNorm (w s) ^ (2 : ℕ)) := by
    unfold euclideanNorm vecNormSq vecDot
    exact ((Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i)))).comp (ContinuousPath.continuous_eval s)).pow _
  have hradMeas : Measurable (fun j : A =>
      ∫⁻ w, ENNReal.ofReal (euclideanNorm (w s) ^ (2 : ℕ)) ∂law j) :=
    (Measure.measurable_lintegral hnormCont.measurable.ennreal_ofReal).comp (measurable_reversal_toMeasure hQ)
  have houter : ∀ᵐ j : A ∂μ, Integrable outer (law j) := by
    filter_upwards [ae_lt_top hradMeas hrad.ne] with j hj
    exact reversal_integrable_outer (Q j) s
      ⟨hnormCont.measurable.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 hj⟩
  refine ⟨(h0.1.mono fun _ hj => hj.1).and houter, ?_, ?_⟩
  · let f (j : ShellSequence d) := ENNReal.ofReal (euclideanNorm (b j)) ^ (2 * p)
    have hfull : P.toMeasure.restrict A = P.toMeasure :=
      Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hL.2.1).2 hL.2.2.1)
    have hmap : μ.map ((↑) : A → ShellSequence d) = P.toMeasure :=
      (map_comap_subtype_coe hL.2.1 P.toMeasure).trans hfull
    change (∫⁻ j, f j ∂P.toMeasure) ^ (2 * p)⁻¹ ≤ _
    rw [← hmap, (MeasurableEmbedding.subtype_coe hL.2.1).lintegral_map]
    have hval (j : A) : b j.1 = ∫ w, w s ∂law j := by
      unfold b Interfaces.Reversal.quenchedOriginMean
      rw [ite_eq_right hs.ne', Subtype.val_injective.extend_apply]
    have hbound := (H (Pi.single i₀ 1) (reversal_axis_unit i₀) p hp hp4).2.2.1
    simp only [f, hval]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx := (reversal_fixed_log_factors hΛ hp4).1
    have hCcomp : 3 * C ≤ C' := by dsimp only [C']; nlinarith only [sq_nonneg (d : ℝ), hC]
    calc
      _ = C * Real.sqrt gamma * R * (Real.sqrt (p + Λ) * Λ ^ (7 / 2 : ℝ)) := by ring
      _ ≤ C * Real.sqrt gamma * R * (3 * Λ ^ (4 : ℕ)) := by gcongr
      _ = (3 * C) * Real.sqrt gamma * Λ ^ (4 : ℕ) * R := by ring
      _ ≤ _ := by gcongr
  · let E (e : Vec d) (j : A) := (∫ w, vecDot e (w s) ^ (2 : ℕ) ∂law j) - 2 * R ^ (2 : ℕ)
    let M (j : A) := (∫ w, outer w ∂law j) - (2 * R ^ (2 : ℕ)) • (1 : Mat d)
    let N (j : A) := Real.sqrt (∑ i, ∑ k, (M j i k) ^ (2 : ℕ))
    let D := C * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (4 : ℕ) * R ^ (2 : ℕ)
    let p' := ENNReal.ofReal p
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hp' : 1 ≤ p' := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    have hE (e : Vec d) : Measurable (E e) := by
      have he : Continuous (fun w : ContinuousPath (Vec d) => vecDot e (w s) ^ (2 : ℕ)) := by
        unfold vecDot
        exact ((continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).comp
          (ContinuousPath.continuous_eval s)).pow 2
      exact (measurable_reversal_expectation hQ he.measurable.stronglyMeasurable).measurable.sub_const _
    have hEB (e : Vec d) (he : euclideanNorm e = 1) : eLpNorm (E e) p' μ ≤ ENNReal.ofReal D := by
      rw [reversal_eLpNorm_abs (hE e) hp0]
      exact (H e he p hp hp4).2.1
    let o (w : ContinuousPath (Vec d)) (i k : Fin d) : ℝ := w s i * w s k
    have hM : Measurable M := by
      have ho : Continuous o := by
        apply continuous_pi
        intro i
        apply continuous_pi
        intro k
        exact ((continuous_apply i).comp (ContinuousPath.continuous_eval s)).mul
          ((continuous_apply k).comp (ContinuousPath.continuous_eval s))
      have hos : StronglyMeasurable o := ho.stronglyMeasurable
      have hme : Measurable (fun j : A => ∫ w, o w ∂law j) :=
        (measurable_reversal_expectation hQ hos).measurable
      exact hme.sub_const _
    have hm (i k : Fin d) : Measurable (fun j => M j i k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hM)
    have hN : Measurable N := (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun k _ => (hm i k).pow_const 2).sqrt
    have hEval (j : A) (hj : Integrable outer (law j)) (i k : Fin d) :
        (∫ w, outer w ∂law j) i k = ∫ w, w s i * w s k ∂law j := by
      have ho : Integrable o (law j) := hj
      change ((∫ w, o w ∂law j) i) k = _
      exact (congrFun (eval_integral (fun i => ho.eval i) i) k).trans
        (eval_integral (fun k => (ho.eval i).eval k) k)
    have hentries (i k : Fin d) : eLpNorm (fun j => |M j i k|) p' μ ≤
        ENNReal.ofReal D + ENNReal.ofReal D := by
      by_cases hik : i = k
      · subst k
        have hje : (fun j => |M j i i|) =ᵐ[μ] fun j => |E (Pi.single i 1) j| := by
          filter_upwards [houter] with j hj
          change |(∫ w, outer w ∂law j) i i - (2 * R ^ (2 : ℕ)) * (1 : Mat d) i i| =
            |(∫ w, vecDot (Pi.single i 1) (w s) ^ (2 : ℕ) ∂law j) - 2 * R ^ (2 : ℕ)|
          simp only [hEval j hj, reversal_axis_dot, Matrix.one_apply_eq, mul_one, pow_two]
        rw [eLpNorm_congr_ae hje]
        exact ((eLpNorm_norm _ (hE _).aestronglyMeasurable).le.trans
          (hEB _ (reversal_axis_unit i))).trans (le_add_of_nonneg_right bot_le)
      · let ep := reversal_pair_direction i k 1
        let en := reversal_pair_direction i k (-1)
        have hunitp : euclideanNorm ep = 1 := reversal_pair_unit hik (by norm_num)
        have hunitn : euclideanNorm en = 1 := reversal_pair_unit hik (by norm_num)
        have hIp := (H ep hunitp p hp hp4).1
        have hIn := (H en hunitn p hp hp4).1
        have hbound : ∀ᵐ j ∂μ, ‖|M j i k|‖ ≤ ‖(|E ep j| + |E en j|)‖ := by
          filter_upwards [houter, hIp, hIn] with j hj hjp hjn
          have he : E ep j - E en j = 2 * M j i k := by
            dsimp only [E, M]
            rw [sub_sub_sub_cancel_right, ← integral_sub hjp.2 hjn.2]
            simp_rw [ep, en, reversal_pair_polarize, integral_const_mul, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hik, mul_zero, sub_zero, hEval j hj]
            rfl
          rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (by positivity)]
          have hh := abs_sub (E ep j) (E en j)
          rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
          linarith only [hh, abs_nonneg (M j i k)]
        have hSum := eLpNorm_add_le (f := fun j => |E ep j|) (g := fun j => |E en j|) (μ := μ) hp'
        refine (eLpNorm_mono_ae (hm i k).norm.aestronglyMeasurable hbound).trans (hSum.trans ?_)
        exact add_le_add
          ((eLpNorm_norm _ (hE _).aestronglyMeasurable).le.trans (hEB _ hunitp))
          ((eLpNorm_norm _ (hE _).aestronglyMeasurable).le.trans (hEB _ hunitn))
    have hFrob : eLpNorm N p' μ ≤ ENNReal.ofReal ((d : ℝ) ^ (2 : ℕ) * (2 * D)) := by
      let g (z : Fin d × Fin d) (j : A) := |M j z.1 z.2|
      calc
        _ ≤ eLpNorm (∑ z, g z) p' μ := by
          apply eLpNorm_mono_ae hN.aestronglyMeasurable
          apply ae_of_all
          intro j
          have hNonneg : 0 ≤ (∑ z, g z) j := by
            rw [Finset.sum_apply]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hNonneg, Finset.sum_apply]
          exact reversal_frobenius_le_sum_abs (M j)
        _ ≤ ∑ z, eLpNorm (g z) p' μ := eLpNorm_sum_le hp'
        _ ≤ ∑ _ : Fin d × Fin d, (ENNReal.ofReal D + ENNReal.ofReal D) :=
          Finset.sum_le_sum fun z _ => hentries z.1 z.2
        _ = _ := by
          have hD : 0 ≤ D := by dsimp only [D]; positivity
          rw [← ENNReal.ofReal_add hD hD, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    change (∫⁻ j, ENNReal.ofReal (N j) ^ p ∂μ) ^ p⁻¹ ≤ _
    rw [← reversal_eLpNorm_nonneg hN.aestronglyMeasurable (fun _ => Real.sqrt_nonneg _) hp0]
    refine hFrob.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx := (reversal_fixed_log_factors hΛ hp4).2
    have hCcomp : (d : ℝ) ^ (2 : ℕ) * (6 * C) ≤ C' := by
      dsimp only [C']
      nlinarith only [sq_nonneg (d : ℝ), mul_nonneg (sq_nonneg (d : ℝ)) hC.le, hC]
    calc
      _ = ((d : ℝ) ^ (2 : ℕ) * (2 * C) * Real.sqrt gamma * R ^ (2 : ℕ)) *
          ((Real.sqrt p + Real.sqrt Λ) * Λ ^ (4 : ℕ)) := by unfold D; ring
      _ ≤ ((d : ℝ) ^ (2 : ℕ) * (2 * C) * Real.sqrt gamma * R ^ (2 : ℕ)) *
          (3 * Λ ^ (9 / 2 : ℝ)) := by gcongr
      _ = ((d : ℝ) ^ (2 : ℕ) * (6 * C)) * Real.sqrt gamma * Λ ^ (9 / 2 : ℝ) *
          R ^ (2 : ℕ) := by ring
      _ ≤ _ := by gcongr

end SpontaneousStochasticity.Reversal
