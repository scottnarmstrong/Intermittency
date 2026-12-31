module

public import SpontaneousStochasticity.DisplacementMoments.CanonicalStopped
public import SpontaneousStochasticity.DisplacementMoments.Removal
import SpontaneousStochasticity.ABKHomogenization.Relative
import Algsuperdiff.Section5.Provider.SuperdiffusiveBounds
import Algsuperdiff.Section5.Provider.HomogenizationCorrector
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The quenched directional error and the mean at the selected radius -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

/-- The canonical running scalar at a cube above the intrinsic radius. -/
theorem confinement_diffusivity_time (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g0 C : ℝ, 0 < g0 ∧ g0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ g0 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (t : NNReal), 0 < t →
        ∀ m : ℤ,
          let R := intrinsicScale nu.1 cstar gamma (t : ℝ)
          let r : ℝ := (3 : ℝ) ^ m
          let sigma := (SpontaneousStochasticity.effectiveDiffusivity P hP m nu : ℝ)
          R ≤ r → sigma * (t : ℝ) ≤ 2 * r ^ (2 : ℕ) ∧
            |R ^ (2 : ℕ) - sigma * (t : ℝ)| ≤
              C * Real.sqrt gamma * |Real.log gamma| * r ^ (2 : ℕ) := by
  obtain ⟨g0, C, hg0, hg032, hC, hrel⟩ :=
    ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  refine ⟨g0, 1 + 2 * C, hg0, hg032, by positivity, ?_⟩
  intro gamma hg hsmall P hP nu t ht m R r sigma hr
  have htR : 0 < (t : ℝ) := ht
  have hg4 : gamma ≤ 1 / 4 := (hsmall.trans hg032).trans (by norm_num)
  have hg1 : gamma ≤ 1 := hg4.trans (by norm_num)
  obtain ⟨hCsmall, hprofile⟩ := hrel gamma hg hsmall P hP
  have hprof := hprofile m nu
  rw [← effectiveDiffusivity_three_zpow] at hprof
  have hCsmall' : C * Real.sqrt gamma * |Real.log gamma| ≤ 1 / 2 :=
    hCsmall.trans (by norm_num)
  have hs : 0 < sigma := (SpontaneousStochasticity.effectiveDiffusivity P hP m nu).2
  have hgap := abs_intrinsicScale_sq_sub_mul_le nu.2 hcstar hg hg4 htR hr hs hC.le hCsmall' hprof
  refine ⟨?_, hgap⟩
  have hle : sigma ≤ 2 * Algsuperdiff.Section5.Support.effectiveDiffusivity nu.1 cstar gamma r := by
    have h := (abs_le.mp hprof).2
    have h' := mul_le_mul_of_nonneg_right hCsmall' hs.le
    change sigma - _ ≤ _ at h
    linarith only [h, h']
  have hmul := mul_le_mul_of_nonneg_right hle htR.le
  have hp := effectiveDiffusivity_mul_le_sq nu.2 hcstar hg hg1 htR hr
  linarith only [hmul, hp]

/-- At the horizon the loss of elapsed time is supported on early exit. -/
theorem confinement_integral_time_shortfall {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q)
    (F : PathLaw d) (t : NNReal) :
    let T := ContinuousPath.exitTimeTrunc Q t
    let B := {w | ContinuousPath.exitTime Q w < (t : ℝ≥0∞)}
    0 ≤ (t : ℝ) - (∫ w, (T w : ℝ) ∂F.toMeasure) ∧
      (t : ℝ) - (∫ w, (T w : ℝ) ∂F.toMeasure) ≤ (t : ℝ) * F.toMeasure.real B := by
  intro T B
  let μ := F.toMeasure
  have hB : MeasurableSet B := measurableSet_lt
    (ContinuousPath.measurable_exitTime Q hQ) measurable_const
  have hT (w : ContinuousPath (Vec d)) : (T w : ℝ) ≤ (t : ℝ) :=
    ContinuousPath.exitTimeTrunc_le Q t w
  have hi : Integrable (fun w => (T w : ℝ)) μ := by
    refine Integrable.of_bound ?_ (t : ℝ) (Filter.Eventually.of_forall fun w => ?_)
    · have hmeas : Measurable (fun w => ((T w : ℝ≥0∞)).toReal) := by
        have hmin : Measurable (fun w => min (ContinuousPath.exitTime Q w) (t : ℝ≥0∞)) :=
          (ContinuousPath.measurable_exitTime Q hQ).min measurable_const
        have hEq (w : ContinuousPath (Vec d)) : (T w : ℝ≥0∞) =
            min (ContinuousPath.exitTime Q w) (t : ℝ≥0∞) := ContinuousPath.coe_exitTimeTrunc Q t w
        simp_rw [hEq]
        exact ENNReal.measurable_toReal.comp hmin
      simpa only [ENNReal.coe_toReal] using hmeas.aestronglyMeasurable
    · exact (Real.norm_of_nonneg (show 0 ≤ (T w : ℝ) from (T w).2)).le.trans (hT w)
  have heq : (t : ℝ) - (∫ w, (T w : ℝ) ∂μ) = ∫ w, (t : ℝ) - (T w : ℝ) ∂μ := by
    rw [integral_sub (integrable_const _) hi]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [heq]
  refine ⟨integral_nonneg (fun w => sub_nonneg.mpr (hT w)), ?_⟩
  have hm := integral_mono_ae ((integrable_const (t : ℝ)).sub hi)
    ((integrable_const (t : ℝ)).indicator hB) (Filter.Eventually.of_forall fun w => ?_)
  · refine hm.trans_eq ?_
    rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
  · change (t : ℝ) - (T w : ℝ) ≤ B.indicator (fun _ => (t : ℝ)) w
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact sub_le_self _ (T w).2
    · have hge : (t : ℝ≥0∞) ≤ ContinuousPath.exitTime Q w := le_of_not_gt hw
      have hTw : T w = t := WithTop.coe_injective <| by
        rw [show (T w : WithTop NNReal) = _ from ContinuousPath.coe_exitTimeTrunc Q t w]
        exact min_eq_right hge
      rw [indicator_of_notMem hw, hTw, sub_self]

private theorem confinement_test_removal {d : ℕ} (hd : 0 < d)
    {nu cstar gamma c : ℝ} (hnu : 0 < nu) (hcstar : 0 < cstar)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hgc : gamma ≤ cstar) (hc : 0 < c)
    {t : NNReal} (ht : 0 < t) (m : ℤ)
    (hm : intrinsicScale nu cstar gamma (t : ℝ) ≤ (3 : ℝ) ^ m)
    {F : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hF : IsStrongMarkovPathFamily F K)
    (hexit : ∀ k ≥ m, (F 0).toMeasure {w |
        ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ k)) w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp (-c * displacementMinScale nu cstar gamma (t : ℝ) k)))
    (hearly : (F 0).toMeasure {w |
        ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
      ENNReal.ofReal (gamma ^ (100 : ℕ)))
    {j : ℕ} (hj : 0 < j) {ψ : Vec d → ℝ} (hψ : Continuous ψ)
    (hψb : ∀ x, |ψ x| ≤ euclideanNorm x ^ j) :
    let A := (3 / 2 : ℝ) * max 1 ((min c 1) * Real.log 2)⁻¹
    let r : ℝ := (3 : ℝ) ^ m
    let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
    Integrable (fun w => ψ (w t)) (F 0).toMeasure ∧
      |(∫ w, ψ (w t) ∂(F 0).toMeasure) - ∫ w, ψ (w (T w)) ∂(F 0).toMeasure| ≤
        ((12 * (j : ℝ) * A * Real.sqrt d) ^ j + (Real.sqrt d / 2) ^ j) *
          gamma ^ (50 : ℕ) * r ^ j := by
  intro A r T
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hp : 1 ≤ ((2 * j : ℕ) : ℝ) := by
    push_cast
    linarith only [hjR]
  obtain ⟨hint, hbound⟩ :=
    confinement_path_moment hd hnu hcstar hg hgc hc ht m hm (F 0) hexit _ hp
  simp only [Real.rpow_natCast] at hint hbound
  let M := (12 * (j : ℝ) * A * Real.sqrt d) ^ j * r ^ j
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hmb : (∫ w, euclideanNorm (w t) ^ (2 * j) ∂(F 0).toMeasure) ≤ M ^ (2 : ℕ) := by
    refine hbound.trans_eq ?_
    dsimp only [M]
    rw [← mul_pow, ← pow_mul, Nat.mul_comm j 2]
    push_cast
    congr 1
    ring
  obtain ⟨hi, h⟩ := confinement_remove_stopping hd hF hr t j hψ zero_le_one hM
    hg.1.le (hg.2.trans (by norm_num)) (fun x => by simpa only [one_mul] using hψb x)
    hint hmb hearly
  refine ⟨hi, h.trans_eq ?_⟩
  dsimp only [M]
  rw [show Real.sqrt d * (r / 2) = Real.sqrt d / 2 * r by ring, mul_pow]
  ring

private theorem confinement_dot_bound {d : ℕ} (e : Vec d) (he : vecDot e e = 1) (x : Vec d) :
    |affineObservable e x| ≤ euclideanNorm x := by
  have he' : Book.Ch02.vecNorm e = 1 := by
    rw [← Real.sqrt_sq (Book.Ch02.vecNorm_nonneg e), Book.Ch02.vecNorm_sq_eq_vecNormSq,
      show vecNormSq e = 1 from he, Real.sqrt_one]
  rw [show euclideanNorm x = Book.Ch02.vecNorm x by
    rw [← Real.sqrt_sq (Book.Ch02.vecNorm_nonneg x), Book.Ch02.vecNorm_sq_eq_vecNormSq]
    rfl]
  simpa only [affineObservable, he', one_mul] using Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm e x

/-- Pointwise reconstruction at a confinement radius. The same coefficient
error controls the full directional second moment and the quenched mean. -/
theorem confinement_reconstruct_quenched (d : ℕ) (hd : 0 < d) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {nu cstar gamma : ℝ}, 0 < nu → 0 < cstar →
      (0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) → gamma ≤ cstar →
      ∀ {t : NNReal}, 0 < t →
      ∀ (m : ℤ) (F : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)),
        IsStrongMarkovPathFamily F K →
        let R := intrinsicScale nu cstar gamma (t : ℝ)
        let r : ℝ := (3 : ℝ) ^ m
        let T := ContinuousPath.exitTimeTrunc (openCube (0 : Vec d) r) t
        R ≤ r →
        (∀ k ≥ m, (F 0).toMeasure {w |
            ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ k)) w ≤ (t : ℝ≥0∞)} ≤
          ENNReal.ofReal (Real.exp (-c * displacementMinScale nu cstar gamma (t : ℝ) k))) →
        100 * |Real.log gamma| ≤ c * displacementMinScale nu cstar gamma (t : ℝ) m →
        ∀ {sigma E : ℝ}, 0 ≤ sigma → 0 ≤ E →
          sigma * (t : ℝ) ≤ 2 * r ^ (2 : ℕ) →
          |R ^ (2 : ℕ) - sigma * (t : ℝ)| ≤ C * Real.sqrt gamma * |Real.log gamma| * r ^ (2 : ℕ) →
          (∀ e : Vec d, vecDot e e = 1 →
            |∫ w, affineObservable e (w (T w)) ∂(F 0).toMeasure| ≤ 2 * r * E * ‖e‖ ∧
            |(∫ w, quadraticObservable e (w (T w)) ∂(F 0).toMeasure) -
              2 * sigma * (∫ w, (T w : ℝ) ∂(F 0).toMeasure)| ≤
                10 * r ^ (2 : ℕ) * E * (‖e‖ * vecCoordSum e)) →
          Integrable (fun w => w t) (F 0).toMeasure ∧
          euclideanNorm (∫ w, w t ∂(F 0).toMeasure) ≤ B * (E + gamma ^ (50 : ℕ)) * r ∧
          vecNormSq (∫ w, w t ∂(F 0).toMeasure) ≤
            2 * B ^ (2 : ℕ) * (E ^ (2 : ℕ) + gamma ^ (80 : ℕ)) * r ^ (2 : ℕ) ∧
          ∀ e : Vec d, vecDot e e = 1 →
            Integrable (fun w => quadraticObservable e (w t)) (F 0).toMeasure ∧
            |(∫ w, quadraticObservable e (w t) ∂(F 0).toMeasure) - 2 * R ^ (2 : ℕ)| ≤
              B * (E + Real.sqrt gamma * |Real.log gamma|) * r ^ (2 : ℕ) := by
  let A := (3 / 2 : ℝ) * max 1 ((min c 1) * Real.log 2)⁻¹
  let D1 := 12 * A * Real.sqrt d + Real.sqrt d / 2
  let D2 := (24 * A * Real.sqrt d) ^ (2 : ℕ) + (Real.sqrt d / 2) ^ (2 : ℕ)
  let B := max (Real.sqrt d * max 2 D1) (max (20 * (d : ℝ)) (2 * (D2 + 2 + 2 * C)))
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD1 : 0 ≤ D1 := by dsimp only [D1]; positivity
  have hD2 : 0 ≤ D2 := by dsimp only [D2]; positivity
  have hB1 : Real.sqrt d * max 2 D1 ≤ B := le_max_left _ _
  have hB2 : 20 * (d : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : 2 * (D2 + 2 + 2 * C) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, (by positivity : 0 < 20 * (d : ℝ)).trans_le hB2, ?_⟩
  intro nu cstar gamma hnu hcstar hg hgc t ht m F K hF R r T hm hexit hlog
    sigma E hs hE hst hscale hstopped
  let μ := (F 0).toMeasure
  let Q := openCube (0 : Vec d) r
  let X := {w : ContinuousPath (Vec d) | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)}
  have hr : 0 < r := by dsimp only [r]; positivity
  have hg4 : gamma ≤ 1 / 4 := hg.2.trans (by norm_num)
  have hearly : μ X ≤ ENNReal.ofReal (gamma ^ (100 : ℕ)) :=
    confinement_exit_probability_le hg.1 (hg4.trans_lt (by norm_num)) hlog (hexit m le_rfl)
  have hexitReal : μ.real X ≤ gamma ^ (100 : ℕ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hearly).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hg.1.le _))
  have hnorm_le (z : Vec d) : ‖z‖ ≤ euclideanNorm z := Algsuperdiff.Section5.Support.norm_le_sqrt_vecNormSq z
  have hnorm1 (e : Vec d) (he : vecDot e e = 1) : ‖e‖ ≤ 1 := by
    simpa only [show vecNormSq e = 1 from he, Real.sqrt_one] using Algsuperdiff.Section5.Support.norm_le_sqrt_vecNormSq e
  have hcoord (e : Vec d) (he : vecDot e e = 1) : vecCoordSum e ≤ d := by
    unfold vecCoordSum
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm e i).trans (hnorm1 e he)
      _ = _ := by simp
  have hint : Integrable (fun w => w t) μ := by
    have h := (confinement_path_moment hd hnu hcstar hg hgc hc ht m hm (F 0) hexit 1 le_rfl).1
    simp only [Real.rpow_one] at h
    exact h.mono' (ContinuousPath.continuous_eval t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hnorm_le _)
  have hmean : euclideanNorm (∫ w, w t ∂μ) ≤ B * (E + gamma ^ (50 : ℕ)) * r := by
    have h_each (i : Fin d) : |(∫ w, w t ∂μ) i| ≤
        (max 2 D1) * (E + gamma ^ (50 : ℕ)) * r := by
      let e : Vec d := basisVec i
      have he : vecDot e e = 1 := vecNormSq_basisVec i
      obtain ⟨_, hremove⟩ := confinement_test_removal hd hnu hcstar hg hgc hc ht m hm hF
        hexit hearly (j := 1) (by norm_num) (continuous_affineObservable e)
        (fun x => by simpa only [pow_one] using confinement_dot_bound e he x)
      have hremove' : |(∫ w, affineObservable e (w t) ∂μ) -
          ∫ w, affineObservable e (w (T w)) ∂μ| ≤ D1 * gamma ^ (50 : ℕ) * r := by
        simpa only [Nat.cast_one, mul_one, pow_one] using hremove
      have hstop := (hstopped e he).1.trans (mul_le_of_le_one_right (by positivity) (hnorm1 e he))
      let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
      have hInt : (∫ w, affineObservable e (w t) ∂μ) = (∫ w, w t ∂μ) i := by
        simp_rw [affineObservable, show ∀ z, vecDot e z = z i from vecDot_basisVec_left i]
        exact l.integral_comp_comm hint
      rw [← hInt]
      calc
        _ ≤ |(∫ w, affineObservable e (w t) ∂μ) - ∫ w, affineObservable e (w (T w)) ∂μ| +
              |∫ w, affineObservable e (w (T w)) ∂μ| := by
            simpa only [sub_zero] using abs_sub_le (∫ w, affineObservable e (w t) ∂μ)
              (∫ w, affineObservable e (w (T w)) ∂μ) 0
        _ ≤ D1 * gamma ^ (50 : ℕ) * r + 2 * r * E := add_le_add hremove' hstop
        _ = (2 * E + D1 * gamma ^ (50 : ℕ)) * r := by ring
        _ ≤ _ := by
          rw [mul_add]
          exact mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hr.le
    let U := (max 2 D1) * (E + gamma ^ (50 : ℕ)) * r
    have hU : 0 ≤ U := by dsimp only [U]; positivity
    have hSq : (euclideanNorm (∫ w, w t ∂μ)) ^ (2 : ℕ) ≤ (d : ℝ) * U ^ (2 : ℕ) := by
      rw [euclideanNorm_sq, vecNormSq, vecDot]
      calc
        _ ≤ ∑ _ : Fin d, U ^ (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h_each i) 2
        _ = _ := by simp
    have h := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq (euclideanNorm_nonneg _), Real.sqrt_mul hdR.le, Real.sqrt_sq hU] at h
    refine h.trans ?_
    dsimp only [U]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB1 (by positivity)) hr.le
  refine ⟨hint, hmean, ?_, ?_⟩
  · have hg1 : gamma ≤ 1 := hg4.trans (by norm_num)
    have hpow : (gamma ^ (50 : ℕ)) ^ (2 : ℕ) ≤ gamma ^ (80 : ℕ) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hg.1.le hg1 (by norm_num)
    have hsum : (E + gamma ^ (50 : ℕ)) ^ (2 : ℕ) ≤ 2 * (E ^ (2 : ℕ) + gamma ^ (80 : ℕ)) := by
      calc
        _ ≤ 2 * (E ^ (2 : ℕ) + (gamma ^ (50 : ℕ)) ^ (2 : ℕ)) := by
          nlinarith only [sq_nonneg (E - gamma ^ (50 : ℕ))]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hpow _) (by norm_num)
    have hsq := pow_le_pow_left₀ (euclideanNorm_nonneg _) hmean 2
    rw [euclideanNorm_sq, mul_pow, mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (sq_nonneg B)) (sq_nonneg r)).trans_eq (by ring))
  · intro e he
    obtain ⟨hi, hrem⟩ := confinement_test_removal hd hnu hcstar hg hgc hc ht m hm hF
      hexit hearly (j := 2) (by norm_num) (continuous_quadraticObservable e) (fun x => by
        rw [show quadraticObservable e x = affineObservable e x ^ 2 by simp only [quadraticObservable, affineObservable, pow_two],
          abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (confinement_dot_bound e he x) 2)
    have hrem' : |(∫ w, quadraticObservable e (w t) ∂μ) -
        ∫ w, quadraticObservable e (w (T w)) ∂μ| ≤ D2 * gamma ^ (50 : ℕ) * r ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat, show (12 : ℝ) * 2 = 24 by norm_num] using hrem
    have hshort := confinement_integral_time_shortfall (Viscous.viscousCube_domain (0 : Vec d) r).isOpen
      (F 0) t
    obtain ⟨hshort0, hshortB⟩ := hshort
    have hshortB' : (t : ℝ) - (∫ w, (T w : ℝ) ∂μ) ≤ (t : ℝ) * μ.real X := by
      exact hshortB.trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (fun w hw => show ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞) from
          le_of_lt hw)) (show 0 ≤ (t : ℝ) from t.2))
    have hstop : |(∫ w, quadraticObservable e (w (T w)) ∂μ) - 2 * (sigma * (t : ℝ))| ≤
        10 * (d : ℝ) * (2 * r ^ (2 : ℕ)) * E + 2 * (sigma * (t : ℝ)) * μ.real X := by
      let b := ∫ w, (T w : ℝ) ∂μ
      have hst' := (hstopped e he).2
      have hDir := mul_le_mul (hnorm1 e he) (hcoord e he) (vecCoordSum_nonneg e) zero_le_one
      rw [one_mul] at hDir
      have hnum := mul_le_mul_of_nonneg_left hDir (by positivity : 0 ≤ 10 * r ^ (2 : ℕ) * E)
      have hnum' : 10 * r ^ (2 : ℕ) * E * (d : ℝ) ≤ 10 * (d : ℝ) * (2 * r ^ (2 : ℕ)) * E := by
        nlinarith only [show 0 ≤ 10 * r ^ (2 : ℕ) * E * (d : ℝ) by positivity]
      have htime : |2 * sigma * b - 2 * (sigma * (t : ℝ))| ≤
          2 * (sigma * (t : ℝ)) * μ.real X := by
        rw [abs_sub_comm, ← mul_assoc, ← mul_sub,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) hshort0)]
        calc
          _ ≤ (2 * sigma) * ((t : ℝ) * μ.real X) :=
            mul_le_mul_of_nonneg_left hshortB' (by positivity)
          _ = _ := by ring
      exact (abs_sub_le _ _ _).trans (add_le_add ((hst'.trans hnum).trans hnum') htime)
    have hscale' := hscale.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg r) (by norm_num : (1 : ℝ) ≤ 2))
      (by positivity : 0 ≤ C * Real.sqrt gamma * |Real.log gamma|))
    have hrem'' := hrem'.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg r) (by norm_num : (1 : ℝ) ≤ 2))
      (mul_nonneg hD2 (by positivity : 0 ≤ gamma ^ (50 : ℕ))))
    have hraw := abs_fullSecondMoment_sub_two_mul_intrinsicSq_le_of_components hg.1 hg4
      (by positivity : 0 ≤ 2 * r ^ (2 : ℕ)) hst hD2 measureReal_nonneg
      hstop hrem'' hscale' hexitReal
    refine ⟨hi, hraw.trans ?_⟩
    calc
      _ = (20 * (d : ℝ) * E + 2 * (D2 + 2 + 2 * C) *
          (Real.sqrt gamma * |Real.log gamma|)) * r ^ (2 : ℕ) := by ring
      _ ≤ (B * E + B * (Real.sqrt gamma * |Real.log gamma|)) * r ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right hB2 hE)
            (mul_le_mul_of_nonneg_right hB3
              (mul_nonneg (Real.sqrt_nonneg gamma) (abs_nonneg _)))) (sq_nonneg r)
      _ = _ := by ring

end SpontaneousStochasticity.DisplacementMoments
