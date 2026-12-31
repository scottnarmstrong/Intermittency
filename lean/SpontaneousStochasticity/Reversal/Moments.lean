module

public import SpontaneousStochasticity.Interfaces.Reversal
import SpontaneousStochasticity.Reversal.RadialMoment
import SpontaneousStochasticity.Reversal.WeakExpectation
import SpontaneousStochasticity.DisplacementMoments.Transfer
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The three inviscid moment estimates of sections/09-fixed-time.tex:313–328 -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The order cutoff dominates every fixed positive order for sufficiently small gamma. -/
theorem reversal_small_gamma_order {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ delta > 0, ∀ gamma, 0 < gamma → gamma ≤ delta →
      p ≤ c * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) := by
  let a : ℝ := 1 / 6
  have ha : 0 < a := by norm_num [a]
  have hx : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuous_rpow_const ha.le).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
  have hsmall : Tendsto (fun x : ℝ => x * (1 + |Real.log x|) ^ (6 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (hx.add hlog).pow 6
    simp only [abs_zero, add_zero, zero_pow (by decide : (6 : ℕ) ≠ 0)] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx'
    have hxp : 0 < x := hx'
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxp.le _)]
    rw [show x ^ a + |Real.log x| * x ^ a = x ^ a * (1 + |Real.log x|) by ring, mul_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le]
    norm_num [a]
  obtain ⟨delta, hdelta, hrange⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (hsmall.eventually_lt_const (div_pos hc hp))
  refine ⟨delta, hdelta, fun gamma hgamma hγ => ?_⟩
  let Λ := 1 + |Real.log gamma|
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hbound : gamma * Λ ^ (6 : ℕ) < c / p := hrange ⟨hgamma, hγ⟩
  change p ≤ c * gamma⁻¹ * Λ ^ (-6 : ℤ)
  rw [zpow_neg, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (mul_pos hgamma (pow_pos hΛ _))).2
  rw [mul_comm p]
  exact ((lt_div_iff₀ hp).1 hbound).le

private theorem reversal_dot_bound {d : ℕ} (e x : Vec d) (he : euclideanNorm e = 1) :
    |vecDot e x| ≤ euclideanNorm x := by
  have hh (y : Vec d) : euclideanNorm y = Book.Ch02.vecNorm y := by
    rw [← Real.sqrt_sq (Book.Ch02.vecNorm_nonneg y), Book.Ch02.vecNorm_sq_eq_vecNormSq]
    rfl
  have he' : Book.Ch02.vecNorm e = 1 := (hh e).symm.trans he
  simpa only [he', one_mul, ← hh x] using Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm e x

private theorem continuous_reversal_euclideanNorm {d : ℕ} : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm vecNormSq vecDot
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i)))

/-- The inviscid directional, quenched mean, and annealed radial estimates.
The viscous estimate is available directly, and convergence is part of the supplied limit family. -/
theorem limitMomentsStmt_cond : Interfaces.Reversal.limitMomentsStmt := by
  intro d hd cstar hcstar
  obtain ⟨c, C, g0, hc, hC, hg0, hmom⟩ :=
    DisplacementMoments.viscous_displacement_moments d hd cstar hcstar
  obtain ⟨delta, hdelta, horder⟩ :=
    reversal_small_gamma_order hc (p := 4) (by norm_num)
  let gamma0 := min g0 delta
  have hgamma0 : 0 < gamma0 ∧ gamma0 ≤ (1 : ℝ) / 32 :=
    ⟨lt_min hg0.1 hdelta, (min_le_left _ _).trans hg0.2⟩
  refine ⟨⟨gamma0, hgamma0⟩, c, C, hc, hC, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL hMeas μ negative t ht e he p hp Λ hpr R law
  have hg' : 0 < gamma ∧ gamma ≤ g0 := ⟨hgamma.1, hgamma.2.trans (min_le_left _ _)⟩
  have hp4 : (4 : ℝ) ≤ c * gamma⁻¹ * Λ ^ (-6 : ℤ) :=
    horder gamma hgamma.1 (hgamma.2.trans (min_le_right _ _))
  have he' : vecDot e e = 1 := by
    change vecNormSq e = 1
    rw [← euclideanNorm_sq, he, one_pow]
  let : IsProbabilityMeasure μ := ⟨by
    change P.toMeasure.comap ((↑) : A → ShellSequence d) univ = 1
    simpa only [(MeasurableEmbedding.subtype_coe hL.2.1).comap_apply, image_univ,
      Subtype.range_coe] using hL.2.2.1⟩
  let nu (n : ℕ) : {v : ℝ // 0 < v} := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let s := Interfaces.Reversal.reversalSignedSample hL.1 negative
  let a : A → OmegaReg d gamma := fun j => ⟨(s j).1, hAreg (s j).2⟩
  let F (n : ℕ) (j : A) := viscous (a j) (nu n)
  let Rs n := intrinsicScale (nu n).1 cstar gamma (t : ℝ)
  have heq (j : A) : a j = if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩
      else ⟨j.1, hAreg j.2⟩ := by cases negative <;> rfl
  have hs : Measurable s := measurable_reversalSignedSample hL.1 negative
  have ha : Measurable a := (measurable_subtype_coe.comp hs).subtype_mk
  have hF (n : ℕ) : @Measurable _ _ inferInstance (borel (PathLaw d)) (fun j => F n j 0) := by
    have hu (j : A) : F n j = Viscous.livePathLawFor hd hg (a j) (nu n) :=
      Viscous.isViscousPathFamily_unique hd (hV (a j) (nu n))
        (Viscous.livePathLawFor_isViscousPathFamily hd hg (a j) (nu n))
    simp_rw [hu]
    exact (Viscous.measurable_uncurry_viscousPathLaw hd hg (nu n)).comp (ha.prodMk measurable_const)
  have hLm : @Measurable _ _ inferInstance (borel (PathLaw d)) (fun j : A => L (s j) 0) :=
    hMeas.comp (hs.prodMk measurable_const)
  have hlim (j : A) : Tendsto (fun n => F n j 0) atTop (𝓝 (L (s j) 0)) :=
    tendsto_reversal_viscousPathLaw hL (s j) 0 hnu
  have hRs : Tendsto Rs atTop (𝓝 R) :=
    (tendsto_reversal_intrinsicScale t hg hcstar).comp hnu
  have hFn (n : ℕ) (j : A) : IsViscousPathFamily hg
      (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) (nu n) (F n j) :=
    heq j ▸ hV (a j) (nu n)
  have h (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (hqr : q ≤ c * gamma⁻¹ * Λ ^ (-6 : ℤ)) :=
    hmom gamma hg' P hP (nu n) hL.2.1 hL.2.2.1 hAreg negative (F n) (hFn n) t ht e he' q hq hqr
  obtain ⟨U, hU⟩ := ((Metric.isBounded_range_of_tendsto Rs hRs).bddAbove : BddAbove (range Rs))
  have hUle (n : ℕ) : Rs n ≤ U := hU (mem_range_self n)
  have hhigh (q : ℝ) (hq : 1 ≤ q) (hq4 : q ≤ 4) (n : ℕ) :
      (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ (2 * q))
          ∂(F n j 0).toMeasure ∂μ) ≤ ENNReal.ofReal (C * Real.sqrt q * U) ^ (2 * q) := by
    have hq0 : 0 < 2 * q := by positivity
    apply (ENNReal.rpow_inv_le_iff hq0).1
    exact (by simpa only [one_div] using (h n q hq (hq4.trans hp4)).2.2.2 :
      _ ≤ ENNReal.ofReal (C * Real.sqrt q * Rs n)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hUle n) (by positivity)))
  let obs (w : ContinuousPath (Vec d)) := vecDot e (w t) ^ (2 : ℕ)
  have hobs : Continuous obs := by
    unfold obs vecDot
    exact ((continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).comp
      (ContinuousPath.continuous_eval t)).pow 2
  have hmean2 (n : ℕ) :
      (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (‖w t‖ ^ (2 : ℕ)) ∂(F n j 0).toMeasure ∂μ) ≤
        ENNReal.ofReal (C * Real.sqrt 1 * U) ^ (2 * (1 : ℝ)) := by
    refine (lintegral_mono fun j => lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_).trans
      (hhigh 1 le_rfl (by norm_num) n)
    simpa only [euclideanNorm, mul_one, Real.rpow_two] using
      pow_le_pow_left₀ (norm_nonneg (w t)) (norm_le_sqrt_vecNormSq (w t)) 2
  have hdir2 (n : ℕ) :
      (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (‖obs w‖ ^ (2 : ℕ)) ∂(F n j 0).toMeasure ∂μ) ≤
        ENNReal.ofReal (C * Real.sqrt 2 * U) ^ (2 * (2 : ℝ)) := by
    refine (lintegral_mono fun j => lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_).trans
      (hhigh 2 (by norm_num) (by norm_num) n)
    rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    change |vecDot e (w t) ^ (2 : ℕ)| ^ (2 : ℕ) ≤ _
    rw [abs_pow, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (reversal_dot_bound e (w t) he) _
  obtain ⟨hiMean, htMean⟩ := tendstoInMeasure_reversal_expectation μ hF hLm hlim
    (ContinuousPath.continuous_eval t) (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hmean2
  obtain ⟨hiDir, htDir⟩ := tendstoInMeasure_reversal_expectation μ hF hLm hlim
    hobs (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hdir2
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := by positivity
  refine ⟨hiMean.and hiDir, ?_, ?_, ?_⟩
  · let Φ (z : ℝ × ℝ) := ENNReal.ofReal |z.2 - 2 * z.1 ^ (2 : ℕ)| ^ p
    have hΦ : Continuous Φ :=
      ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
        ((continuous_snd.sub (continuous_const.mul (continuous_fst.pow 2))).abs))
    let B (r : ℝ) := ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma *
      Λ ^ (4 : ℕ) * r ^ (2 : ℕ))
    have hB : Continuous B := ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))
    exact reversal_lintegral_rpow_le_of_tendstoInMeasure htDir
      (fun n => (measurable_reversal_expectation (hF n) hobs.measurable.stronglyMeasurable).measurable)
      hRs hΦ hB hp0 (fun n => (h n p hp hpr).2.1)
  · let Φ (z : ℝ × Vec d) := ENNReal.ofReal (euclideanNorm z.2) ^ (2 * p)
    have hΦ : Continuous Φ :=
      ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
        (continuous_reversal_euclideanNorm.comp continuous_snd))
    let B (r : ℝ) := ENNReal.ofReal (C * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (7 / 2 : ℝ) * r)
    have hB : Continuous B := ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    exact reversal_lintegral_rpow_le_of_tendstoInMeasure htMean (fun n =>
      (measurable_reversal_expectation (hF n) (ContinuousPath.continuous_eval t).measurable.stronglyMeasurable).measurable)
      hRs hΦ hB h2p (fun n => (h n p hp hpr).2.2.1)
  · let f (w : ContinuousPath (Vec d)) := euclideanNorm (w t) ^ (2 * p)
    have hf : Continuous f := (continuous_reversal_euclideanNorm.comp
      (ContinuousPath.continuous_eval t)).rpow_const (fun _ => Or.inr h2p.le)
    let B (r : ℝ) := ENNReal.ofReal (C * Real.sqrt p * r)
    have hB : Continuous (fun r => B r ^ (2 * p)) :=
      ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
    have hb (n : ℕ) :
        (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (f w) ∂(F n j 0).toMeasure ∂μ) ≤ B (Rs n) ^ (2 * p) :=
      (ENNReal.rpow_inv_le_iff h2p).1 (by simpa only [one_div] using (h n p hp hpr).2.2.2)
    apply (ENNReal.rpow_inv_le_iff h2p).2
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg _) h2p.le]
    exact (reversal_lintegral_le_liminf μ hF hlim hf (fun w => Real.rpow_nonneg (euclideanNorm_nonneg (w t)) _)).trans
      ((liminf_le_liminf (Eventually.of_forall hb)).trans ((hB.tendsto _).comp hRs).liminf_eq.le)

end SpontaneousStochasticity.Reversal
