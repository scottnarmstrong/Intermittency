module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The common signed threshold at the origin

The constants are chosen as in the admissible cube exit proof, keeping the
centered depth explicit through the transfer to the live viscous laws.
-/

public section

namespace SpontaneousStochasticity.Event

open Homogenization MarkovProcess MeasureTheory Set Filter Goodexit Threshold
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath
open Interfaces.Event
open scoped ENNReal NNReal Topology

private theorem centered_exit_contraction_pow_le (q : ℝ≥0∞) (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℝ) :
    q ^ ⌈b / a⌉₊ ≤ ENNReal.ofReal (Real.exp (- (-Real.log q.toReal / a) * b)) := by
  have hqf : q ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have hq' := ENNReal.toReal_pos hq0.ne' hqf
  have hq1' : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hqf ENNReal.one_ne_top).2 hq1
  conv_lhs => rw [← ENNReal.ofReal_toReal hqf, ← ENNReal.ofReal_pow hq'.le,
    ← Real.exp_log hq', ← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonpos_right (Nat.le_ceil (b / a)) (Real.log_nonpos hq'.le hq1'.le)
  calc
    (⌈b / a⌉₊ : ℝ) * Real.log q.toReal ≤ b / a * Real.log q.toReal := h
    _ = - (-Real.log q.toReal / a) * b := by ring

private theorem centered_admissible_exit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ delta C Creg C₀ ep : ℝ, delta ∈ Ioc (0 : ℝ) (1 / 4) ∧ 0 < C ∧
      ∃ g : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {r : ℝ // 0 < r}) (m : ℤ),
      let Y := centeredExitDepth (CoarseObservables.cutoffABKModel P hP nu) Creg C₀ ep m
      (∀ N : ℕ, 1 ≤ N → P.toMeasure {j | (N : ℕ∞) < Y j} ≤
        ENNReal.ofReal (2 * Real.exp (-(C⁻¹ * gamma⁻¹ *
          |Real.log gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N)))) ∧
      ∀ (j : OmegaReg d gamma) (y : ℕ), Y j.1 = (y : ℕ∞) →
        ∀ (negative : Bool) (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d)),
          IsAdmissibleExitFamily hd ⟨hg.1, hg.2.trans g.2.2⟩ j nu.2 negative L K →
        ∀ (t : ℝ≥0), 0 < t →
          16 * displacementScale delta gamma y ≤ displacementMinScale nu.1 cstar gamma (t : ℝ) m →
        ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)),
          (L x).toMeasure {w |
            ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (-displacementMinScale nu.1 cstar gamma (t : ℝ) m / C)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hCreg, htail⟩ := translatedExitDepth_tail d cstar hcstar
  obtain ⟨gT, Cinj, Ctors, ep, hgT, _, hCinj, hCtors, hep, htors⟩ :=
    exit_torsion_bounds_on_good_cube d hd cstar hcstar Creg hCreg
  obtain ⟨gP, cP, Cfloor, hgP, hcP, hCfloor, htail⟩ := htail Cinj hCinj
  obtain ⟨gE, hgE, hacc⟩ := exit_percolation_accuracy_window hCfloor.le hep
  obtain ⟨gS, hgS, hgS32, hscale⟩ := exit_scale_parameters cstar hcstar
  obtain ⟨q', hq', hone⟩ :=
    exit_one_cube_laplace Ctors.toNNReal (Ctors⁻¹).toNNReal (Real.toNNReal_pos.2 (inv_pos.2 hCtors))
  let q := max q' (1 / 2)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt hq' (by norm_num)
  have hqf : q ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have hqR := ENNReal.toReal_pos hq0.ne' hqf
  have hqR1 : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hqf ENNReal.one_ne_top).2 hq1
  let ce := -Real.log q.toReal / (4 * (5 : ℝ) ^ d)
  have hce : 0 < ce := div_pos (neg_pos.mpr (Real.log_neg hqR hqR1)) (by positivity)
  obtain ⟨delta, hdelta, hdelta4, hscale⟩ := hscale ce hce
  let rate := min (cP * ep ^ (2 : ℕ)) (ce * delta ^ (2 : ℕ) / 2)
  have hrate : 0 < rate := lt_min (by have := hep.1; positivity) (by positivity)
  let g := min (min gT gP) (min gE gS)
  have hg : g ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min (lt_min hgT hgP) (lt_min hgE hgS),
      (min_le_right _ _).trans ((min_le_right _ _).trans hgS32)⟩
  refine ⟨delta, rate⁻¹, Creg, siteThresholdConst Cinj, ep, ⟨hdelta, hdelta4⟩,
    inv_pos.2 hrate, ⟨g, hg⟩, ?_⟩
  intro gamma hgamma P hP nu m
  let M := CoarseObservables.cutoffABKModel P hP nu
  have hMcs := CoarseObservables.cutoffABKModel_cstar P hP nu
  let gamma32 : 0 < gamma ∧ gamma ≤ 1 / 32 := ⟨hgamma.1, hgamma.2.trans hg.2⟩
  have hg' := hgamma.2
  have hgT' := hg'.trans ((min_le_left (min gT gP) _).trans (min_le_left _ _))
  have hgP' := hg'.trans ((min_le_left (min gT gP) _).trans (min_le_right _ _))
  have hgE' := hg'.trans ((min_le_right (min gT gP) _).trans (min_le_left _ _))
  have hgS' := hg'.trans ((min_le_right (min gT gP) _).trans (min_le_right _ _))
  have htranslate (j : ShellSequence d) :
      translatedExitDepth M Creg (siteThresholdConst Cinj) ep m 0 j =
        centeredExitDepth M Creg (siteThresholdConst Cinj) ep m j := by
    unfold translatedExitDepth
    rw [show ShellField.translateSequence (0 : Vec d) j = j from
      funext fun n => ShellField.translate_zero _]
  constructor
  · intro N hN
    have hNtail := htail M hMcs hgP' ep (hacc gamma hgamma.1 hgE') m 0 N hN
    simp only [htranslate] at hNtail
    refine hNtail.trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have hgammaInv : 0 ≤ gamma⁻¹ := inv_nonneg.2 hgamma.1.le
    have hlog : 0 ≤ |Real.log gamma| ^ (-6 : ℤ) := zpow_nonneg (abs_nonneg _) _
    have hpow : 0 ≤ (3 : ℝ) ^ N := by positivity
    rw [inv_inv]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hgammaInv) hlog) hpow)
  · intro j y hy negative L K hL t ht hthreshold x hx
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    obtain ⟨n, hn, h16, hsmall, htime⟩ :=
      hscale gamma hgamma.1 hgS' nu.1 t nu.2 ht' m y hthreshold
    let k := (m - n).toNat
    have hk : (k : ℤ) = m - n := by dsimp only [k]; omega
    have hnk : m - (k : ℤ) = n := by omega
    have hratio : (3 : ℝ) ^ m / (3 : ℝ) ^ n = (3 : ℝ) ^ k := by
      rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← hk, zpow_natCast]
    rw [hratio] at h16 hsmall htime
    have hYk : translatedExitDepth M Creg (siteThresholdConst Cinj) ep m 0 j.1 ≤ (k : ℕ∞) := by
      rw [htranslate, hy, ENat.natCast_le_natCast]
      omega
    let T := lengthTimeScale nu.1 cstar gamma ((3 : ℝ) ^ n)
    have hT : 0 < T := by
      dsimp only [T]
      rw [exit_diffusive_time_eq]
      have hγ := hgamma.1
      have := nu.2
      positivity
    have hLaplace := exit_admissible_laplace_at_scale M hcstar hCinj hep.1.le hCtors
      gamma32 0 m k h16 j negative hYk L K hL q hqf
      (fun U hU T hT hup x hx => (hone L K hL.1 U hU T hT hup x hx).trans (le_max_left _ _))
      (fun a => htors M hMcs gamma32 hgT' (Gauge.translateOmegaReg 0 j) negative (m - (k : ℤ)) a)
      x hx
    dsimp only at hLaplace
    rw [hnk] at hLaplace
    have hLaplace' : (∫⁻ w, discountedStoppingWeight T⁻¹
        (ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m))) w ∂(L x).toMeasure) ≤
        ENNReal.ofReal (Real.exp (-(ce * (3 : ℝ) ^ k))) := by
      rw [show -(ce * (3 : ℝ) ^ k) = -ce * (3 : ℝ) ^ k by ring]
      exact hLaplace.trans (centered_exit_contraction_pow_le q hq0 hq1 _ ((3 : ℝ) ^ k))
    have hU := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)).isOpen
    refine (exit_probability_le_of_laplace (L x).toMeasure _ hU t hT hce htime hsmall hLaplace').trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    let b := displacementMinScale nu.1 cstar gamma (t : ℝ) m
    have hb : 0 ≤ b := by
      dsimp only [b, displacementMinScale]
      have hγ := hgamma.1
      have := nu.2
      positivity
    have hr : rate ≤ ce * delta ^ (2 : ℕ) / 2 := min_le_right _ _
    calc
      -(ce * delta ^ (2 : ℕ) / 2) * b ≤ -(rate * b) := by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hr hb)
      _ = -b / rate⁻¹ := by rw [div_inv_eq_mul]; ring

private theorem centered_exitThresholdRate_le {gamma : ℝ} (hg : 0 < gamma)
    (hg1 : gamma ≤ Real.exp (-1)) :
    exitThresholdRate gamma ≤ gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ) := by
  have hlog : Real.log gamma ≤ -1 := by
    simpa only [Real.log_exp] using Real.log_le_log hg hg1
  have hL : 0 < |Real.log gamma| := abs_pos.mpr (by linarith only [hlog])
  have hmono : |Real.log gamma| ^ (6 : ℕ) ≤ (1 + |Real.log gamma|) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hL.le (by linarith) _
  unfold exitThresholdRate
  simp only [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity) (by positivity)).2 hmono) (inv_nonneg.mpr hg.le)

private theorem centered_ae_threshold_lt_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Ω → ℝ≥0∞} {a u0 : ℝ} (ha : 0 < a)
    (hS : ∀ u ≥ u0, μ {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (Real.exp (-(a * u)))) :
    ∀ᵐ j ∂μ, S j < ⊤ := by
  have hlim : Tendsto (fun u : ℝ => ENNReal.ofReal (Real.exp (-(a * u)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_apply, id_eq] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha))
  have hzero : μ {j | S j = ⊤} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop u0] with u hu
    refine (measure_mono ?_).trans (hS u hu)
    intro j hj
    change S j = ⊤ at hj
    change ENNReal.ofReal u < S j
    rw [hj]
    exact ENNReal.ofReal_lt_top
  rw [ae_iff]
  simpa only [not_lt_top_iff] using hzero

/-- The probability-one centered exit event is the regular event intersected
with the finite-threshold event, as in §7. -/
theorem event_centeredExit_of_finite :
    ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (c C delta Creg C₀ ep : ℝ) (g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}),
      0 < c ∧ 0 < C ∧ delta ∈ Ioc (0 : ℝ) (1 / 4) ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (m : ℤ) (l : ℕ+),
      let S := centeredDyadicExitThreshold P hP delta Creg C₀ ep m l
      Measurable S ∧
      (∀ u : ℝ, 0 ≤ u →
        P.toMeasure {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
      isCenteredExitEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ cstar c P m l S
        (OmegaReg d gamma ∩ {j | S j < ⊤}) := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨delta, D, Creg, C₀, ep, hdelta, hD, gD, hdepth⟩ :=
    centered_admissible_exit d hd cstar hcstar
  let u0 := 3 * (16 * delta ^ (-2 : ℝ))
  have hu0 : 0 < u0 := by dsimp only [u0]; have := hdelta.1; positivity
  let c := min (D⁻¹ / (2 * u0)) D⁻¹
  have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hD)
  let A := max (2 * Real.log 2 * D) 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨gA, hgA, hAcut⟩ := exists_exitThresholdRate_ge A hA
  let g0 := min gD.1 (min gA (Real.exp (-1)))
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min gD.2.1 (lt_min hgA (Real.exp_pos _)), (min_le_left _ _).trans gD.2.2⟩
  refine ⟨c, Real.exp (c * u0), delta, Creg, C₀, ep, ⟨g0, hg0⟩,
    hc, Real.exp_pos _, hdelta, ?_⟩
  intro gamma hg P hP m l S
  let nu := Cellprob.cellDyadicViscosity l.val
  let Y := centeredExitDepth (CoarseObservables.cutoffABKModel P hP nu) Creg C₀ ep m
  have hgD' : gamma ≤ gD.1 := hg.2.trans (min_le_left _ _)
  have hgA' : gamma ≤ gA := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hge : gamma ≤ Real.exp (-1) := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrate := hAcut gamma hg.1 hgA'
  have hrate1 : 1 ≤ exitThresholdRate gamma := (le_max_right _ _).trans hrate
  have haRate := zero_lt_one.trans_le hrate1
  have hlog := centered_exitThresholdRate_le hg.1 hge
  obtain ⟨htail, hexit⟩ := hdepth gamma ⟨hg.1, hgD'⟩ P hP nu m
  have hSm : Measurable S := (measurable_exitThreshold _ _).comp
    (centeredExitDepth_measurable _ _ _ _ _)
  have hraw (N : ℕ) (hN : 1 ≤ N) : P.toMeasure {j | (N : ℕ∞) < Y j} ≤
      ENNReal.ofReal (2 * Real.exp (-(D⁻¹ * exitThresholdRate gamma * (3 : ℝ) ^ N))) := by
    refine (htail N hN).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    apply neg_le_neg
    rw [mul_assoc D⁻¹ gamma⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hD.le)) (by positivity)
  have ha : 0 < D⁻¹ * exitThresholdRate gamma := by positivity
  have ha2 : 2 * Real.log 2 ≤ D⁻¹ * exitThresholdRate gamma := by
    rw [inv_mul_eq_div, le_div_iff₀ hD]
    exact (le_max_left _ _).trans hrate
  have hfirst (u : ℝ) (hu : u0 ≤ u) : P.toMeasure {j | ENNReal.ofReal u < S j} ≤
      ENNReal.ofReal (Real.exp (-(c * exitThresholdRate gamma * u))) := by
    refine (measure_exitThreshold_gt_le_exp P.toMeasure Y hdelta.1
      (hdelta.2.trans (by norm_num)) ((hg.2.trans hg0.2).trans (by norm_num)) ha ha2 hraw hu).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [neg_mul, show D⁻¹ * exitThresholdRate gamma / (2 * u0) =
      (D⁻¹ / (2 * u0)) * exitThresholdRate gamma by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) haRate.le) (hu0.le.trans hu))
  have hcRate : 0 < c * exitThresholdRate gamma := mul_pos hc haRate
  refine ⟨hSm, ?_, ?_⟩
  · exact measure_exitThreshold_gt_le_uniform P.toMeasure S hc
      (le_mul_of_one_le_right hc.le hrate1) hu0.le (fun u hu => by
        simpa only [neg_mul] using hfirst u hu)
  · have hfin := centered_ae_threshold_lt_top P.toMeasure hcRate hfirst
    have hregM := Model.omegaReg_measurableSet (d := d) gamma
    have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
      (mem_ae_iff_prob_eq_one hregM).2 (Model.omegaReg_measure_eq_one P hP)
    have hEm : MeasurableSet (OmegaReg d gamma ∩ {j | S j < ⊤}) :=
      hregM.inter (measurableSet_lt hSm measurable_const)
    refine ⟨hEm, (mem_ae_iff_prob_eq_one hEm).mp (hreg.and hfin), inter_subset_left, ?_⟩
    intro j negative sample signed t ht b htrigger x hx
    have hjfin := j.2.2
    have hYfin : Y j.1 ≠ ⊤ := by
      intro he
      change exitThreshold delta gamma (Y j.1) < ⊤ at hjfin
      simp only [exitThreshold, he, ite_true, lt_self_iff_false] at hjfin
    have hy := ENat.natCast_toNat hYfin
    have hS : S j.1 = ENNReal.ofReal (16 * displacementScale delta gamma (Y j.1).toNat) := by
      change exitThreshold delta gamma (Y j.1) = _
      conv_lhs => rw [← hy, exitThreshold_natCast]
      unfold exitThresholdCoefficient displacementScale
      ring_nf
    have hb0 : 0 ≤ b := by
      dsimp only [b, displacementMinScale]
      have := hg.1
      have := nu.2
      positivity
    rw [hS] at htrigger
    have hdepthTrigger := (ENNReal.ofReal_le_ofReal_iff hb0).mp htrigger
    let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans hg0.2⟩
    let L := Viscous.livePathLawFor hd hsmall signed nu
    have hL : IsViscousPathFamily hsmall signed nu L :=
      Viscous.livePathLawFor_isViscousPathFamily hd hsmall signed nu
    obtain ⟨K, hK⟩ := viscous_admissible_exit_family hd hsmall sample nu negative L hL
    refine (hexit sample (Y j.1).toNat hy.symm negative L K hK t ht hdepthTrigger x hx).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    change -b / D ≤ -c * b
    rw [div_eq_mul_inv, neg_mul, mul_comm b]
    have hcD : c ≤ D⁻¹ := min_le_right _ _
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hcD) hb0

/-- The probability-one events in §8 for the literal centered dyadic threshold. -/
theorem centeredExitEventExistsStmt_cond : centeredExitEventExistsStmt := by
  intro d hd cstar hcstar
  obtain ⟨c, C, delta, Creg, C₀, ep, g₀, hc, hC, hdelta, hmain⟩ :=
    event_centeredExit_of_finite d hd cstar hcstar
  refine ⟨c, C, delta, Creg, C₀, ep, g₀, hc, hC, hdelta, ?_⟩
  intro gamma hg P hP m l S
  obtain ⟨hS, htail, hD⟩ := hmain gamma hg P hP m l
  exact ⟨hS, htail, OmegaReg d gamma ∩ {j | S j < ⊤}, hD⟩

end SpontaneousStochasticity.Event
