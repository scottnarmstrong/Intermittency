module

public import SpontaneousStochasticity.Threshold.Tails
public import SpontaneousStochasticity.Threshold.Moments
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Gauge.Cutoff
public import Algsuperdiff.Section5.Support.AuxiliaryScale
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.Threshold
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The translated threshold estimates for the viscous path laws -/

public section

namespace SpontaneousStochasticity.Threshold

open Homogenization MarkovProcess MeasureTheory Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Topology

private theorem abs_log_rate_bounds {gamma : ℝ} (hg : 0 < gamma)
    (hg1 : gamma ≤ Real.exp (-1)) :
    exitThresholdRate gamma ≤ gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ) ∧
      gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ) ≤ 64 * exitThresholdRate gamma := by
  have hlog : Real.log gamma ≤ -1 := by
    simpa only [Real.log_exp] using Real.log_le_log hg hg1
  have hlog1 : 1 ≤ |Real.log gamma| := by
    rw [abs_of_nonpos (by linarith only [hlog])]
    linarith only [hlog]
  let L := |Real.log gamma|
  have hL : 0 < L := zero_lt_one.trans_le hlog1
  have hL' : 0 < 1 + L := by positivity
  have hpow : (1 + L) ^ (6 : ℕ) ≤ 64 * L ^ (6 : ℕ) := by
    calc
      _ ≤ (2 * L) ^ (6 : ℕ) :=
        pow_le_pow_left₀ hL'.le (by linarith only [hlog1]) _
      _ = _ := by ring
  have hmono : L ^ (6 : ℕ) ≤ (1 + L) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hL.le (by linarith) _
  change gamma⁻¹ * (1 + L) ^ (-6 : ℤ) ≤ gamma⁻¹ * L ^ (-6 : ℤ) ∧
    gamma⁻¹ * L ^ (-6 : ℤ) ≤ 64 * (gamma⁻¹ * (1 + L) ^ (-6 : ℤ))
  simp only [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  constructor
  · exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (by positivity) (by positivity)).2 hmono) (inv_nonneg.mpr hg.le)
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    exact hpow

private theorem ae_exitThreshold_lt_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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

private theorem real_exit_tail_of_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Ω → ℝ≥0∞} (hfin : ∀ᵐ j ∂μ, S j < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    μ {j | u < (S j).toReal} = μ {j | ENNReal.ofReal u < S j} := by
  apply measure_congr
  filter_upwards [hfin] with j hj
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hj.ne).symm

/-- The exit threshold is the same for the two signs. Its law, tails and
moments hold uniformly in the center, viscosity and cube index. The almost
sure assertion quantifies over both signs, all eligible times and every
inner start, and applies to any family with the viscous characterization. -/
theorem viscous_exit_threshold (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C u0 delta g0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < u0 ∧ delta ∈ Ioc (0 : ℝ) (1 / 4) ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) (m : ℤ),
      ∃ Y : Vec d → ShellSequence d → ℕ∞,
        (∀ z, Measurable (Y z)) ∧
        (∀ z j, Y z j = Y 0 (ShellField.translateSequence z j)) ∧
        ∀ z : Vec d,
          let S := fun j => exitThreshold delta gamma (Y z j)
          Measurable S ∧
          P.toMeasure.map S = P.toMeasure.map (fun j => exitThreshold delta gamma (Y 0 j)) ∧
          (∀ u ≥ u0, P.toMeasure {j | ENNReal.ofReal u < S j} ≤
            ENNReal.ofReal (Real.exp (-(c * exitThresholdRate gamma * u)))) ∧
          (∀ u ≥ 0, P.toMeasure {j | ENNReal.ofReal u < S j} ≤
            ENNReal.ofReal (C * Real.exp (-c * u))) ∧
          (∀ p : ℝ, 1 ≤ p → p ≤ c * exitThresholdRate gamma →
            eLpNorm (fun j => (S j).toReal) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C) ∧
          (let p := (c / 64) * gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ)
           1 ≤ p ∧ eLpNorm (fun j => (S j).toReal) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal C) ∧
          ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma, S j < ⊤ ∧
            ∀ (negative : Bool) (L : Vec d → PathLaw d),
            IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
              (if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩) nu L →
            ∀ (t : NNReal), 0 < t →
              S j ≤ ENNReal.ofReal (displacementMinScale nu.1 cstar gamma (t : ℝ) m) →
            ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
              (L x).toMeasure {w |
                ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
                ENNReal.ofReal (Real.exp (-c * displacementMinScale nu.1 cstar gamma (t : ℝ) m)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨delta, D, gD, hdelta, hD, hgD, hdepth⟩ :=
    Goodexit.admissible_cube_exit_threshold d hd cstar hcstar
  let u0 := 3 * (16 * delta ^ (-2 : ℝ))
  have hu0 : 0 < u0 := by dsimp only [u0]; have := hdelta.1; positivity
  let c := min (D⁻¹ / (2 * u0)) D⁻¹
  have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hD)
  let C := max (Real.exp (c * u0)) (u0 + 4)
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_left _ _)
  let A := max (2 * Real.log 2 * D) (max 1 (64 / c))
  have hA : 0 < A := zero_lt_one.trans_le ((le_max_left (1 : ℝ) _).trans (le_max_right _ _))
  obtain ⟨gA, hgA, hAcut⟩ := exists_exitThresholdRate_ge A hA
  let g0 := min gD (min gA (Real.exp (-1)))
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min hgD.1 (lt_min hgA (Real.exp_pos _)), (min_le_left _ _).trans hgD.2⟩
  refine ⟨c, C, u0, delta, g0, hc, hC, hu0, hdelta, hg0, ?_⟩
  intro gamma hg P hP nu m
  have hgD' : gamma ≤ gD := hg.2.trans (min_le_left _ _)
  have hgA' : gamma ≤ gA := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hge : gamma ≤ Real.exp (-1) := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrate := hAcut gamma hg.1 hgA'
  have hrate1 : 1 ≤ exitThresholdRate gamma :=
    (le_max_left (1 : ℝ) _).trans ((le_max_right _ _).trans hrate)
  have haRate : 0 < exitThresholdRate gamma := zero_lt_one.trans_le hrate1
  have hlog := abs_log_rate_bounds hg.1 hge
  obtain ⟨Y, hY, _, htrans, htail, hexit⟩ := hdepth gamma ⟨hg.1, hgD'⟩ P hP nu.1 nu.2 m
  refine ⟨Y, hY, htrans, ?_⟩
  intro z S
  have hSm : Measurable S := (measurable_exitThreshold _ _).comp (hY z)
  have hraw : ∀ N : ℕ, 1 ≤ N → P.toMeasure {j | (N : ℕ∞) < Y z j} ≤
      ENNReal.ofReal (2 * Real.exp (-(D⁻¹ * exitThresholdRate gamma * (3 : ℝ) ^ N))) := by
    intro N hN
    refine (htail z N hN).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    apply neg_le_neg
    rw [mul_assoc D⁻¹ gamma⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog.1 (inv_nonneg.mpr hD.le))
      (by positivity : 0 ≤ (3 : ℝ) ^ N)
  have ha : 0 < D⁻¹ * exitThresholdRate gamma := by positivity
  have ha2 : 2 * Real.log 2 ≤ D⁻¹ * exitThresholdRate gamma := by
    rw [inv_mul_eq_div, le_div_iff₀ hD]
    exact (le_max_left _ _).trans hrate
  have hfirst : ∀ u ≥ u0, P.toMeasure {j | ENNReal.ofReal u < S j} ≤
      ENNReal.ofReal (Real.exp (-(c * exitThresholdRate gamma * u))) := by
    intro u hu
    refine (measure_exitThreshold_gt_le_exp P.toMeasure (Y z) hdelta.1
      (hdelta.2.trans (by norm_num)) ((hg.2.trans hg0.2).trans (by norm_num)) ha ha2 hraw hu).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [neg_mul, show D⁻¹ * exitThresholdRate gamma / (2 * u0) =
      (D⁻¹ / (2 * u0)) * exitThresholdRate gamma by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) haRate.le) (hu0.le.trans hu))
  have ha' : 0 < c * exitThresholdRate gamma := mul_pos hc haRate
  have hfin := ae_exitThreshold_lt_top P.toMeasure ha' hfirst
  have hmoment (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ c * exitThresholdRate gamma) :
      eLpNorm (fun j => (S j).toReal) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C := by
    refine (eLpNorm_exit_moment_le P.toMeasure hSm.ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) hu0.le hp ha' (fun u hu => ?_)).trans ?_
    · rw [real_exit_tail_of_ennreal P.toMeasure hfin (hu0.le.trans hu)]
      exact hfirst u hu
    · apply ENNReal.ofReal_le_ofReal
      have h := (div_le_iff₀ ha').2 (mul_le_mul_of_nonneg_left hp' (by norm_num : (0 : ℝ) ≤ 4))
      exact (add_le_add_right h _).trans (le_max_right _ _)
  refine ⟨hSm, map_exitThreshold_translate hP delta Y hY htrans z, hfirst, ?_, hmoment, ?_, ?_⟩
  · intro u hu
    have hc' : c ≤ c * exitThresholdRate gamma := le_mul_of_one_le_right hc.le hrate1
    have h := measure_exitThreshold_gt_le_uniform P.toMeasure S hc hc' hu0.le
      (fun u hu => by simpa only [neg_mul] using hfirst u hu) u hu
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · dsimp only
    have hp : 1 ≤ (c / 64) * gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ) := by
      have h := ((le_max_right (1 : ℝ) _).trans (le_max_right _ _)).trans (hrate.trans hlog.1)
      have hh := mul_le_mul_of_nonneg_left h (div_pos hc (by norm_num : (0 : ℝ) < 64)).le
      rw [show c / 64 * (64 / c) = 1 by field_simp, ← mul_assoc] at hh
      exact hh
    refine ⟨hp, hmoment _ hp ?_⟩
    rw [mul_assoc]
    calc
      _ ≤ (c / 64) * (64 * exitThresholdRate gamma) :=
        mul_le_mul_of_nonneg_left hlog.2 (by positivity)
      _ = _ := by ring
  · have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
    filter_upwards [hfin, hreg] with j hjfin hj
    refine ⟨hj, hjfin, ?_⟩
    intro negative L hL t ht hb x hx
    have hYfin : Y z j ≠ ⊤ := by
      intro he
      simp only [S, exitThreshold, he, ite_true, lt_self_iff_false] at hjfin
    have hy := ENat.natCast_toNat hYfin
    have hS : S j = ENNReal.ofReal (16 * displacementScale delta gamma (Y z j).toNat) := by
      change exitThreshold delta gamma (Y z j) = _
      conv_lhs => rw [← hy, exitThreshold_natCast]
      unfold exitThresholdCoefficient displacementScale
      ring_nf
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    have hb0 : 0 ≤ displacementMinScale nu.1 cstar gamma (t : ℝ) m := by
      unfold displacementMinScale
      have := hg.1
      have := nu.2
      positivity
    rw [hS] at hb
    have htrigger := (ENNReal.ofReal_le_ofReal_iff hb0).mp hb
    obtain ⟨K, hK⟩ :=
      viscous_admissible_exit_family hd ⟨hg.1, hg.2.trans hg0.2⟩ ⟨j, hj⟩ nu negative L hL
    refine (hexit z ⟨j, hj⟩ (Y z j).toNat hy.symm negative L K hK t ht htrigger x hx).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [div_eq_mul_inv, neg_mul, mul_comm (displacementMinScale _ _ _ _ _)]
    have hcD : c ≤ D⁻¹ := min_le_right _ _
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hcD) hb0

/-- The introductory exit estimate uses the same constant in its
unshifted logarithmic moment exponent and its quenched decay rate. -/
theorem viscous_exit_threshold_intro (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) (m : ℤ),
      ∃ S : Vec d → ShellSequence d → ℝ≥0∞,
        ∀ z : Vec d,
          Measurable (S z) ∧ P.toMeasure.map (S z) = P.toMeasure.map (S 0) ∧
          (let p := c * gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ)
           1 ≤ p ∧ eLpNorm (fun j => (S z j).toReal) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal C) ∧
          (∀ u ≥ 0, P.toMeasure {j | ENNReal.ofReal u < S z j} ≤
            ENNReal.ofReal (C * Real.exp (-c * u))) ∧
          ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma, S z j < ⊤ ∧
            ∀ (negative : Bool) (L : Vec d → PathLaw d),
            IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
              (if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩) nu L →
            ∀ (t : NNReal), 0 < t →
              S z j ≤ ENNReal.ofReal (displacementMinScale nu.1 cstar gamma (t : ℝ) m) →
            ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
              (L x).toMeasure {w |
                ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
                ENNReal.ofReal (Real.exp (-c * displacementMinScale nu.1 cstar gamma (t : ℝ) m)) := by
  obtain ⟨c, C, _, delta, g0, hc, hC, _, hdelta, hg0, hmain⟩ :=
    viscous_exit_threshold d hd cstar hcstar
  have hc' : c / 64 ≤ c := div_le_self hc.le (by norm_num)
  refine ⟨c / 64, C, g0, by positivity, hC, hg0, ?_⟩
  intro gamma hg P hP nu m
  obtain ⟨Y, _, _, hY⟩ := hmain gamma hg P hP nu m
  refine ⟨fun z j => exitThreshold delta gamma (Y z j), ?_⟩
  intro z
  obtain ⟨hSm, hmap, _, htail, _, hmom, hexit⟩ := hY z
  refine ⟨hSm, hmap, hmom, ?_, ?_⟩
  · intro u hu
    exact (htail u hu).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') hu)) hC.le))
  · filter_upwards [hexit] with j hj
    obtain ⟨hj, hfin, hbound⟩ := hj
    refine ⟨hj, hfin, ?_⟩
    intro negative L hL t ht hb x hx
    refine (hbound negative L hL t ht hb x hx).trans ?_
    have hb0 : 0 ≤ displacementMinScale nu.1 cstar gamma (t : ℝ) m := by
      unfold displacementMinScale
      have := nu.2
      have := hg.1
      positivity
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc') hb0))

end SpontaneousStochasticity.Threshold
