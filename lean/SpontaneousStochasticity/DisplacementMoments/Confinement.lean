module

public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Threshold.Confinement
public import SpontaneousStochasticity.Threshold.Smallness
import SpontaneousStochasticity.Threshold.Transfer

/-! # Confinement at a common scale for the two viscous laws -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

private theorem confinement_threshold_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → ℝ≥0∞} (hS : Measurable S) {q C : ℝ} (hq : 0 < q)
    (h : eLpNorm (fun j => (S j).toReal) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C) :
    (∫⁻ j, ENNReal.ofReal (S j).toReal ^ q ∂μ) ≤ ENNReal.ofReal C ^ q := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hS.ennreal_toReal.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, one_div, ENNReal.rpow_inv_le_iff hq] at h
  simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h

private theorem confinement_cutoff_pos {c : ℝ} (hc : 0 < c) (K : ℝ)
    (hK : K = max 1 (Real.sqrt (100 / c))) :
    1 ≤ K ∧ 100 ≤ c * K ^ (2 : ℕ) := by
  rw [hK]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg (100 / c))
    (le_max_right 1 (Real.sqrt (100 / c))) 2
  rw [Real.sq_sqrt (by positivity)] at h
  exact ⟨le_max_left _ _, by rwa [div_le_iff₀ hc, mul_comm] at h⟩

/-- At fixed viscosity and time, the ABK selector built from the SS origin thresholds
has moments throughout the reduced range. On a common event it enforces every
larger cube's exit trigger, for any viscous family of either sign. -/
theorem viscous_displacement_confinement (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C K g0 : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ K ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) (t : NNReal), 0 < t →
        ∃ S : ℤ → ShellSequence d → ℝ,
          (∀ k, Measurable (S k)) ∧ (∀ k j, 0 ≤ S k j) ∧
          let L := K * Real.sqrt (1 + |Real.log gamma|) * intrinsicScale nu.1 cstar gamma (t : ℝ)
          let m := confinementScale S L
          Measurable m ∧
          (∀ q : ℝ, 1 ≤ q → q ≤ c * Threshold.exitThresholdRate gamma →
            (∀ k, (∫⁻ j, ENNReal.ofReal (S k j) ^ (2 * q) ∂P.toMeasure) ≤
              ENNReal.ofReal C ^ (2 * q)) ∧
            (∫⁻ j, ENNReal.ofReal ((3 : ℝ) ^ m j) ^ q ∂P.toMeasure) ≤
              ENNReal.ofReal (2187 / 2 * C ^ (2 : ℕ) * L) ^ q) ∧
          ∀ᵐ j ∂P.toMeasure,
            IsConfinementScale (fun n => widenedScale (fun k => S k j) n) L (m j) ∧
            ⌈Real.log L / Real.log 3⌉ ≤ m j ∧
            100 * |Real.log gamma| ≤ (2 * c) * displacementMinScale nu.1 cstar gamma (t : ℝ) (m j) ∧
            (∀ k : ℤ, m j ≤ k → S k j ≤ displacementMinScale nu.1 cstar gamma (t : ℝ) k) ∧
            ∃ hj : j ∈ OmegaReg d gamma,
              ∀ (negative : Bool) (F : Vec d → PathLaw d),
                IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
                  (if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩) nu F →
                ∀ k : ℤ, m j ≤ k →
                  (F 0).toMeasure {w |
                    ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ k)) w ≤ (t : ℝ≥0∞)} ≤
                    ENNReal.ofReal (Real.exp (-(2 * c) * displacementMinScale nu.1 cstar gamma (t : ℝ) k)) := by
  classical
  obtain ⟨a, B, _, delta, g, ha, _, _, _, hg, hthreshold⟩ :=
    Threshold.viscous_exit_threshold d hd cstar hcstar
  let c := a / 2
  let C := max B 1
  let K := max 1 (Real.sqrt (100 / a))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 1 ≤ C := le_max_right _ _
  obtain ⟨hK, haK⟩ := confinement_cutoff_pos ha K rfl
  obtain ⟨gRate, hgRate, hRate⟩ := Threshold.exists_exitThresholdRate_ge c⁻¹ (inv_pos.mpr hc)
  let g0 := min g (min cstar gRate)
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min hg.1 (lt_min hcstar hgRate), (min_le_left _ _).trans hg.2⟩
  refine ⟨c, C, K, g0, hc, hC, hK, hg0, ?_⟩
  intro gamma hgamma P hP nu t ht
  have hgg : gamma ≤ g := hgamma.2.trans (min_le_left _ _)
  have hgc : gamma ≤ cstar := hgamma.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg1 : gamma < 1 := (hgamma.2.trans hg0.2).trans_lt (by norm_num)
  have hq1 : 1 ≤ c * Threshold.exitThresholdRate gamma := by
    have h := hRate gamma hgamma.1
      (hgamma.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← div_le_iff₀' hc, one_div]
    exact h
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  choose Y _ _ hY using fun k => hthreshold gamma ⟨hgamma.1, hgg⟩ P hP nu k
  let T (k : ℤ) := fun j => Threshold.exitThreshold delta gamma (Y k 0 j)
  let S (k : ℤ) := fun j => (T k j).toReal
  have hTm (k : ℤ) : Measurable (T k) := (hY k 0).1
  have hSm (k : ℤ) : Measurable (S k) := (hTm k).ennreal_toReal
  have hS0 (k : ℤ) (j : ShellSequence d) : 0 ≤ S k j := ENNReal.toReal_nonneg
  have hS (q : ℝ) (hq : 1 ≤ q) (hqc : q ≤ c * Threshold.exitThresholdRate gamma) (k : ℤ) :
      (∫⁻ j, ENNReal.ofReal (S k j) ^ (2 * q) ∂P.toMeasure) ≤ ENNReal.ofReal C ^ (2 * q) := by
    have hq' : 1 ≤ 2 * q := by linarith only [hq]
    have hqc' : 2 * q ≤ a * Threshold.exitThresholdRate gamma := by
      have h := mul_le_mul_of_nonneg_left hqc (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← mul_assoc, show 2 * c = a by dsimp only [c]; ring] at h
    exact confinement_threshold_moment (hTm k) (zero_lt_one.trans_le hq')
      (((hY k 0).2.2.2.2.1 _ hq' hqc').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hconf (q : ℝ) (hq : 1 ≤ q) (hqc : q ≤ c * Threshold.exitThresholdRate gamma) :=
    Threshold.exit_threshold_confinement P.toMeasure hSm hS0 nu.2 hcstar hgamma.1 hg1 hgc htR
      hK ha haK hC hq (hS q hq hqc)
  obtain ⟨hm, hmAE, _⟩ := hconf 1 le_rfl hq1
  refine ⟨S, hSm, hS0, hm, fun q hq hqc => ⟨hS q hq hqc, (hconf q hq hqc).2.2⟩, ?_⟩
  have hExit := ae_all_iff.2 fun k : ℤ => (hY k 0).2.2.2.2.2.2
  filter_upwards [hmAE, hExit] with j hj hjExit
  obtain ⟨hscale, hmin, hlog, htrigger⟩ := hj
  have heq : 2 * c = a := by dsimp only [c]; ring
  refine ⟨hscale, hmin, heq ▸ hlog, htrigger, (hjExit 0).choose, ?_⟩
  rw [heq]
  intro negative F hF k hk
  obtain ⟨hreg, hTfinite, hExitK⟩ := hjExit k
  have hTk : T k j ≤ ENNReal.ofReal (displacementMinScale nu.1 cstar gamma (t : ℝ) k) := by
    have hfin : T k j < ⊤ := hTfinite
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (htrigger k hk)
  exact hExitK negative F hF t ht hTk 0 (by
    intro i _
    have hr : 0 < (3 : ℝ) ^ (k - 1) / 2 := by positivity
    simpa only [mem_Ioo, Pi.zero_apply, zero_sub, zero_add, neg_lt_zero] using And.intro hr hr)

end SpontaneousStochasticity.DisplacementMoments
