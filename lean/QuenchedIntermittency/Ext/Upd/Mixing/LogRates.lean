module

public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QuenchedIntermittency.Common.Rates.LogRateMul
import IntermittentField.Exponents.Quenched.Prob

/-! Exponential thresholds for upper rates, and the Markov estimate on a single conull event. -/

public section

open Filter MeasureTheory Topology
open QuenchedIntermittency.Common
open scoped ENNReal

namespace QuenchedIntermittency

private theorem depthLog_pos (k : ℕ) : 0 < ((k : ℝ) + 2) * Real.log 3 :=
  mul_pos (by positivity) (Real.log_pos (by norm_num))

private theorem logRate_ofReal_exp (k : ℕ) (a : ℝ) :
    ENNReal.log (ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3)))) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = (a : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
    mul_assoc, mul_inv_cancel₀ (depthLog_pos k).ne', mul_one]

/-- A real exponential threshold for a sequence whose upper rate is strictly below a. -/
theorem qmix_eventually_le_exp {S : ℕ → ℝ≥0∞} {a : ℝ} (ha : upperLogRate S < (a : EReal)) :
    ∀ᶠ k in atTop, S k ≤ ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3))) := by
  filter_upwards [eventually_lt_of_limsup_lt ha] with k hk
  by_contra h
  have hh := qicommon_logRate_mono (le_of_not_ge h) k
  rw [logRate_ofReal_exp] at hh
  exact hk.not_ge hh

/-- An eventual exponential bound implies an upper rate bound. -/
theorem qmix_upperLogRate_le_of_exp {S : ℕ → ℝ≥0∞} {a : ℝ}
    (h : ∀ᶠ k in atTop, S k ≤ ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3)))) :
    upperLogRate S ≤ (a : EReal) :=
  limsup_le_of_le (by isBoundedDefault) <| h.mono fun k hk ↦
    (qicommon_logRate_mono hk k).trans_eq (logRate_ofReal_exp k a)

/-- Below the upper rate, the exponential threshold is reached at arbitrarily large depths. -/
theorem qmix_frequently_exp_le {S : ℕ → ℝ≥0∞} {a : ℝ} (ha : (a : EReal) < upperLogRate S) :
    ∃ᶠ k : ℕ in atTop, ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3))) ≤ S k := by
  refine (frequently_lt_of_lt_limsup (by isBoundedDefault) ha).mono fun k hk ↦ ?_
  by_contra h
  have hh := qicommon_logRate_mono (le_of_not_ge h) k
  rw [logRate_ofReal_exp] at hh
  exact hk.not_ge hh

private theorem upperLogRate_const {c : ℝ} (hc : 0 < c) :
    upperLogRate (fun _ ↦ ENNReal.ofReal c) = 0 := by
  have hc' : Tendsto (fun k : ℕ ↦ Real.logb 3 c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht := qicommon_tendsto_logRate (x := fun _ ↦ ENNReal.ofReal c) (a := 0)
    (Eventually.of_forall fun _ ↦ ⟨ENNReal.ofReal_pos.2 hc, ENNReal.ofReal_lt_top⟩)
    (by simpa only [ENNReal.toReal_ofReal hc.le] using hc')
  exact ht.limsup_eq

/-- The upper rate of a sequence bounded below by a positive constant is nonnegative. -/
theorem qmix_upperLogRate_nonneg {S : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k in atTop, ENNReal.ofReal c ≤ S k) : 0 ≤ upperLogRate S := by
  rw [← upperLogRate_const hc]
  exact limsup_le_limsup (h.mono fun k hk ↦ qicommon_logRate_mono hk k)

/-- Reaching an exponential threshold at arbitrarily large depths bounds the upper rate below. -/
theorem qmix_le_upperLogRate_of_frequently_exp_le {S : ℕ → ℝ≥0∞} {a : ℝ}
    (h : ∃ᶠ k : ℕ in atTop,
      ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3))) ≤ S k) :
    (a : EReal) ≤ upperLogRate S :=
  le_limsup_of_frequently_le (h.mono fun k hk ↦
    (logRate_ofReal_exp k a).symm.le.trans (qicommon_logRate_mono hk k))

/-- A factor with asymptotically zero logarithmic rate eventually exceeds each negative
exponential threshold. -/
theorem qmix_eventually_exp_le_of_logb {b : ℕ → ℝ} (hb : ∀ᶠ k in atTop, 0 < b k)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (b k) / ((k : ℝ) + 2)) atTop (𝓝 0))
    {a : ℝ} (ha : a < 0) : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (Real.exp (a * (((k : ℝ) + 2) * Real.log 3))) ≤ ENNReal.ofReal (b k) := by
  have ht := qicommon_tendsto_logRate (x := fun k ↦ ENNReal.ofReal (b k))
    (hb.mono fun _ hk ↦ ⟨ENNReal.ofReal_pos.2 hk, ENNReal.ofReal_lt_top⟩)
    (hlim.congr' (hb.mono fun _ hk ↦ by simp only [ENNReal.toReal_ofReal hk.le]))
  have hlt : (a : EReal) < ((0 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 ha
  filter_upwards [ht.eventually (lt_mem_nhds hlt)] with k hk
  by_contra h
  have hh := qicommon_logRate_mono (le_of_not_ge h) k
  rw [logRate_ofReal_exp] at hh
  exact hk.not_ge hh

/-- A constant multiplicative factor does not increase a finite upper rate. -/
theorem qmix_upperLogRate_le_of_const_mul {S T : ℕ → ℝ≥0∞} {C a : ℝ} (hC : 0 < C)
    (ha : upperLogRate S ≤ (a : EReal)) (h : ∀ᶠ k in atTop, T k ≤ ENNReal.ofReal C * S k) :
    upperLogRate T ≤ (a : EReal) := by
  apply (limsup_le_iff).2
  intro r hr
  obtain ⟨s, hs, hsr⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  have hs' : a < s := EReal.coe_lt_coe_iff.1 hs
  have hmid : upperLogRate S < (((a + s) / 2 : ℝ) : EReal) :=
    ha.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hC' : upperLogRate (fun _ ↦ ENNReal.ofReal C) < (((s - a) / 2 : ℝ) : EReal) := by
    rw [upperLogRate_const hC, ← EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  filter_upwards [h, qmix_eventually_le_exp hmid, qmix_eventually_le_exp hC'] with k hTk hSk hCk
  have hT : T k ≤ ENNReal.ofReal (Real.exp (s * (((k : ℝ) + 2) * Real.log 3))) := by
    refine hTk.trans ((mul_le_mul' hCk hSk).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  exact ((qicommon_logRate_mono hT k).trans_eq (logRate_ofReal_exp k s)).trans_lt hsr

/-- Markov and Borel–Cantelli bound the rate of every sequence dominated pathwise by a common
measurable envelope whose expectation is bounded by the annealed sequence times a constant. -/
theorem qmix_ae_upperLogRate_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) {S : ℕ → ℝ≥0∞} {C a : ℝ}
    (hC : 0 ≤ C) (hS : upperLogRate S ≤ (a : EReal))
    (hE : ∀ k, ∫⁻ ω, ENNReal.ofReal (Z k ω) ∂P ≤ ENNReal.ofReal C * S k) :
    ∀ᵐ ω ∂P, ∀ T : ℕ → ℝ≥0∞, (∀ᶠ k in atTop, T k ≤ ENNReal.ofReal (Z k ω)) →
      upperLogRate T ≤ (a : EReal) := by
  have hmean : upperLogRate (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Z k ω) ∂P) ≤ (a : EReal) :=
    qmix_upperLogRate_le_of_const_mul (C := 1 + C) (by linarith) hS
      (Eventually.of_forall fun k ↦ (hE k).trans (by gcongr; linarith))
  have htail (r : ℚ) : a < (r : ℝ) →
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal (Z k ω) ≤ ENNReal.ofReal (Real.exp ((r : ℝ) * (((k : ℝ) + 2) * Real.log 3))) := by
    intro hr
    let ε := (r : ℝ) - a
    have hε : 0 < ε := sub_pos.2 hr
    have hmid : upperLogRate (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Z k ω) ∂P) <
        ((a + ε / 2 : ℝ) : EReal) := hmean.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    have hsub : Tendsto (fun N : ℕ ↦ N - 2) atTop atTop := by
      exact tendsto_atTop.2 fun k ↦ (eventually_ge_atTop (k + 2)).mono fun N hN ↦ by omega
    have hE' : ∀ᶠ N : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Z (N - 2) ω) ∂P ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (a + ε / 2))) := by
      filter_upwards [hsub.eventually (qmix_eventually_le_exp hmid), eventually_ge_atTop 2] with N hN h₂
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hN' : ((N - 2 : ℕ) : ℝ) + 2 = N := by
        rw [Nat.cast_sub h₂, Nat.cast_ofNat]; ring
      rw [hN'] at hN
      convert hN using 3
      ring
    have hae := IntermittentField.quenched_ae_eventually_le (X := fun N ↦ Z (N - 2)) P
      (Eventually.of_forall fun _ ↦ hZ _) a hε hE'
    filter_upwards [hae] with ω hω
    filter_upwards [(tendsto_add_atTop_nat 2).eventually hω] with k hk
    simp only [Nat.add_sub_cancel] at hk
    refine ENNReal.ofReal_le_ofReal (hk.trans_eq ?_)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    dsimp only [ε]
    ring
  have hAll : ∀ᵐ ω ∂P, ∀ r : {r : ℚ // a < (r : ℝ)}, ∀ᶠ k in atTop,
      ENNReal.ofReal (Z k ω) ≤ ENNReal.ofReal (Real.exp ((r.1 : ℝ) * (((k : ℝ) + 2) * Real.log 3))) :=
    ae_all_iff.2 fun r ↦ htail r.1 r.2
  filter_upwards [hAll] with ω hω T hT
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨s, hs, hsb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  obtain ⟨r, hr, hrs⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hs)
  have ht := (hT.and (hω ⟨r, hr⟩)).mono fun _ ⟨hTZ, hZr⟩ ↦ hTZ.trans hZr
  exact (qmix_upperLogRate_le_of_exp ht).trans
    ((EReal.coe_le_coe_iff.2 hrs.le).trans hsb.le)

end QuenchedIntermittency
