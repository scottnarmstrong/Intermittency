module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferA.Lemma
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # The shell-band weight in the splitting lemma

The `8p` moment of the indicator in AZ sections/08-weighted.tex:505.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.Weighted

open Classical in
/-- The shell-band moment from the Gaussian tail budget at order 8p. -/
theorem exists_eLpNorm_childBandWeight_le_of_budget (d : ℕ) [NeZero d] {cstar κ cT : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hcT : 0 < cT) :
    ∃ csg > (0 : ℝ),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc (0 : ℝ) (1 / 256) → 1 ≤ p →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      let K : ℝ := 2 + Real.log 2 + (1 + (d : ℝ) / 2) * Real.log 3
      Real.log 2 + (8 * p) * (K * (h : ℝ)) ≤ csg * (thetaOne cT cstar γ h) ^ 2 / 4 →
      ∀ (v : Window d) (cb : ℝ),
        eLpNorm (childWeight M.nu M.gamma (sigmaBar M) cb (thetaOne cT cstar γ h) h v 1)
          (ENNReal.ofReal (8 * p)) (completedLaw M) ≤ childWeightBound d γ h 1 := by
  obtain ⟨csg, hcsg, _, htail⟩ := windowShellSum_gaussian d
  refine ⟨csg, hcsg, ?_⟩
  intro γ p hγp hp M hM h h' K hbudget v cb
  have hγ : 0 < γ := hγp.1
  have hγ₁ : γ ≤ 1 := hγp.2.trans (by norm_num)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hh₄ := Range.four_le_block_length hγ hγp.2 hκ h'
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh₀ : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  let t := thetaOne cT cstar γ h / 2
  have ht : 0 < t := by dsimp [t, thetaOne]; positivity
  have hdecay : Real.log 2 + (8 * p) * (K * (h : ℝ)) ≤ csg * t ^ 2 :=
    hbudget.trans_eq (by dsimp only [t]; ring)
  have hlower : Real.exp (-K * (h : ℝ)) ≤ γ / badConstant d h := by
    have hglog := (Range.abs_log_le_inv_mul_block_length hγ hγ₁ hκ h').1.trans
      (Range.abs_log_le_inv_mul_block_length hγ hγ₁ hκ h').2
    have hlog : -2 * (h : ℝ) ≤ Real.log γ := by
      rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ₁)] at hglog
      linarith only [hglog]
    rw [← Real.exp_log (div_pos hγ (badConstant_pos _ _)), Real.exp_le_exp,
      Real.log_div hγ.ne' (badConstant_pos _ _).ne']
    unfold badConstant
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos three_pos _).ne', Real.log_rpow three_pos]
    have hlog₂ : Real.log 2 ≤ Real.log 2 * (h : ℝ) :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hh₁
    dsimp only [K]
    nlinarith only [hlog, hlog₂]
  let S := {ω : ℤ → ShellField d | t < windowShellSum M.gamma (v.scale + h) v ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_windowShellSum _ (ω := id) fun k _ ↦
      (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k))
  have hS' : @NullMeasurableSet _ (completedSigma M) S (completedLaw M) :=
    ((pi_le_completedSigma M) S hS).nullMeasurableSet
  change eLpNorm (S.indicator fun _ ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal (8 * p)) (completedLaw M) ≤
    ENNReal.ofReal (γ / badConstant d h)
  rw [eLpNorm_indicator_const (μ := completedLaw M) hS' (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top, enorm_eq_self, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hmass : completedLaw M S ≤ ENNReal.ofReal (Real.exp ((8 * p) * (-K * (h : ℝ)))) := by
    change M.P.toMeasure.completion S ≤ _
    rw [Measure.completion_apply]
    refine (((htail M v).2 (v.scale + h)).2 t ht.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith only [hdecay]
  refine (ENNReal.rpow_le_rpow hmass (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by positivity),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show (8 * p) * (-K * (h : ℝ)) * (1 / (8 * p)) = -K * (h : ℝ) by
      rw [one_div, mul_comm (8 * p), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]]
  exact ENNReal.ofReal_le_ofReal hlower

open Classical in
/-- The probability of the exceptional shell band gives the required `L^{8p}` bound for
`Q^{(1)}`. The top of the band is the parent scale when `v` is a child. -/
theorem exists_eLpNorm_childBandWeight_le_of_one_le (d : ℕ) [NeZero d] {cstar κ cT : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hcT : 0 < cT) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cb : ℝ),
        eLpNorm (childWeight M.nu M.gamma (sigmaBar M) cb (thetaOne cT cstar γ h) h v 1)
          (ENNReal.ofReal (8 * p)) (completedLaw M) ≤ childWeightBound d γ h 1 := by
  obtain ⟨csg, hcsg, H⟩ := exists_eLpNorm_childBandWeight_le_of_budget d hcstar hκ hcT
  let K : ℝ := 2 + Real.log 2 + (1 + (d : ℝ) / 2) * Real.log 3
  let B : ℝ := csg * cT ^ 2 * cstar / 4
  have hB : 0 < B := by positivity
  obtain ⟨γ₀, hγ₀, hγ₀', hsmall⟩ := Range.exists_block_length_threshold hκ 1
    (a := 1 / 2) (by norm_num) 3 (div_pos hB (by positivity : 0 < 8 * K + 1))
  refine ⟨γ₀, ⟨hγ₀, hγ₀'⟩, ?_⟩
  intro c γ p hc hr M hM h hh v cb
  have hγ : 0 < γ := hr.1
  have hγ₁ : γ ≤ 1 := hr.2.1.trans (hγ₀'.trans (by norm_num))
  have hp : 1 ≤ p := hr.2.2.1
  have hpc := transferRange_of_one_le (by linarith only [hκ]) hc (hγ₀'.trans_lt (by norm_num)) hr
  obtain ⟨hh₁, hsmall⟩ := hsmall γ hγ hr.2.1 h hh
  have hh₀ : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  let t := thetaOne cT cstar γ h / 2
  have hsq : csg * t ^ 2 = B / (γ * (h : ℝ) ^ 2) := by
    dsimp [t, thetaOne, B]
    rw [div_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt hcstar.le, Real.sq_sqrt hγ.le]
    ring
  have hdecay : Real.log 2 + (8 * p) * (K * (h : ℝ)) ≤ csg * t ^ 2 := by
    rw [hsq]
    apply (le_div_iff₀ (by positivity)).2
    have hG : (8 * K + 1) * (Real.sqrt γ * (h : ℝ) ^ 3) ≤ B := by
      exact (le_div_iff₀' (by positivity : 0 < 8 * K + 1)).1 hsmall
    have hγsqrt : γ ≤ Real.sqrt γ := by
      have h := (Real.sqrt_le_one.mpr hγ₁)
      exact ((Real.mul_self_sqrt hγ.le).symm.le).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h)
    have hlog : Real.log 2 ≤ (h : ℝ) := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hh₁
    calc
      _ = Real.log 2 * (γ * (h : ℝ) ^ 2) +
          (8 * K) * ((p * Real.sqrt γ) * (Real.sqrt γ * (h : ℝ) ^ 3)) := by
        linear_combination -(8 * K * p * (h : ℝ) ^ 3) * Real.sq_sqrt hγ.le
      _ ≤ (h : ℝ) * (Real.sqrt γ * (h : ℝ) ^ 2) +
          (8 * K) * (1 * (Real.sqrt γ * (h : ℝ) ^ 3)) := by gcongr
      _ = (8 * K + 1) * (Real.sqrt γ * (h : ℝ) ^ 3) := by ring
      _ ≤ B := hG
  refine H ⟨hγ, hr.2.1.trans hγ₀'⟩ hp M hM h hh ?_ v cb
  exact hdecay.trans_eq (by dsimp only [t]; ring)

open Classical in
/-- The band indicator is measurable outside the child and locally at its parent. -/
theorem measurable_childBandWeight {d : ℕ} [NeZero d] (M : ABKModel d)
    (γ cb θ : ℝ) (h : ℕ) {w v : Window d} {cw : ℤ} (hc : v.scale + h ≤ cw)
    (hv : v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3)) :
    Measurable[outsideSigma M v ⊓ localSigma M w cw]
      (childWeight M.nu γ (sigmaBar M) cb θ h v 1) := by
  have hout := measurable_windowShellSum_outsideSigma M γ (v.scale + h) v
  have hloc : Measurable[localSigma M w cw] (fun ω ↦ windowShellSum γ (v.scale + h) v ω) := by
    refine @measurable_windowShellSum d _ (localSigma M w cw) γ (v.scale + h) v id fun k hk ↦ ?_
    exact @measurable_windowShellSize_of_eval d _ (localSigma M w cw) γ k v
      (rootNear_isOpen_nbhd v _) (fun ω ↦ ω k) fun x hx a b ↦
        measurable_shell_sigmaLE M ((Finset.mem_Ioc.1 hk).2.trans hc) (hv hx) a b
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M v ⊓ localSigma M w cw
  exact measurable_const.indicator (measurableSet_lt measurable_const
    (transferB_measurable_inf hout hloc))

/-- The order-two specialization. -/
theorem exists_eLpNorm_childBandWeight_le (d : ℕ) [NeZero d] {cstar κ cT : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hcT : 0 < cT) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cb : ℝ),
        eLpNorm (childWeight M.nu M.gamma (sigmaBar M) cb (thetaOne cT cstar γ h) h v 1)
          (ENNReal.ofReal (8 * p)) (completedLaw M) ≤ childWeightBound d γ h 1 := by
  obtain ⟨γ₀, hg, H⟩ := exists_eLpNorm_childBandWeight_le_of_one_le d hcstar hκ hcT
  exact ⟨γ₀, hg, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
