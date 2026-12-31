module

public import AnomalousScaling.Root.CountA.Pointwise
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Root.CountA.CombineMoments
import AnomalousScaling.Root.CountA.ExceptionMoment
import AnomalousScaling.Root.CountA.FarBandTails
import AnomalousScaling.Root.CountA.FarCount
import AnomalousScaling.Root.CountA.ShellColumnMoment
import AnomalousScaling.Root.CountA.TailMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith

/-!
# Measurability and moment of the outside contribution

The measurability and tail estimates of `sections/07-root.tex:399,407–419`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_measurable_exceptionBudget {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable fun ω ↦ countA_exceptionBudget t (f ω) := by
  unfold countA_exceptionBudget
  exact Measurable.const_mul (Measurable.ite (measurableSet_lt measurable_const hf)
    (hf.div_const t |>.const_add 1 |>.log) measurable_const) _

/-- The outside contribution constructed in the pointwise proof is jointly
measurable, and its exponential has the hereditary moment bound. -/
theorem exists_countA_outside_moment (d Nstar : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ Cfar δ D t : ℝ}
    (hc : 0 < cstar) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 4) (hCf : 1 ≤ Cfar)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 0 < D) (ht : 0 < t) :
    ∃ b η γ₀ : ℝ, 0 < b ∧ 0 < η ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, IsShellModel M M.gamma cstar → IsRotationInvariant M → M.gamma ≤ γ₀ →
      ∀ {h : ℕ}, 8 ≤ h → M.gamma * (h : ℝ) ^ 3 ≤ η →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₁.scale ∈ T → V₁.scale + 2 ≤ V₀.scale →
      V₀.scale - V₁.scale ≤ (Nstar : ℤ) * h →
      ∀ {c₀ : ℤ}, V₀.scale ≤ c₀ →
      let F := fun ω ↦ badScaleCount M.nu (sigmaBar M) T (V₀.rot : Mat d) ω V₁.scale c₀
        (matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d) \
          matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)) δ (countThreshold ε₀ h T V₀.scale)
      let B := countA_bandMaximum M.nu (sigmaBar M) T V₀ V₁ c₀ (ε₀ / (2 * Cfar))
      let O := fun ω ↦ 1 + (F ω).toReal + (B ω).toReal +
        2 * countA_exceptionBudget t (D * countA_shellColumn M.gamma V₀ V₁.scale c₀ ω)
      (∀ᵐ ω ∂M.P.toMeasure, F ω ≠ ∞ ∧ B ω ≠ ∞) ∧
      Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀] O ∧
      (∀ ω, 0 ≤ O ω) ∧ ∀ {a q : ℝ}, 0 ≤ a → 1 ≤ q → a * q * (M.gamma * (h : ℝ) ^ 2) ≤ b →
        eLpNorm (fun ω ↦ Real.exp (a * O ω))
          (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (2 * Real.exp a) := by
  obtain ⟨C, γ₀, hC, hγ₀, K, htB⟩ :=
    exists_countA_far_band_tails d hd hc hε hε' hCf hδ hδ'
  obtain ⟨Cs, hCs, hShell⟩ := exists_eLpNorm_countA_shellColumn_le d Nstar
  let R := (t / (8 * D * Cs)) ^ 2
  let L := Real.log C + (d : ℝ) * ((Nstar + K : ℕ) : ℝ) * Real.log 3
  let Z := ((1 / 128 : ℝ) * Real.log 3)⁻¹
  let b := min (1 / (160 * C * (1 + L))) (R / (8 * Z))
  let η := min (R / 2) (1 / (2 * C * ((Nstar : ℝ) + 1)))
  have hC₀ := zero_lt_one.trans_le hC
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact add_nonneg (Real.log_nonneg hC) (by positivity)
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨b, η, γ₀, hb, hη, hγ₀, ?_⟩
  intro M hM hrot hMγ h hh hsmall T hT V₀ V₁ hrot' hT₁ hs hg c₀ hc₀ F B O
  let H := (h : ℝ)
  let γ := M.gamma
  have hγ : 0 < γ := M.shellPrefix.gamma_pos
  have hH : 1 ≤ H := by change (1 : ℝ) ≤ h; exact_mod_cast (show 1 ≤ h by omega)
  have hH0 := zero_lt_one.trans_le hH
  have hH2 : H ^ 2 ≤ H ^ 3 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hH (sq_nonneg H)
  have hH13 : H ≤ H ^ 3 := le_self_pow₀ hH (by norm_num)
  have hH23 : γ * H ^ 2 ≤ η := (mul_le_mul_of_nonneg_left hH2 hγ.le).trans hsmall
  have hηC := min_le_right (R / 2) (1 / (2 * C * ((Nstar : ℝ) + 1)))
  have hband : C * γ * ((V₀.scale - V₁.scale : ℤ) : ℝ) ≤ 1 / 2 := by
    have hg' : ((V₀.scale - V₁.scale : ℤ) : ℝ) ≤ Nstar * H := by
      dsimp only [H]
      exact_mod_cast hg
    have hη' : γ * H ≤ 1 / (2 * C * ((Nstar : ℝ) + 1)) :=
      ((mul_le_mul_of_nonneg_left hH13 hγ.le).trans hsmall).trans hηC
    have h := (le_div_iff₀ (show 0 < 2 * C * ((Nstar : ℝ) + 1) by positivity)).1 hη'
    have h' := mul_le_mul_of_nonneg_left hg' (show 0 ≤ C * γ by positivity)
    nlinarith only [h, h', show 0 ≤ C * γ * H by positivity]
  obtain ⟨hFin, hTail⟩ := htB M hM hrot hMγ hh hT hrot' hT₁ hs hc₀ hband
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hFm := measurable_countA_farCount M hσ T hrot' (show V₁.scale ≤ V₀.scale by omega) hc₀
    δ (countThreshold ε₀ h T V₀.scale)
  have hBm := measurable_countA_bandMaximum M (sigmaBar M) T hrot' hT₁ hc₀ (ε₀ / (2 * Cfar))
  let m := fun ω ↦ D * countA_shellColumn γ V₀ V₁.scale c₀ ω
  let mΩ := outsideSigma M V₁ ⊓ localSigma M V₀ c₀
  have hmm : Measurable[mΩ] m := (measurable_countA_shellColumn M V₀ V₁ c₀).const_mul D
  have hZmeas : Measurable[mΩ] fun ω ↦ 2 * countA_exceptionBudget t (m ω) :=
    (@countA_measurable_exceptionBudget _ mΩ _ hmm t).const_mul _
  have hO : Measurable[mΩ] O :=
    ((hFm.ennreal_toReal.const_add 1).add hBm.ennreal_toReal).add hZmeas
  have hO₀ (ω : ℤ → ShellField d) : 0 ≤ O ω :=
    add_nonneg (add_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
      (mul_nonneg zero_le_two (countA_exceptionBudget_nonneg ht))
  refine ⟨hFin, hO, hO₀, ?_⟩
  intro a q ha hq haq
  let μ := completedLaw M
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hmΩ : mΩ ≤ completedSigma M := le_inf_iff.1 (le_refl mΩ) |>.1.trans (outsideSigma_le_completedSigma M V₁)
  have hFmc : Measurable F := hFm.mono hmΩ le_rfl
  have hBmc : Measurable B := hBm.mono hmΩ le_rfl
  have hmmc : Measurable m := hmm.mono hmΩ le_rfl
  let A := C * (3 : ℝ) ^ ((d : ℤ) * (V₀.scale - V₁.scale + K))
  let τ := C * γ
  have hτ : 0 < τ := mul_pos hC₀ hγ
  have hA : 1 ≤ A := by
    dsimp only [A]
    refine one_le_mul_of_one_le_of_one_le hC (one_le_zpow₀ (by norm_num) ?_)
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hlogA : Real.log A ≤ L * H := by
    have hg' : ((V₀.scale : ℝ) - V₁.scale) ≤ Nstar * H := by
      dsimp only [H]
      exact_mod_cast hg
    have hkh : (K : ℝ) ≤ K * H := le_mul_of_one_le_right (Nat.cast_nonneg _) hH
    have hd := mul_le_mul_of_nonneg_left (add_le_add hg' hkh) (Nat.cast_nonneg (α := ℝ) d)
    have hlog := mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
    have hch := le_mul_of_one_le_right (Real.log_nonneg hC) hH
    rw [show A = C * (3 : ℝ) ^ ((d : ℤ) * (V₀.scale - V₁.scale + K)) from rfl,
      Real.log_mul hC₀.ne' (zpow_ne_zero _ three_ne_zero), Real.log_zpow]
    push_cast
    dsimp only [L]
    push_cast
    nlinarith only [hlog, hch]
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hw : 0 ≤ a * (4 * q) := by positivity
  have hwτ : a * (4 * q) * τ ≤ 1 / 40 := by
    have h := (le_div_iff₀ (show 0 < 160 * C * (1 + L) by positivity)).1
      (haq.trans (min_le_left _ _))
    have h2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a * q * γ by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 160 * C * (1 + L) by positivity)
    nlinarith only [h, h4, show 0 ≤ a * q * γ * (160 * C) * L by positivity]
  have hwshift : a * (4 * q) * (τ * Real.log A) ≤ 1 / 20 := by
    have h := (le_div_iff₀ (show 0 < 160 * C * (1 + L) by positivity)).1
      (haq.trans (min_le_left _ _))
    have h2 : H ≤ H ^ 2 := le_self_pow₀ hH (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a * q * γ by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 160 * C * L by positivity)
    have h5 := mul_le_mul_of_nonneg_left hlogA (show 0 ≤ a * (4 * q) * τ by positivity)
    nlinarith only [h, h4, h5, show 0 ≤ a * q * (γ * H ^ 2) * (160 * C) by positivity]
  have hFM := countA_lintegral_exp_excess_le (μ := μ) hFmc hA hτ hw
    (fun s hs ↦ (hTail s hs).1) hwτ hwshift
  have hBM := countA_lintegral_exp_excess_le (μ := μ) hBmc hA hτ hw
    (fun s hs ↦ (hTail s hs).2) hwτ hwshift
  let r := R / (γ * H ^ 2)
  have hr : 2 ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hH23.trans (min_le_left _ _)]
  have hr₀ : 0 < r := by linarith only [hr]
  have hm₀ (ω : ℤ → ShellField d) : 0 ≤ m ω := by
    dsimp only [m, countA_shellColumn]
    exact mul_nonneg hD.le (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  have hmFull : @Measurable _ ℝ MeasurableSpace.pi _ m := by
    unfold m countA_shellColumn
    refine Measurable.const_mul (Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ ↦ ?_) _) _
    exact ((measurable_shellSize _ _ _).comp (measurable_pi_apply k)).ennreal_toReal.const_mul _
  have htrim : μ.trim (pi_le_completedSigma M) =
      @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P := by
    refine @Measure.ext _ MeasurableSpace.pi _ _ fun z hz ↦ ?_
    rw [trim_measurableSet_eq _ hz]
    rfl
  have hmNorm : eLpNorm m (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (t / 4) := by
    rw [← eLpNorm_trim (pi_le_completedSigma M) hmFull.stronglyMeasurable, htrim]
    change eLpNorm (D • countA_shellColumn γ V₀ V₁.scale c₀) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD.le]
    refine (mul_le_mul_right (hShell M V₀ (by omega) hc₀ h (by omega) hg r
      (by linarith only [hr])) _).trans ?_
    rw [← ENNReal.ofReal_mul hD.le]
    apply ENNReal.ofReal_le_ofReal
    have hs₁ : Real.sqrt γ * H * Real.sqrt r = Real.sqrt R := by
      dsimp only [r]
      rw [Real.sqrt_div hR.le, Real.sqrt_mul hγ.le, Real.sqrt_sq hH0.le]
      field_simp [Real.sqrt_pos.2 hγ |>.ne', hH0.ne']
    have hs₂ : Real.sqrt γ * H * Real.sqrt H = Real.sqrt (γ * H ^ 3) := by
      rw [Real.sqrt_mul hγ.le, show H ^ 3 = H ^ 2 * H by ring,
        Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH0.le, mul_assoc]
    have hsR : Real.sqrt R = t / (8 * D * Cs) := Real.sqrt_sq (by positivity)
    have hsmall' := Real.sqrt_le_sqrt (hsmall.trans ((min_le_left _ _).trans
      (half_le_self hR.le)))
    change D * (Cs * Real.sqrt γ * H * (Real.sqrt r + Real.sqrt H)) ≤ _
    calc
      _ = D * Cs * (Real.sqrt R + Real.sqrt (γ * H ^ 3)) := by rw [← hs₁, ← hs₂]; ring
      _ ≤ D * Cs * (Real.sqrt R + Real.sqrt R) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsmall' _) (by positivity)
      _ = _ := by rw [hsR]; field_simp; ring
  have hbr : (a * (4 * q)) * (2 * Z) ≤ r := by
    have h := (le_div_iff₀ (show 0 < 8 * Z by positivity)).1 (haq.trans (min_le_right _ _))
    dsimp only [r]
    rw [le_div_iff₀ (by positivity)]
    convert h using 1
    ring
  have hExc := countA_lintegral_exp_log_indicator_le hmmc hm₀ ht hr₀ hbr hmNorm
  have hExc' : ∫⁻ ω, ENNReal.ofReal (Real.exp ((a * (4 * q)) *
      (2 * countA_exceptionBudget t (m ω)))) ∂μ ≤ ENNReal.ofReal (5 / 4) := by
    have he (ω : ℤ → ShellField d) : a * (4 * q) * (2 * countA_exceptionBudget t (m ω)) =
        a * (4 * q) * (2 * Z) * (if t < m ω then Real.log (1 + m ω / t) else 0) := by
      unfold countA_exceptionBudget
      change _ * (2 * (Z * _)) = _
      ring
    simp only [he]
    refine hExc.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx : (1 / 2 : ℝ) ^ r ≤ 1 / 4 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr).trans_eq
        (by rw [Real.rpow_two]; norm_num)
    linarith only [hx]
  exact countA_norm_exp_outside_le hq hFmc.ennreal_toReal hBmc.ennreal_toReal
    (hZmeas.mono hmΩ le_rfl) hFM hBM hExc'

end AnomalousScaling.Root
