module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Ext.Increment.Recurrence.Semicontinuity
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Base.Estimate
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Continuity
import Algsuperdiff.Section5.Support.BallAverageRepresentative
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# The increment observable at the bottom windows

The first step of the proof of AZ Lemma 14.17 (`sections/14-increments.tex:219`): at a window
`w = (R, x, l)` with `l - n ≤ 2h + 1` the increment observables of all normalized admissible pairs,
for all cutoffs up to the top, are at most `(27 M_w)^p` with the random constant `M_w` of Lemma
14.4, and the conditional second moment of this majorant is a polynomial of `x_w`.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support (continuousOn_of_holderSeminormBoundOn)
open AnomalousScaling.Root
open scoped ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

/-- The deterministic bound of Lemma 14.17: a Hölder bound in the coordinates of a bottom window
bounds the increment observable. -/
theorem incrementObservable_le_of_holder {n : ℤ} {w : Window d} (hn : n + 2 ≤ w.scale)
    {h : ℕ} (hh : 4 ≤ h) (hgap : w.scale - n ≤ 2 * (h : ℤ) + 1) (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict w.carrier)) {f : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict (cube (0 : Vec d) (w.scale - 1))]
      fun x ↦ u (matVecMul (w.rot : Mat d) (x + w.centre)))
    (hfh : HolderSeminormBoundOn (cube (0 : Vec d) (w.scale - 1)) (1 - (h : ℝ)⁻¹)
      (K * (3 : ℝ) ^ ((h : ℝ)⁻¹ * w.scale)) f) :
    incrementObservable n ϑ r e' p w u ≤ ENNReal.ofReal ((27 * K) ^ p) := by
  have h1 (z : Vec d) : matVecMul ((Weighted.baseWindow d w.scale).rot : Mat d)
      (z + (Weighted.baseWindow d w.scale).centre) = z := by
    change matVecMul (1 : Mat d) (z + 0) = z
    rw [add_zero]
    exact Matrix.one_mulVec z
  have hα : 0 < 1 - (h : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega)))
  have hUm : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) (w.scale - 1))) :=
    isFiniteMeasure_restrict.2 (cube_isDomain _ _).2.1.measure_lt_top.ne
  have hfi : IntegrableOn f (cube (0 : Vec d) (w.scale - 1)) := by
    have hm := measurePreserving_cubeMotion w.rot.2 w.centre
      ((Weighted.carrier_baseWindow w.scale).symm.trans
        (Weighted.carrier_baseWindow_eq_preimage w))
    have : IsFiniteMeasure (volume.restrict w.carrier) :=
      isFiniteMeasure_restrict.2 (Weighted.isDomain_window w).2.1.measure_lt_top.ne
    have hi := IntegrableOn.mono_set (hm.integrable_comp_of_integrable (hu.integrable one_le_two))
      (cube_zero_sub_one_subset w.scale)
    exact hi.congr hf.symm
  rw [incrementObservable_pullback, incrementObservable_eq_windowIncrementMoment ϑ hr he' hp
    (V := Weighted.baseWindow d w.scale) hn (v := f)]
  · exact ENNReal.ofReal_le_ofReal (windowIncrementMoment_le_of_baseHolder hn hh hgap ϑ hr he' hp
      hK hfh)
  · simp only [h1]
    exact continuousOn_of_holderSeminormBoundOn (by positivity) hα hfh
  · simp only [h1]
    exact hfi
  · simp only [h1]
    exact hf.symm

/-- **The base moment of the increment observable** (the hypothesis of Lemma `l.inc.tree`, verified
in the proof of Lemma 14.17). The constant does not depend on the shift, the separation and the
direction. -/
theorem exists_increment_base_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cb ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ κ : ℝ, 2 / 3 < κ →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ c →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ p : ℝ, 1 ≤ p → p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ cT : ℝ, 0 < cT → cT ≤ 1 →
      ∀ (n : ℤ) (ϑ : cube (0 : Vec d) 0) (r : ℝ),
      (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1) → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 1 →
      ∃ F : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] F ∧
        (∀ᵐ ω ∂completedLaw M, ∀ l ∈ Finset.Icc w.scale top,
          ∀ (u : H1Function w.carrier) (g : Vec d → Vec d),
            Weighted.IsAdmissiblePair w (coeffField M.nu l ω) u g →
            normalizedSize (sigmaBar M) Cδ w.scale w.carrier u.toFun g ≤ 1 →
            incrementObservable n ϑ r e' p w u.toFun ≤ F ω) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (Cb ^ p *
              (1 + Weighted.windowShellSum γ top w ω / Weighted.thetaOne cT cstar γ h) ^
                (Cb * p)) := by
  obtain ⟨C, hC, c, hc, H⟩ :=
    Weighted.exists_window_holder_conditionalSecondMoment d hd cstar hcstar
  refine ⟨27 * C, by linarith only [hC], min c (1 / 256), lt_min hc (by norm_num), ?_⟩
  intro κ hκ γ M hM hrot hγ h hh p hp hpc Cδ hCδ cT hcT hcT1 n ϑ r hr e' he' top w hn htop hgap
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hh4 : 4 ≤ h := Range.four_le_block_length hγ0 (hγ.trans (min_le_right _ _)) hκ hh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hhnat : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have H := H κ hκ γ M hM hrot (hγ.trans (min_le_left _ _)) p hp
  simp only [hhnat] at H
  obtain ⟨X, hX1, hXm, hXI, hXh⟩ := H (hpc.trans (div_le_div_of_nonneg_right (min_le_left _ _)
    (by positivity))) Cδ hCδ cT hcT hcT1 top w htop
  have hX0 (ω) : 0 ≤ X ω := zero_le_one.trans (hX1 ω)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  set Y := hXm.mk _
  have hYm : Measurable Y := hXm.stronglyMeasurable_mk.measurable
  have hY : (fun ω ↦ X ω ^ p) =ᵐ[completedLaw M] Y := hXm.ae_eq_mk
  obtain ⟨hint, hcond⟩ := hXI Y hYm.aestronglyMeasurable (hY.mono fun ω hω ↦
    ⟨(Real.rpow_nonneg (hX0 ω) _).trans_eq hω, hω.symm.le⟩)
  let q : ℝ := 27 ^ p
  have hq : 0 ≤ q := by positivity
  refine ⟨fun ω ↦ ENNReal.ofReal (q * Y ω), (hYm.const_mul q).ennreal_ofReal, ?_, ?_⟩
  · filter_upwards [show ∀ᵐ ω ∂completedLaw M, _ from ae_iff.2 (ae_iff.1 hXh), hY]
      with ω hω hYω l hl u g hu hN
    obtain ⟨f, hf, hfh⟩ := hω l hl u g hu hN
    refine (incrementObservable_le_of_holder hn hh4 hgap ϑ hr he' hp0 (hX0 ω) u.memL2 hf
      hfh).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (hX0 ω), show X ω ^ p = Y ω from hYω]
  · have hint' : Integrable (fun ω ↦ (q * Y ω) ^ 2) (completedLaw M) := by
      simp only [mul_pow]
      exact hint.const_mul _
    have hsq : condLExp (outsideSigma M w) (completedLaw M)
        (fun η ↦ ENNReal.ofReal (q * Y η) ^ (2 : ℝ)) =ᵐ[completedLaw M] fun ω ↦
          ENNReal.ofReal ((completedLaw M)[(fun η ↦ (q * Y η) ^ 2) | outsideSigma M w] ω) := by
      refine (condLExp_congr_ae ?_).trans
        (condLExp_ofReal _ hint' (ae_of_all _ fun _ ↦ sq_nonneg _))
      filter_upwards [hY] with η hη
      have : 0 ≤ Y η := hη ▸ Real.rpow_nonneg (hX0 η) _
      rw [ENNReal.ofReal_pow (mul_nonneg hq this), ENNReal.rpow_two]
    have hmul : (completedLaw M)[(fun η ↦ (q * Y η) ^ 2) | outsideSigma M w]
        =ᵐ[completedLaw M] fun ω ↦
          q ^ 2 * (completedLaw M)[(fun η ↦ Y η ^ 2) | outsideSigma M w] ω := by
      have h2 : (fun η ↦ (q * Y η) ^ 2) = q ^ 2 • fun η ↦ Y η ^ 2 := funext fun η ↦ mul_pow _ _ _
      rw [h2]
      exact condExp_smul _ _ _
    filter_upwards [hsq, hmul, hcond, condExp_nonneg (m := outsideSigma M w)
      (ae_of_all (completedLaw M) fun η ↦ sq_nonneg (Y η))] with ω h1 h2 h3 h4
    have hθ : 0 ≤ Weighted.windowShellSum γ top w ω / Weighted.thetaOne cT cstar γ h := by
      refine div_nonneg (Weighted.windowShellSum_nonneg γ top w ω) ?_
      unfold Weighted.thetaOne
      positivity
    rw [h1, h2, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg q) h4) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h3 hq).trans ?_)
    rw [← mul_assoc, Real.mul_rpow (by norm_num) (zero_le_one.trans hC)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right hθ) (mul_le_mul_of_nonneg_right ?_ hp0)) (by positivity)
    linarith only [hC]

end AnomalousScaling
