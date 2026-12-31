module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Peclet.Lower.Scales
public import LagrangianIntermittency.Peclet.Upper.Unit
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import LagrangianIntermittency.Cubes.MaxPrinciple.Bound
import LagrangianIntermittency.Peclet.Holder.Main
import LagrangianIntermittency.Peclet.Upper.Arith
import LagrangianIntermittency.Peclet.Upper.Cover
import LagrangianIntermittency.Peclet.Upper.Local
import LagrangianIntermittency.Peclet.Upper.Meas
import LagrangianIntermittency.Peclet.Upper.Pathwise

/-!
# The upper bound of Theorem 3.13 for `m < n + k_b + 6` (`sections/05:102-110`, Step 5)

The weak maximum principle (`limax_abs_solutionFun_le`) bounds the `L̲²` oscillation of `u_m[e]` on
`z + □_{l+1}` by `√d 3^m`; `(e.pe.local)` (`lipeu_local`) and the moments of `θ_z` then bound the
`p`-th moment of the gradient by a constant depending on the data, `γ` and `p` (`lipeu_caseB`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_aesm_solutionFun [NeZero d] {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    AEStronglyMeasurable (TwoLevel.solutionFun U hU a ha ξ 0) (volume.restrict U) := by
  unfold TwoLevel.solutionFun
  refine (Continuous.aestronglyMeasurable ?_).add ?_
  · unfold vecDot; fun_prop
  · exact Lp.aestronglyMeasurable _

/-- The `L̲²` deviation from the mean of a function bounded by `c` is at most `2c`. -/
theorem lipeu_normalizedL2_le_of_ae_abs {W : Set (Vec d)} (h0 : 0 < volume W) (hfin : volume W < ⊤)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict W)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂volume.restrict W, |f x| ≤ c) :
    normalizedL2On W (fun y ↦ f y - volumeAverage W f) ≤ 2 * c := by
  set f' : Vec d → ℝ := fun x ↦ max (-c) (min c (f x)) with hf'
  have hae : f =ᵐ[volume.restrict W] f' := by
    filter_upwards [h] with x hx
    simp only [hf']
    rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  have hf'b : ∀ x, |f' x| ≤ c := fun x ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hfi : IntegrableOn f' W := by
    have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound (C := c) ((continuous_const.max (continuous_const.min continuous_id)
      |>.comp_aestronglyMeasurable hf)) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hf'b x)
  rw [liholder_osc_congr hae]
  exact lipeu_normalizedL2_le_of_osc h0 hfin hfi fun x _ z _ ↦
    (abs_sub _ _).trans (by linarith [hf'b x, hf'b z])

theorem lipeu_caseB (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℝ, 3 ≤ h → ∀ (kb : ℕ) (p : ℝ), 2 ≤ p →
    ∃ K : ℝ, 0 < K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m → m < Peclet.lipec_cellScale M.nu γ cstar h + kb + 6 →
    ∀ e : Vec d, vecNorm e = 1 →
    ∃ F : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable F M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, lipeu_avgGrad M m p e ω ≤ F ω) ∧
      ∫⁻ ω, F ω ∂M.P.toMeasure ≤ ENNReal.ofReal K := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cl, hCl, hloc⟩ := lipeu_local d
  obtain ⟨Cs, hCs, hth⟩ := lipeu_theta_moment d cstar hcstar.1
  obtain ⟨γs, hγs, -, hscales⟩ := lipeu_scales d hd cstar hcstar
  refine ⟨min γs (1 / 256), lt_min hγs (by norm_num), fun γ hγ hγle h hh kb p hp ↦ ?_⟩
  have hγs' : γ ≤ γs := hγle.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 / 256 := hγle.trans (min_le_right _ _)
  have hh0 : 0 < h := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = Cl * Real.exp (2 * Cl / γ) * Real.sqrt d * (3 : ℝ) ^ (kb + 5 : ℕ) *
    h ^ (1 / (2 * γ)) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = (1 + (d : ℝ) / γ) * p * (2 * (1 / 2)) := ⟨_, rfl⟩
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = (1 + Cs * γ⁻¹ * Real.sqrt q') ^ q' := ⟨_, rfl⟩
  have hq'1 : 1 ≤ q' := by
    have h0 : (0 : ℝ) ≤ (d : ℝ) / γ := by positivity
    have h1 : 1 ≤ (1 + (d : ℝ) / γ) * p := by nlinarith
    rw [hq']; nlinarith
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  refine ⟨Kc ^ p * Ka, by rw [hKc, hKa]; positivity, fun M hM hrot m hPe hm e he ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := hscales γ hγ hγs' h hh M hM hrot m hPe
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = Peclet.lipec_molecularScale M.nu γ cstar := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = Peclet.lipec_cellScale M.nu γ cstar h := ⟨_, rfl⟩
  rw [← hl] at h1 h2 h3 h4
  rw [← hn] at h2 h3 hm
  have hml : l + 128 ≤ m := by
    have : (128 : ℝ) ≤ (m : ℝ) - l := by nlinarith
    have : ((l + 128 : ℤ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  have hg : M.gamma = γ := hM.1
  have hfin := (finite_cellIndex d l (m - 2)).fintype
  have hne : Nonempty (cellIndex d l (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d l (m - 2)⟩⟩
  obtain ⟨zc, hzc⟩ : ∃ zc : cellIndex d l (m - 2) → Vec d, ∀ w, zc w =
      (0 : Vec d) + (3 : ℝ) ^ l • fun i ↦ (w.1 i : ℝ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : cellIndex d l (m - 2) → (ℤ → ShellField d) → ℝ≥0∞, ∀ w ω, a w ω =
      ENNReal.ofReal (((1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ)) ^ p) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hscale : (3 : ℝ) ^ (m - l) ≤ (3 : ℝ) ^ (kb + 5 : ℕ) * h ^ (1 / (2 * γ)) := by
    have e1 : (3 : ℝ) ^ (m - l) = (3 : ℝ) ^ (m - n) * (3 : ℝ) ^ (n - l) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [e1]
    refine mul_le_mul ?_ h3 (by positivity) (by positivity)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ∀ w : cellIndex d l (m - 2),
      (volume (cube (zc w) l))⁻¹ * ∫⁻ x in cube (zc w) l, ENNReal.ofReal
        (vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x) ^ p) ≤
        ENNReal.ofReal (Kc ^ p) * a w ω := by
    rw [ae_all_iff]; intro w
    have hc1 : zc w ∈ cube (0 : Vec d) (m - 2) := by
      simpa [hzc] using lipeu_mem_cube_of_cellIndex w.2
    have hsub : cube (zc w) (l + 1) ⊆ cube (0 : Vec d) m := by
      have := lipeu_geom_outer (n := l - 2) (by omega) hc1
      rwa [show l - 2 + 3 = l + 1 by ring] at this
    filter_upwards [lipeu_theta_ae_ne_top d cstar hcstar.1 M γ hM l m (zc w) h1] with ω hθ
    have hloc' := hloc M m l (zc w) ω e (by rw [hg]; linarith) hsub hθ
    rw [hg] at hloc'
    have hdom := cube_isDomain (zc w) (l + 1)
    have hN := lipeu_normalizedL2_le_of_ae_abs (hdom.1.measure_pos volume hdom.2.2)
      hdom.2.1.measure_lt_top (c := Real.sqrt d / 2 * (3 : ℝ) ^ m * vecNorm e)
      ((lipeu_aesm_solutionFun (cube_isDomain 0 m)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e).mono_measure
        (Measure.restrict_mono hsub le_rfl))
      (by rw [he]; positivity)
      (ae_restrict_of_ae_restrict_of_subset hsub (limax_abs_solutionFun_le M m e ω))
    have hdom' := cube_isDomain (zc w) l
    have hT : 0 ≤ (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ) := by positivity
    have e1 : (3 : ℝ) ^ (-l) * (3 : ℝ) ^ m = (3 : ℝ) ^ (m - l) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have hpow := lipeu_avg_pow_le (hdom'.1.measure_pos volume hdom'.2.2).ne'
      hdom'.2.1.measure_lt_top.ne hp0.le (fun x ↦ vecNorm_nonneg _)
      (B := Kc * (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ))
      (hloc'.mono fun x hx ↦ hx.trans (by
        have h1 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ Cl * Real.exp (2 * Cl / γ) *
          (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ) * (3 : ℝ) ^ (-l))
        refine h1.trans ?_
        rw [he, hKc]
        calc _ = Cl * Real.exp (2 * Cl / γ) * Real.sqrt d *
              (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ) *
              ((3 : ℝ) ^ (-l) * (3 : ℝ) ^ m) := by ring
          _ = Cl * Real.exp (2 * Cl / γ) * Real.sqrt d *
              (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ) * (3 : ℝ) ^ (m - l) := by
            rw [e1]
          _ ≤ Cl * Real.exp (2 * Cl / γ) * Real.sqrt d *
              (1 + (streamTheta M l m (zc w) ω).toReal) ^ (1 + (d : ℝ) / γ) *
              ((3 : ℝ) ^ (kb + 5 : ℕ) * h ^ (1 / (2 * γ))) := by gcongr
          _ = _ := by ring))
    refine hpow.trans (le_of_eq ?_)
    rw [Real.mul_rpow hKc0 hT, ENNReal.ofReal_mul (by positivity), ha]
  have hmeas : ∀ w, Measurable (a w) := fun w ↦ by
    rw [show a w = fun ω ↦ _ from funext (ha w)]
    exact (((measurable_const.add (lipeu_measurable_streamTheta M l m (zc w)).ennreal_toReal).pow_const
      _).pow_const _).ennreal_ofReal
  have hint : ∀ w, ∫⁻ ω, a w ω ∂M.P.toMeasure ≤ ENNReal.ofReal Ka := fun w ↦ by
    have := lipeu_a_le M.P.toMeasure (lipeu_theta_ae_ne_top d cstar hcstar.1 M γ hM l m (zc w) h1)
      (r := 1 + (d : ℝ) / γ) (p := p) (h := 1 / 2) (K := Ka) (by positivity) hp0.le (by norm_num) hq'
      (by rw [hKa]; exact hth M γ hM l m (zc w) h1 q' hq'1)
    simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
    simpa only [ha] using this
  refine ⟨fun ω ↦ ENNReal.ofReal (Kc ^ p) * ((Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞)⁻¹ *
    ∑ w, a w ω), (Finset.aemeasurable_fun_sum _ fun w _ ↦ (hmeas w).aemeasurable).const_mul _
      |>.const_mul _, ?_, ?_⟩
  · filter_upwards [hpt] with ω hω
    unfold lipeu_avgGrad
    rw [lipeu_avg_cube_eq (by omega : l ≤ m - 2) 0]
    calc _ ≤ (Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞)⁻¹ * ∑ w, ENNReal.ofReal (Kc ^ p) * a w ω :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun w _ ↦ by
            have := hω w
            rw [hzc] at this
            exact this)
      _ = _ := by rw [← Finset.mul_sum]; ring
  · have hc0 : (Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hcT : (Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0),
      lintegral_finsetSum _ fun w _ ↦ hmeas w]
    calc _ ≤ ENNReal.ofReal (Kc ^ p) * ((Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞) * ENNReal.ofReal Ka)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl ((Finset.sum_le_sum fun w _ ↦ hint w).trans
            (by simp)))
      _ = _ := by
          rw [← mul_assoc (Fintype.card (cellIndex d l (m - 2)) : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hc0 hcT, one_mul,
            ← ENNReal.ofReal_mul (by positivity)]

end LagrangianIntermittency
