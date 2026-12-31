module

public import IntermittentField.Inviscid.Limit.Dict
public import IntermittentField.Inviscid.Selection.Moment

/-!
# The limit is Hölder (07:111, Step 6)

Fatou along `ν = 1/(n+1)` and Lemma 7.1(ii): the Hölder constants `C K_α(ν)` of the solutions have uniformly bounded
first moments, so almost surely their lower limit is finite; Hölder seminorms are lower semicontinuous under uniform
convergence.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- Lower semicontinuity of the Hölder seminorm: Hölder representatives with constants `L n ≤ K` infinitely often,
converging to the limit uniformly, give a Hölder limit. -/
theorem ivlim_holder_of_frequently {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) {ν : ℕ → {v : ℝ // 0 < v}}
    (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ)))) {v : ℕ → Vec d → ℝ}
    (hvc : ∀ n, ContinuousOn (v n) (closure (cube 0 0)))
    (hva : ∀ n, v n =ᵐ[volume.restrict (cube 0 0)] ivlim_sol 0 ξ ω (ν n)) {α : ℝ} {L : ℕ → ℝ}
    {K : ℝ} (hL : ∃ᶠ n in atTop, L n ≤ K)
    (hH : ∀ n, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |v n x - v n y| ≤ L n * euclideanDist x y ^ α) :
    ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |u x - u y| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨hu1, -, hu3⟩ := ivlim_isInviscidLimit_iff.1 hu
  intro x hx y hy
  have hD : 0 ≤ euclideanDist x y ^ α := Real.rpow_nonneg (euclideanNorm_nonneg _) _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, ∀ z ∈ closure (cube (0 : Vec d) 0), |v n z - u z| ≤ ε / 4 := by
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hu3.comp hν) (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.2 (by positivity))] with n hn
    refine ivlim_abs_le_of_linf (h := fun z ↦ v n z - u z) ((hvc n).sub hu1.continuousOn) (by positivity)
      (le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hn)
    filter_upwards [hva n] with z hz
    simp only [hz]
  obtain ⟨n, hn1, hn2⟩ := (hev.and_frequently hL).exists
  calc |u x - u y| ≤ |u x - v n x| + |v n x - v n y| + |v n y - u y| := by
        have := abs_add_three (u x - v n x) (v n x - v n y) (v n y - u y)
        convert this using 2; ring_nf
    _ ≤ ε / 4 + L n * euclideanDist x y ^ α + ε / 4 := by
        have h1 := hn1 x hx
        have h2 := hn1 y hy
        rw [abs_sub_comm] at h1
        linarith [hH n x hx y hy]
    _ ≤ K * euclideanDist x y ^ α + ε := by
        nlinarith [mul_le_mul_of_nonneg_right hn2 hD]

/-- Lemma 7.1(ii) and Fatou, with the explicit Hölder exponent `1 - Creg √γ` for every `Creg ≥ Ctail`: almost surely
the inviscid limit at `m = 0` is `C^{1 - Creg √γ}` on `□̄_0`. -/
theorem ivlim_ae_holder_explicit (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg → ∃ γA : ℝ, 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξ : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure, ∀ u : Vec d → ℝ, IsInviscidLimit 0 ξ ω u →
        ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
          |u x - u y| ≤ K * euclideanDist x y ^ (1 - Creg * Real.sqrt γ) := by
  obtain ⟨CH, hCH, Ct, hCt, hHM⟩ := ivselA_holder_moment d hd cstar hc
  refine ⟨Ct, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γA, hγA, -, hHMγ⟩ := hHM Creg hCreg
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ξ ↦ ?_⟩
  obtain ⟨hα, B, hB, hmom⟩ := hHMγ γ hγ hle
  choose Kα Kh hKm _hKhm hKα1 _hKh1 hK8 _hK16 hae using fun ν : {v : ℝ // 0 < v} ↦ hmom M hM hrot ν
  set μ := M.P.toMeasure with hμ
  let ν : ℕ → {v : ℝ // 0 < v} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ (ν n).2⟩)
  set Bt : ℝ≥0∞ := B ^ (1 / 8 : ℝ) with hBt
  have hBt1 : Bt < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne
  have hint : ∀ n, ∫⁻ ω, ENNReal.ofReal (Kα (ν n) ω) ∂μ ≤ Bt := fun n ↦
    (ivselA_lintegral_le_rpow (ENNReal.measurable_ofReal.comp (hKm (ν n))).aemeasurable
      (p := 8) (by norm_num)).trans (ENNReal.rpow_le_rpow (hK8 (ν n)) (by norm_num))
  have hlim : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Kα (ν n) ω)) atTop ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hBt1.ne ((lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp (hKm (ν n))).trans ?_)
    exact liminf_le_of_frequently_le' (Frequently.of_forall hint)
  have hfin := ae_lt_top (Measurable.liminf fun n ↦ ENNReal.measurable_ofReal.comp (hKm (ν n))) hlim
  have hall : ∀ᵐ ω ∂μ, ∀ n, (∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 (ivderiv_w ξ ω (ν n).1) x) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |v x - v y| ≤ CH * Kα (ν n) ω * vecNorm ξ * euclideanDist x y ^ ivpre_alpha Creg γ) :=
    ae_all_iff.2 fun n ↦ (hae (ν n)).mono fun ω h ↦ (h ξ).1
  filter_upwards [hfin, hall] with ω h1 h2 u hu
  set l := liminf (fun n ↦ ENNReal.ofReal (Kα (ν n) ω)) atTop with hl
  have hb : l < l + 1 := ENNReal.lt_add_right h1.ne one_ne_zero
  have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault) hb
  have hlt : l + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨h1, ENNReal.one_lt_top⟩
  choose v hvc hva hvH using h2
  refine ⟨CH * (l + 1).toReal * vecNorm ξ, ivlim_holder_of_frequently hu hν hvc
    (fun n ↦ (hva n).trans (Filter.EventuallyEq.of_eq (ivselA_solutionFun_eq ξ ω (ν n)).symm))
    (L := fun n ↦ CH * Kα (ν n) ω * vecNorm ξ) ?_ hvH⟩
  refine hfr.mono fun n hn ↦ ?_
  have : Kα (ν n) ω ≤ (l + 1).toReal := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal (zero_le_one.trans (hKα1 (ν n) ω)) hlt.ne).1 hn
    exact this.le
  have hn0 := vecNorm_nonneg ξ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCH.le) hn0

/-- Lemma 7.1(ii) and Fatou: almost surely the inviscid limit at `m = 0` is `C^α` on `□̄_0`. -/
theorem ivlim_ae_holder (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ α : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξ : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure, ∀ u : Vec d → ℝ, IsInviscidLimit 0 ξ ω u →
        ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
          |u x - u y| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨Ct, hCt, h⟩ := ivlim_ae_holder_explicit d hd cstar hc
  obtain ⟨γA, hγA, hγ⟩ := h Ct le_rfl
  have hCt0 : 0 < Ct := zero_lt_one.trans_le hCt
  refine ⟨min γA (1 / (16 * Ct ^ 2)), lt_min hγA (by positivity), fun γ hγ0 hle ↦ ?_⟩
  have hs : Ct * Real.sqrt γ ≤ 1 / 4 := by
    have h1 : γ ≤ 1 / (16 * Ct ^ 2) := hle.trans (min_le_right _ _)
    have h2 : Real.sqrt γ ≤ 1 / (4 * Ct) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc γ ≤ 1 / (16 * Ct ^ 2) := h1
        _ = (1 / (4 * Ct)) ^ 2 := by field_simp; ring
    calc Ct * Real.sqrt γ ≤ Ct * (1 / (4 * Ct)) := by gcongr
      _ = 1 / 4 := by field_simp
  have hp : 0 < Ct * Real.sqrt γ := mul_pos hCt0 (Real.sqrt_pos.2 hγ0)
  exact ⟨1 - Ct * Real.sqrt γ, ⟨by linarith, by linarith⟩, hγ γ hγ0 (hle.trans (min_le_left _ _))⟩

end IntermittentField
