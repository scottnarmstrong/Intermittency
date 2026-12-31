module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.PathMoments.Oscillation.CellLaw
import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Dissipation.Moments.Osc.Averages
import IntermittentField.Heights.Profile
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import LagrangianIntermittency.PathMoments.Oscillation.Pathwise
import LagrangianIntermittency.Peclet.Faces.Arith
import LagrangianIntermittency.Peclet.Upper.Holder3

/-! # The oscillation moments of `u` on the cubes `Q_l` (`sections/09-path.tex:119-126`)

`(e.mp.oscmoments)`: Hölder's inequality with the exponents `2h`, `2h`, `h' = h/(h-1)` applied to
the event `ℬ`, `3^{X/4}` and `M_{l+1}(Q)`, with the scale `X` of `ljupA_osc` and Proposition 4.3
(`chainOscillation_moment_growing_le`) at the order `h'p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Hölder's inequality (`lipeu_holder3`) for `1_B (A Y M)^p`. -/
private theorem ljupA_holder_event {α : Type*} [MeasurableSpace α] (μ : Measure α) {B : Set α}
    (hB : MeasurableSet B) {Y M : α → ℝ} (hY : Measurable Y) (hM : Measurable M)
    (hY0 : ∀ q, 0 ≤ Y q) (hM0 : ∀ q, 0 ≤ M q) {A p h : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (hh : 1 < h) :
    (∫⁻ q in B, ENNReal.ofReal ((A * Y q * M q) ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal A * μ B ^ (1 / (2 * p * h)) *
        (∫⁻ q, ENNReal.ofReal (Y q ^ (2 * p * h)) ∂μ) ^ (1 / (2 * p * h)) *
        (∫⁻ q, ENNReal.ofReal (M q ^ (h / (h - 1) * p)) ∂μ) ^ (1 / (h / (h - 1) * p)) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have h2h : (0 : ℝ) < 2 * h := by linarith
  have key := lipeu_holder3 μ hp hh (q := h / (h - 1) * p) (by ring)
    (a := B.indicator 1) (b := fun q ↦ ENNReal.ofReal (Y q ^ p)) (D := fun q ↦ ENNReal.ofReal (M q))
    (measurable_one.indicator hB).aemeasurable (hY.pow_const p).ennreal_ofReal.aemeasurable
    hM.ennreal_ofReal.aemeasurable
  have ha : ∀ q, B.indicator (1 : α → ℝ≥0∞) q ^ (2 * h) = B.indicator 1 q := fun q ↦ by
    by_cases hq : q ∈ B <;> simp [hq, h2h]
  have hb : ∀ q, ENNReal.ofReal (Y q ^ p) ^ (2 * h) = ENNReal.ofReal (Y q ^ (2 * p * h)) :=
    fun q ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hY0 q) _) h2h.le,
        ← Real.rpow_mul (hY0 q), show p * (2 * h) = 2 * p * h by ring]
  have hD : ∀ q, ENNReal.ofReal (M q) ^ (h / (h - 1) * p) =
      ENNReal.ofReal (M q ^ (h / (h - 1) * p)) := fun q ↦
    ENNReal.ofReal_rpow_of_nonneg (hM0 q) (by positivity)
  simp_rw [ha, hb, hD] at key
  rw [lintegral_indicator_one hB] at key
  have hpt : ∀ q, B.indicator (fun q ↦ ENNReal.ofReal ((A * Y q * M q) ^ p)) q =
      ENNReal.ofReal (A ^ p) * (B.indicator (1 : α → ℝ≥0∞) q * ENNReal.ofReal (Y q ^ p) *
        ENNReal.ofReal (M q) ^ p) := fun q ↦ by
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul,
        ENNReal.ofReal_rpow_of_nonneg (hM0 q) hp.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hY0 q) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _), Real.mul_rpow (mul_nonneg hA (hY0 q)) (hM0 q),
        Real.mul_rpow hA (hY0 q), mul_assoc]
    · simp [hq]
  rw [← lintegral_indicator hB, lintegral_congr hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right key _) (by positivity)).trans (le_of_eq ?_)
  have hp' : (0 : ℝ) ≤ 1 / p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ENNReal.mul_rpow_of_nonneg _ _ hp',
    ENNReal.mul_rpow_of_nonneg _ _ hp', ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) hp',
    ← Real.rpow_mul hA, mul_one_div_cancel hp.ne', Real.rpow_one, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / (2 * h) * (1 / p) = 1 / (2 * p * h) by field_simp,
    show p / (h / (h - 1) * p) * (1 / p) = 1 / (h / (h - 1) * p) by field_simp,
    ← mul_assoc, ← mul_assoc]

/-- The cell average of Proposition 4.3 is the integral for the uniform cell. -/
private theorem ljupA_lintegral_cellAvg {Ω : Type*} [MeasurableSpace Ω] (n k : ℤ) (P : Measure Ω)
    [SFinite P] (M : (Fin d → ℤ) × Ω → ℝ) (hM : Measurable M) (hM0 : ∀ q, 0 ≤ M q) (r : ℝ) :
    ∫⁻ q, ENNReal.ofReal (M q ^ r) ∂((uniformOn (cellIndex d n k)).prod P) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ M (y, ω) ^ r) ∂P := by
  have hfin := finite_cellIndex d n k
  have : Fintype (cellIndex d n k) := hfin.fintype
  have : Nonempty (cellIndex d n k) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n k⟩⟩
  have hc : (0 : ℝ) < Nat.card (cellIndex d n k) := by exact_mod_cast Nat.card_pos
  rw [ljupA_lintegral_cellLaw n k P (fun q ↦ ENNReal.ofReal (M q ^ r))
      (hM.pow_const r).ennreal_ofReal,
    osc_lintegral_cellAvg P (cellIndex d n k) (fun y ω ↦ M (y, ω) ^ r)
      (fun y ↦ (hM.comp measurable_prodMk_left).pow_const r)
      (fun y ω ↦ Real.rpow_nonneg (hM0 _) _),
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast,
    Finset.sum_subtype hfin.toFinset (fun z ↦ hfin.mem_toFinset)]

/-- The exponent of Proposition 4.3 at the order `h'p` is at most the exponent of `𝒰_p`. -/
private theorem ljupA_exponent {R H H' h p C : ℝ} (hR : 0 ≤ R) (hH' : 0 ≤ H') (hHH : H' ≤ H)
    (hh : 4 ≤ h) (hp : 0 < p) (hC : 0 ≤ C) :
    growthExponent d (h / (h - 1) * p) / (h / (h - 1) * p) * (H' + C / h * heightError R H') ≤
      growthExponent d p / p * (H + (2 + 2 * C) / h * heightError R H) := by
  have hh0 : 0 < h := by linarith
  have hH : 0 ≤ H := hH'.trans hHH
  have hB' := liosc_heightError_nonneg hR hH'
  have hBH := liosc_heightError_mono hR hHH
  have hHB := liosc_le_heightError hR hH
  set B := heightError R H
  have hB : 0 ≤ B := hH.trans hHB
  have hA' : growthExponent d (h / (h - 1) * p) / (h / (h - 1) * p) ≤
      (1 + 2 / h) * (growthExponent d p / p) := by
    have := lifaces_ratio_le d hp (show 2 ≤ h by linarith)
    rw [show p * h / (h - 1) = h / (h - 1) * p by ring] at this
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    exact this
  have hAp : 0 ≤ growthExponent d p / p := by unfold growthExponent; positivity
  have hE : H' + C / h * heightError R H' ≤ H + C / h * B :=
    add_le_add hHH (mul_le_mul_of_nonneg_left hBH (by positivity))
  have hsum : (1 + 2 / h) * (H + C / h * B) ≤ H + (2 + 2 * C) / h * B := by
    have h2 : 2 / h * (C / h * B) ≤ C / h * B := by
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one hh0]; linarith
    have h3 : 2 / h * H ≤ 2 / h * B := mul_le_mul_of_nonneg_left hHB (by positivity)
    have h4 : (2 + 2 * C) / h * B = 2 / h * B + C / h * B + C / h * B := by ring
    linear_combination h2 + h3
  refine (mul_le_mul hA' hE (by positivity) (by positivity)).trans ?_
  rw [mul_comm (1 + 2 / h), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum hAp

/-- **`(e.mp.oscmoments)`** (`sections/09-path.tex:119-126`). `k_b` depends on `d`; the constants
`c_×, γ_×, C_×, H_×` of Proposition 4.3, the constant `C_reg` of the Hölder estimate and `C_O`
depend on `d, c*, κ`. With `h = blockLength κ γ ≥ max {4, H_× (1 + R)}`, `m ≥ n + k_b + 6`,
`ϱ_{n+2} ≤ R` and `n + 2 ≤ l ≤ m - k_b - 4`, there is a measurable `O(Q, ω)` which, almost surely,
bounds the oscillation of `u_m[ξ]` on `Q_l = y + □_l` for every cell `Q = y + □_n` of
`𝒞_n(□_{m-2})`, and such that for every `p ∈ [2, c_× (γh)^{-1/2} / 2]` with
`2ph · 4 C_reg γ log 3 ≤ 1` and every event `ℬ` for the uniform cell and the shells
`E[1_ℬ O^p]^{1/p} ≤ C_O 3^l 𝒰_p P[ℬ]^{1/(2ph)}`,
`𝒰_p = exp(A_d(p)/p (H + (2 + 2C_×)/h B_R(H)))`, `H = H_m(n)`. -/
theorem ljupA_oscMoments (d : ℕ) (hd : 2 ≤ d) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ cx γx C Hx Creg CO : ℝ, 0 < cx ∧ cx ≤ 1 ∧ 0 < γx ∧ γx ≤ 1 / 32 ∧ 1 ≤ C ∧ 1 ≤ Hx ∧
      1 ≤ Creg ∧ 0 < CO ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γx → 4 ≤ blockLength κ γ →
      Hx * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m : ℤ, n + kb + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ l : ℤ, n + 2 ≤ l → l ≤ m - kb - 4 →
      ∃ O : (Fin d → ℤ) × (ℤ → ShellField d) → ℝ, Measurable O ∧ (∀ q, 0 ≤ O q) ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ z ∈ cellIndex d n (m - 2),
          ∀ x ∈ cube (latticePt n z) l, ∀ x' ∈ cube (latticePt n z) l,
            |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x'| ≤ O (z, ω)) ∧
        ∀ p : ℝ, 2 ≤ p → p ≤ cx / 2 * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          2 * p * blockLength κ γ * (4 * Creg * γ * Real.log 3) ≤ 1 →
          ∀ B : Set ((Fin d → ℤ) × (ℤ → ShellField d)),
            let ρ := (uniformOn (cellIndex d n (m - 2))).prod M.P.toMeasure
            (∫⁻ q in B, ENNReal.ofReal (O q ^ p) ∂ρ) ^ (1 / p) ≤
              ENNReal.ofReal (CO * (3 : ℝ) ^ l * Real.exp (growthExponent d p / p *
                (height M.nu γ cstar m n +
                  (2 + 2 * C) / blockLength κ γ * heightError R (height M.nu γ cstar m n)))) *
                ρ B ^ (1 / (2 * p * blockLength κ γ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kb, hkb, hP⟩ := chainOscillation_moment_growing_le d hd
  refine ⟨kb, hkb, fun cstar hcstar κ hκ ↦ ?_⟩
  obtain ⟨cx, γx, C, Hx, hcx, hcx1, hγx, hC, hHx, hosc⟩ := hP cstar hcstar κ hκ
  obtain ⟨Creg, γSS, hCreg, hγSS, hγ32, hpath⟩ := ljupA_osc d cstar hcstar.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set K : ℝ := (1 + Creg) * (3 : ℝ) ^ ((Creg + 2) / 4) with hKdef
  set A0 : ℝ := Real.sqrt 3 * (d : ℝ) ^ (1 / 4 : ℝ) * Creg with hA0
  have hK : 0 < K := by positivity
  have hA00 : 0 < A0 := by positivity
  refine ⟨cx, min γx γSS, C, Hx, Creg, A0 * K * C, hcx, hcx1, lt_min hγx hγSS,
    (min_le_right _ _).trans hγ32, hC, hHx, hCreg, by positivity, ?_⟩
  intro R hR γ hγ hγle h4 hHxh M hM hrot ξ hξ n m hnm hρR l hnl hlm
  obtain ⟨X, hXm, hXe, hXp⟩ := hpath γ (hγle.trans (min_le_right _ _)) M hM l
  have hj : l + 1 ≤ m - 2 := by omega
  set Y : (Fin d → ℤ) × (ℤ → ShellField d) → ℝ :=
    fun q ↦ (3 : ℝ) ^ ((X (latticePt n q.1) q.2 : ℝ) / 4) with hYdef
  classical
  set N : (Fin d → ℤ) × (ℤ → ShellField d) → ℝ := fun q ↦
    if q.1 ∈ cellIndex d n (m - 2) then chainOscillation M m ξ n q.1 (l + 1) q.2 else 0 with hNdef
  have hY0 : ∀ q, 0 ≤ Y q := fun q ↦ by positivity
  have hN0 : ∀ q, 0 ≤ N q := fun q ↦ by
    simp only [hNdef]
    split_ifs
    · unfold chainOscillation cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On
      positivity
    · exact le_rfl
  have hYm : Measurable Y := measurable_from_prod_countable_right fun z ↦
    (measurable_of_countable fun k : ℕ ↦ (3 : ℝ) ^ ((k : ℝ) / 4)).comp (hXm (latticePt n z))
  have hNm : Measurable N := measurable_from_prod_countable_right fun z ↦ by
    by_cases hz : z ∈ cellIndex d n (m - 2)
    · simp only [hNdef, ite_eq_left hz]
      exact limomA_measurable_chainOscillation M m ξ hj hz
    · simp only [hNdef, ite_eq_right hz]
      exact measurable_const
  have h3l : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  refine ⟨fun q ↦ A0 * (3 : ℝ) ^ l * Y q * N q, ((measurable_const.mul hYm).mul hNm),
    fun q ↦ mul_nonneg (mul_nonneg (by positivity) (hY0 q)) (hN0 q), ?_, ?_⟩
  · refine (ae_ball_iff (Set.to_countable _)).2 fun z hz ↦ ?_
    filter_upwards [hXp m n z (by omega) (liosc_cube_subset hj hz)] with ω hω x hx x' hx'
    simp only [hNdef, ite_eq_left hz]
    exact hω ξ x hx x' hx'
  intro p hp hpc hpC B ρ
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  replace h4 : (4 : ℝ) ≤ h := by rw [hh]; exact_mod_cast h4
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set r : ℝ := h / (h - 1) * p with hr
  have hκ1 : 1 ≤ h / (h - 1) := by rw [le_div_iff₀ hh1]; linarith
  have hκ2 : h / (h - 1) ≤ 2 := by rw [div_le_iff₀ hh1]; linarith
  have hpr : p ≤ r := le_mul_of_one_le_left hp0.le hκ1
  have hr2 : 2 ≤ r := hp.trans hpr
  have hrc : r ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul hκ2 hpc hp0.le (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination this
  have hP43 := (hosc R hR γ hγ (hγle.trans (min_le_left _ _)) hHxh M hM hrot ξ hξ n m hnm hρR
    (l + 1) (by omega) (by omega) r hr2 hrc).2
  rw [show l + 1 - 2 = l - 1 by ring] at hP43
  -- the moments of `M_{l+1}`
  have hNint : (∫⁻ q, ENNReal.ofReal (N q ^ r) ∂ρ) ^ (1 / r) ≤
      ENNReal.ofReal (C * Real.exp (growthExponent d p / p * (height M.nu γ cstar m n +
        (2 + 2 * C) / h * heightError R (height M.nu γ cstar m n)))) := by
    have hcongr : ∀ ω, (cellAvg (cellIndex d n (m - 2)) fun y ↦ N (y, ω) ^ r) =
        cellAvg (cellIndex d n (m - 2)) fun y ↦ chainOscillation M m ξ n y (l + 1) ω ^ r :=
      fun ω ↦ congrArg _ (funext fun y ↦ by simp only [hNdef, ite_eq_left y.2])
    rw [ljupA_lintegral_cellAvg n (m - 2) M.P.toMeasure N hNm hN0 r]
    simp_rw [hcongr]
    refine hP43.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (by linarith)))
    exact ljupA_exponent hR (gnsplit_height_nonneg hγ hcstar.1 (by omega))
      (sub_nonneg.1 (height_sub_mem (ν := M.nu) hγ hcstar.1 (m := m) (l := n) (l' := l - 1)
        (by omega) (by omega)).1) h4 hp0 (by linarith)
  -- the moments of `3^{X/4}`
  have hs1 : 1 ≤ 2 * p * h := by nlinarith
  have hs2 : 2 * p * h ≤ (2 * Creg * γ * Real.log 3)⁻¹ := by
    have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hC0 : 0 < Creg := by linarith
    rw [← one_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ 2 * p * h * (2 * Creg * γ * Real.log 3) := by positivity
    linear_combination hpC + this
  have hYint : (∫⁻ q, ENNReal.ofReal (Y q ^ (2 * p * h)) ∂ρ) ^ (1 / (2 * p * h)) ≤
      ENNReal.ofReal K := by
    have hs0 : 0 < 2 * p * h := by linarith
    have h1 : ∫⁻ q, ENNReal.ofReal (Y q ^ (2 * p * h)) ∂ρ ≤ ENNReal.ofReal (K ^ (2 * p * h)) :=
      ljupA_lintegral_cellLaw_le n (m - 2) M.P.toMeasure _ (hYm.pow_const _).ennreal_ofReal
        fun z _ ↦ hXe (latticePt n z) _ hs1 hs2
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hK.le,
      mul_one_div_cancel hs0.ne', Real.rpow_one]
  have hH := ljupA_holder_event ρ (measurableSet_toMeasurable ρ B) hYm hNm hY0 hN0
    (A := A0 * (3 : ℝ) ^ l) (p := p) (h := h) (by positivity) hp0 (by linarith)
  rw [measure_toMeasurable] at hH
  refine (ENNReal.rpow_le_rpow (lintegral_mono_set (subset_toMeasurable ρ B))
    (by positivity)).trans (hH.trans ?_)
  refine (mul_le_mul' (mul_le_mul_right hYint _) hNint).trans (le_of_eq ?_)
  rw [mul_right_comm (ENNReal.ofReal (A0 * (3 : ℝ) ^ l)), mul_right_comm _ _ (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end LagrangianIntermittency
