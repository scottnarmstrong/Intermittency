module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.dissipation_equipartition
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.PathMoments.Occupation.Energy
import LagrangianIntermittency.PathMoments.Parameters.Threshold
import LagrangianIntermittency.PathMoments.Two.Lower

/-!
# Proof of `LagrangianIntermittency.lagStructureFn_two_comparable`

`sections/08-two.tex:30–45` (proof of Theorem 3.1(a)). With `b₀ = max {1, C_ex, 1/c_ex}`,
`c = 3^{−d}/(128 b₀)` and `C = 4·9^d`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

theorem lagStructureFn_two_comparable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal (c * diffusiveTime M n * sigmaBar M m) ≤ lagStructureFn M hd hγ 2 m n ξ ∧
      lagStructureFn M hd hγ 2 m n ξ = lagDissipationFn M hd hγ 2 m n ξ ∧
      lagStructureFn M hd hγ 2 m n ξ ≤ ENNReal.ofReal (C * diffusiveTime M n * sigmaBar M m) := by
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := exit_estimate d hd
  obtain ⟨Ct, ε₀, γe, Creg, CA, hCt, -, -, hγe, -, hexit⟩ := hexit cstar hcstar
  obtain ⟨γD, hγD, -, henergy⟩ := PathMoments.ljtwo_energy d hd cstar hcstar
  obtain ⟨γK, hγK, hequi⟩ :=
    dissipation_equipartition d hd cstar hcstar 3 (by norm_num) (1 / 8) (by norm_num)
  -- `γ₁` lies below the three thresholds and has `C_t γ |log γ|⁶ ≤ 1`
  obtain ⟨γ₁, hγ₁, hγ₁32, hthr⟩ := PathMoments.ljmpar_exists_threshold (κ := 1) (csharp := 1)
    (γthr := min γe (min γD γK)) (Creg := 1) (cloc := 1) (by norm_num) one_pos
    (lt_min hγe (lt_min hγD hγK)) one_pos one_pos 0 0 0 0 Ct 0 0 0
  set b : ℝ := max 1 (max Cex cex⁻¹) with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := one_pos.trans_le hb1
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨(3 ^ d : ℝ)⁻¹ / (128 * b), 4 * 9 ^ d, γ₁, by positivity, ?_, ?_, hγ₁, hγ₁32,
    fun γ hγ hγle M hM hRot n m hnm ξ hξ ↦ ?_⟩
  · rw [div_le_one (by positivity)]
    exact (inv_le_one_of_one_le₀ h3d).trans (by linarith)
  · have : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨hmin, -, h4, -, -, -, h3, -, -, -, hlog, -⟩ := hthr γ hγ.1 hγle
  have hτ : 0 < diffusiveTime M n := div_pos (zpow_pos three_pos _) (Annealed.sigmaBar M n).2
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have heq := PathMoments.ljtwo_lagStructureFn_eq M hM hcstar.1 hd hγ m n ξ
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    have h := IntermittentField.ivbridge_regEvent_properties M hM hcstar.1
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  rw [heq]
  refine ⟨?_, rfl, ?_⟩
  swap
  · -- upper bound: `w ≤ 1` and `E[D_{□_m}] ≤ 2 σ̄_m`
    have hD := (henergy γ hγ.1 (hmin.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM
      hRot m ξ hξ).2.2
    have h9 : (0 : ℝ) ≤ 2 * 9 ^ d * diffusiveTime M n := by positivity
    refine (lintegral_mono_ae (g := fun ω ↦ ENNReal.ofReal (2 * 9 ^ d * diffusiveTime M n) *
      ENNReal.ofReal (dissipation M m (cube 0 m) ξ ω)) (hΩ.mono fun ω hω ↦ ?_)).trans ?_
    · rw [← ENNReal.ofReal_mul h9]
      exact PathMoments.ljtwo_quenched_le M hd hγ m n ξ hω
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hD _).trans_eq ?_
    rw [← ENNReal.ofReal_mul h9]
    congr 1
    ring
  -- lower bound
  obtain ⟨hthreshold, hae⟩ := hexit γ hγ (hmin.trans (min_le_left _ _)) M hM hRot
  obtain ⟨hΞ1, hΞm, -, -, hΞmom⟩ := hthreshold (m - 2) 0
  have hae := hae m n hnm (m - 2) (by omega) 0
  obtain ⟨hXm, hX⟩ := hequi γ hγ.1 (hmin.trans ((min_le_right _ _).trans (min_le_right _ _)))
    M hM hRot m ξ hξ
  set Ξ := exitThreshold M Creg CA ε₀ (m - 2) 0 with hΞ
  set X : (ℤ → ShellField d) → ℝ := fun ω ↦ ⨆ y : cellIndex d (m - (3 : ℕ)) m,
    |dissipation M m (cube (latticePt (m - (3 : ℕ)) y) (m - (3 : ℕ))) ξ ω / sigmaBar M m - 1|
    with hXdef
  -- `P[Ξ ≥ 40] ≤ 1/8`
  have hA : M.P.toMeasure {ω | ENNReal.ofReal 40 ≤ ENNReal.ofReal (Ξ ω)} ≤
      ENNReal.ofReal (1 / 8) := by
    have hL : 0 < Ct * γ * |Real.log γ| ^ 6 := by
      have : Real.log γ ≠ 0 := (Real.log_neg hγ.1 (hγ.2.trans_lt (by norm_num))).ne
      have := one_pos.trans_le hCt
      have := hγ.1
      positivity
    have hq : (1 : ℝ) ≤ (Ct * γ * |Real.log γ| ^ 6)⁻¹ := by
      refine (one_le_inv₀ hL).2 (le_trans (le_mul_of_one_le_left hL.le ?_) hlog)
      nlinarith
    have h5 := hΞmom 1 le_rfl hq
    simp only [Real.rpow_one] at h5
    have h := (mul_meas_ge_le_lintegral₀ hΞm.ennreal_ofReal (ENNReal.ofReal 40)).trans h5
    rw [show ENNReal.ofReal 5 = ENNReal.ofReal 40 * ENNReal.ofReal (1 / 8) by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).1 h
  -- `P[max_P |D_P/σ̄_m − 1| ≥ 1/2] ≤ 1/4`
  have hB : M.P.toMeasure {ω | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (X ω)} ≤
      ENNReal.ofReal (1 / 4) := by
    have h := (mul_meas_ge_le_lintegral₀ hXm.ennreal_ofReal (ENNReal.ofReal (1 / 2))).trans hX
    rw [show ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num] at h
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).1 h
  set G := ({ω | ENNReal.ofReal 40 ≤ ENNReal.ofReal (Ξ ω)} ∪
    {ω | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (X ω)})ᶜ with hG
  have hGm : NullMeasurableSet G M.P.toMeasure :=
    ((nullMeasurableSet_le aemeasurable_const hΞm.ennreal_ofReal).union
      (nullMeasurableSet_le aemeasurable_const hXm.ennreal_ofReal)).compl
  have hPG : ENNReal.ofReal (5 / 8) ≤ M.P.toMeasure G := by
    have h1 : (1 : ℝ≥0∞) ≤ M.P.toMeasure G +
        (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4)) := by
      rw [← measure_univ (μ := M.P.toMeasure), ← Set.compl_union_self
        ({ω | ENNReal.ofReal 40 ≤ ENNReal.ofReal (Ξ ω)} ∪
          {ω | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (X ω)})]
      exact (measure_union_le _ _).trans
        (add_le_add_right ((measure_union_le _ _).trans (add_le_add hA hB)) _)
    refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4))
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).1
      (le_of_eq_of_le ?_ h1)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    norm_num
  set t : ℝ := diffusiveTime M n / (40 * b) with ht
  have ht0 : 0 < t := by positivity
  have htτ : t ≤ diffusiveTime M n := div_le_self hτ.le (by linarith)
  set K : ℝ := (3 ^ d : ℝ)⁻¹ * t * sigmaBar M m / 2 with hK
  have hmain : ∀ᵐ ω ∂M.P.toMeasure, G.indicator (fun _ ↦ ENNReal.ofReal K) ω ≤
      quenchedLagDissipationFn M hd hγ 2 m n ξ ω := by
    filter_upwards [hΩ, hae] with ω hω hex
    refine Set.indicator_apply_le' (fun hωG ↦ ?_) (fun _ ↦ zero_le)
    simp only [hG, Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hωG
    have hΞ40 : Ξ ω < 40 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hωG.1
    have hXω : X ω < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hωG.2
    have h32 : m - 2 - 1 = m - 3 := by ring
    refine PathMoments.ljtwoA_quenched_ge M hd hγ m n ξ hω ht0 htτ (fun x hx ↦ ?_) ?_
    · have hcond : Cex * Ξ ω * t ≤ (3 : ℝ) ^ (2 * (m - 2 - n)) * diffusiveTime M n := by
        have h1 : Cex * Ξ ω ≤ b * 40 :=
          mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hΞ40.le
            (zero_le_one.trans (hΞ1 ω)) hb0.le
        refine (mul_le_mul_of_nonneg_right h1 ht0.le).trans ?_
        rw [show b * 40 * t = diffusiveTime M n by rw [ht]; field_simp]
        exact le_mul_of_one_le_left hτ.le (one_le_zpow₀ (by norm_num) (by omega))
      refine (hex _ (Set.mem_insert_of_mem _ rfl) t ht0 htτ hcond x
        (h32 ▸ subset_closure hx)).trans ?_
      have h40 : 1 ≤ cex * ((3 : ℝ) ^ (2 * (m - 2 - n)) * diffusiveTime M n / t) := by
        have h1 : 1 ≤ cex * b := by
          have := mul_le_mul_of_nonneg_left
            (show cex⁻¹ ≤ b from (le_max_right _ _).trans (le_max_right _ _)) hcex.le
          rwa [mul_inv_cancel₀ hcex.ne'] at this
        have h2 : (1 : ℝ) ≤ 3 ^ (2 * (m - 2 - n)) := one_le_zpow₀ (by norm_num) (by omega)
        rw [show (3 : ℝ) ^ (2 * (m - 2 - n)) * diffusiveTime M n / t =
          (3 : ℝ) ^ (2 * (m - 2 - n)) * (40 * b) by rw [ht]; field_simp]
        calc (1 : ℝ) ≤ cex * b * (3 ^ (2 * (m - 2 - n)) * 40) :=
              one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 (by norm_num))
          _ = _ := by ring
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (neg_le_neg h40)).trans ?_)
      rw [Real.exp_neg]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    · have h0 : (0 : Fin d → ℤ) ∈ cellIndex d (m - (3 : ℕ)) m := by
        change _ ∈ openCubeSet (originCube d m)
        have : ((3 : ℝ) ^ (m - (3 : ℕ)) • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
          funext i
          simp
        rw [this]
        refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
        have : (0 : ℝ) < 3 ^ m := zpow_pos three_pos _
        constructor <;> simp [this]
      have := (finite_cellIndex d (m - (3 : ℕ)) m).to_subtype
      have hle := (le_ciSup (Set.finite_range fun y : cellIndex d (m - (3 : ℕ)) m ↦
        |dissipation M m (cube (latticePt (m - (3 : ℕ)) y) (m - (3 : ℕ))) ξ ω /
          sigmaBar M m - 1|).bddAbove ⟨0, h0⟩).trans hXω.le
      have h00 : latticePt (m - 3) (0 : Fin d → ℤ) = 0 := by
        funext i
        simp [latticePt]
      simp only [Nat.cast_ofNat] at hle
      rw [h00] at hle
      have := (abs_le.1 hle).1
      rw [← div_le_div_iff_of_pos_right hσ]
      rw [div_right_comm, div_self hσ.ne']
      linarith
  refine le_trans ?_ (lintegral_mono_ae hmain)
  rw [lintegral_indicator_const₀ hGm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hPG _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hK, ht]
  field_simp
  ring

end LagrangianIntermittency.Provider
