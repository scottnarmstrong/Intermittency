module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.dissipation_equipartition
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.PathMoments.NearTwo.Choices
import LagrangianIntermittency.PathMoments.NearTwo.Expectation
import LagrangianIntermittency.PathMoments.NearTwo.Tiles
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Similarity.Share.Cells

/-! Proof of `LagrangianIntermittency.lagStructureFn_two_near_two`: Theorem 3.5 (`01:163–168`,
`08:47–83`). The quenched bounds of Steps 1–3 are `ljnear_quenched` and the expectation is
`ljnear_expectation`; here are the choices of `K`, `J`, `γ_ε` (Step 4) and the event `𝒢`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

theorem lagStructureFn_two_near_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ γε : ℝ, 0 < γε ∧ γε ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → n + N₀ ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagStructureFn M hd hγ 2 m n ξ < ⊤ ∧
      |(lagStructureFn M hd hγ 2 m n ξ).toReal / (diffusiveTime M n * sigmaBar M m) - 2| ≤ ε := by
  intro ε hε
  have : NeZero d := ⟨by omega⟩
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  have hN : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have hβ : (0 : ℝ) < η / (32 * 9 ^ d) := by positivity
  -- the constants of the cited results, then `K`, `J` and `γ_ε`
  obtain ⟨Cex, cex, hCex, hcex, -, hex⟩ := exit_estimate d hd
  obtain ⟨Ct, ε₀, γ₁, Creg, CA, hCt, -, -, hγ₁, hγ₁', H⟩ := hex cstar hcstar
  obtain ⟨γD, hγD, -, Hen⟩ := PathMoments.ljtwo_energy d hd cstar hcstar
  obtain ⟨k, hk, hαp, hαm⟩ := PathMoments.ljnear_choose_K d hη
  obtain ⟨J, hJ, hδ⟩ := PathMoments.ljnear_choose_J Cex hcex hβ
  obtain ⟨γK, hγK, Heq⟩ :=
    dissipation_equipartition d hd cstar hcstar (k + 2) (by omega) (η / 32) (by positivity)
  obtain ⟨γs, hγs, Hs⟩ := PathMoments.ljnear_choose_gamma (A := 9 ^ J / Cex) (C := Ct)
    (β := (η / (32 * 9 ^ d)) ^ 2) (N := 2 * 3 ^ (d * (k + 4)))
    (div_pos (by positivity) (by linarith)) (by linarith) (pow_pos hβ 2) (by positivity)
  refine ⟨k + 2 + J, min (min γ₁ γD) (min γK γs), lt_min (lt_min hγ₁ hγD) (lt_min hγK hγs),
    (min_le_left _ _).trans ((min_le_left _ _).trans hγ₁'), ?_⟩
  intro γ hγ hγε M hM hRot n m hnm hN0 ξ hξ
  have hγ1 : γ ≤ γ₁ := hγε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγD' : γ ≤ γD := hγε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγK' : γ ≤ γK := hγε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ha, Hb⟩ := H γ hγ hγ1 M hM hRot
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hτ : 0 < diffusiveTime M n := div_pos (zpow_pos three_pos _) (Annealed.sigmaBar M n).2
  -- the scale `i = m - K` of the tiles
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = m - ((k + 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hni : n ≤ i := by omega
  have hJi : (J : ℤ) ≤ i - n := by omega
  obtain ⟨h, hh⟩ : Odd (3 ^ k) := Odd.pow (by decide)
  have h1 : 1 ≤ h := by
    have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right three_pos hk
    omega
  have hhr : (2 : ℝ) * h + 1 = 3 ^ k := by exact_mod_cast hh.symm
  have h3 : (3 : ℝ) ^ (m - 2) = (2 * h + 1) * 3 ^ i := by
    rw [hhr, ← zpow_natCast (3 : ℝ) k, ← zpow_add₀ three_ne_zero]
    congr 1
    omega
  -- the grid `𝒵` and the complement `B` of the event `𝒢`
  have hfin := finite_cellIndex d (i - 2) m
  have hcard : hfin.toFinset.card = 3 ^ (d * (k + 4)) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by omega)]
    congr 2
    omega
  obtain ⟨Ξ, hΞdef⟩ : ∃ Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ,
      Ξ = fun z ↦ exitThreshold M Creg CA ε₀ i (latticePt (i - 2) z) := ⟨_, rfl⟩
  have hμB : M.P.toMeasure (toMeasurable M.P.toMeasure
      (⋃ z ∈ hfin.toFinset, {ω | 9 ^ J / Cex < Ξ z ω})) ≤
        ENNReal.ofReal ((η / (32 * 9 ^ d)) ^ 2) := by
    rw [measure_toMeasurable]
    refine PathMoments.ljnear_bad_le (b := 2 * Real.exp
      (-(9 ^ J / Cex / (Ct * γ * |Real.log γ| ^ 6)))) _ _ _ (fun z _ ↦ ?_) ?_
    · rw [hΞdef]
      exact (Ha i (latticePt (i - 2) z)).2.2.2.1 _ ((le_div_iff₀ (by linarith)).2 hJ)
    · refine le_of_eq_of_le ?_ (Hs γ hγ.1 hγs')
      rw [hcard]
      push_cast
      ring
  -- the almost sure events
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    have h := IntermittentField.ivbridge_regEvent_properties M hM hcstar.1
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  have hexit := (ae_ball_iff hfin.countable).2
    fun z (_ : z ∈ cellIndex d (i - 2) m) ↦ Hb m n hnm i hni (latticePt (i - 2) z)
  -- `Δ_K`, `D_{□_m}/σ̄_m` and `I`
  obtain ⟨hXm, hXint⟩ := Heq γ hγ.1 hγK' M hM hRot m ξ hξ
  rw [← hi] at hXm hXint
  obtain ⟨hYm, hY2, hDint⟩ := Hen γ hγ.1 hγD' M hM hRot m ξ hξ
  have hQm : Measurable fun ω ↦ quenchedLagDissipationFn M hd hγ 2 m n ξ ω :=
    Measurable.comp (g := fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagDissipationFn M hd hγ 2 m n q.2 q.1) (f := fun ω ↦ (ω, ξ))
      (Paths.measurable_quenchedLagDissipationFn M hM hcstar.1 hd hγ 2 m n)
      measurable_prodMk_right
  have hY0 (ω) : 0 ≤ dissipation M m (cube 0 m) ξ ω / sigmaBar M m :=
    Share.dissipation_div_sigmaBar_nonneg M m (cube 0 m) ξ ω
  have hD0 (ω) : 0 ≤ dissipation M m (cube 0 m) ξ ω :=
    (div_nonneg_iff.1 (hY0 ω)).elim And.left fun h ↦ absurd h.2 (not_le.2 hσ)
  have hQD : ∀ᵐ ω ∂M.P.toMeasure, quenchedLagDissipationFn M hd hγ 2 m n ξ ω ≤
      ENNReal.ofReal (2 * 9 ^ d * diffusiveTime M n * dissipation M m (cube 0 m) ξ ω) :=
    hreg.mono fun ω hω ↦ PathMoments.ljtwo_quenched_le M hd hγ m n ξ hω
  -- `S^L_2 = E D^L_2 < ∞`
  have hS : lagStructureFn M hd hγ 2 m n ξ =
      ∫⁻ ω, quenchedLagDissipationFn M hd hγ 2 m n ξ ω ∂M.P.toMeasure :=
    PathMoments.ljtwo_lagStructureFn_eq M hM hcstar.1 hd hγ m n ξ
  have hfinS : ∫⁻ ω, quenchedLagDissipationFn M hd hγ 2 m n ξ ω ∂M.P.toMeasure < ⊤ := by
    have hc : (0 : ℝ) ≤ 2 * 9 ^ d * diffusiveTime M n := mul_nonneg (by positivity) hτ.le
    refine (lintegral_mono_ae hQD).trans_lt ?_
    simp only [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hDint.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hS ▸ hfinS, ?_⟩
  rw [hS, ← integral_toReal hQm.aemeasurable (ae_lt_top hQm hfinS.ne), ← integral_div]
  refine (PathMoments.ljnear_expectation (measurableSet_toMeasurable _ _)
    (a := (1 + 2 / (3 : ℝ) ^ k) ^ d) (b := (1 - 2 / (3 : ℝ) ^ k) ^ d)
    (δ := Real.exp (-(cex * 9 ^ J))) hη hη1 hN (by positivity) hαp hαm (Real.exp_pos _).le hδ
    (hQm.ennreal_toReal.div_const _).aestronglyMeasurable
    (fun ω ↦ div_nonneg ENNReal.toReal_nonneg (mul_pos hτ hσ).le) ?_ hXm
    (fun ω ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) hXint hYm hY0 hY2 hμB ?_).trans hηε
  · -- `0 ≤ I ≤ 2·9^d D_{□_m}/σ̄_m`
    filter_upwards [hQD] with ω hω
    have h := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (by positivity) hτ.le) (hD0 ω)) hω
    refine (div_le_iff₀ (mul_pos hτ hσ)).2 (h.trans_eq ?_)
    field_simp
  · -- the two bounds on `𝒢`
    have hδ1 : Real.exp (-(cex * 9 ^ J)) ≤ 1 := Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hcex.le (by positivity)))
    filter_upwards [hreg, hexit] with ω hω hω' hωB
    have hΞ (z) (hz : z ∈ cellIndex d (i - 2) m) : Ξ z ω ≤ 9 ^ J / Cex := by
      refine not_lt.1 fun hlt ↦ hωB (subset_toMeasurable _ _ (Set.mem_iUnion₂.2 ⟨z, ?_, hlt⟩))
      exact hfin.mem_toFinset.2 hz
    have h9 : (9 : ℝ) ^ J ≤ (3 : ℝ) ^ (2 * (i - n)) := by
      rw [show (9 : ℝ) ^ J = (3 : ℝ) ^ (2 * (J : ℤ)) by
        rw [zpow_mul, zpow_natCast]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [← hhr]
    refine PathMoments.ljnear_quenched M hd hγ (n := n) h1 h3 (by omega) ξ hω (Real.exp_pos _).le
      hδ1 (Real.iSup_nonneg fun _ ↦ abs_nonneg _) (fun z hz x hx ↦ ?_) (fun y ↦ ?_)
    · have hC : Cex * exitThreshold M Creg CA ε₀ i (latticePt (i - 2) z) ω ≤ 9 ^ J := by
        have h := hΞ z hz
        rw [hΞdef] at h
        rw [mul_comm]
        exact (le_div_iff₀ (by linarith)).1 h
      refine (hω' z hz _ (Set.mem_insert_of_mem _ rfl) _ hτ le_rfl
        (mul_le_mul_of_nonneg_right (hC.trans h9) hτ.le) x hx).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      rw [mul_div_cancel_right₀ _ hτ.ne']
      exact mul_le_mul_of_nonneg_left h9 hcex.le
    · have := (finite_cellIndex d i m).to_subtype
      exact le_ciSup (f := fun y : cellIndex d i m ↦
        |dissipation M m (cube (latticePt i y) i) ξ ω / sigmaBar M m - 1|)
        (Set.finite_range _).bddAbove y

end

end LagrangianIntermittency.Provider
