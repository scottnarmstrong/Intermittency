module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Laws.Joint.Law
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import SpontaneousStochasticity.Brown.Path
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Genealogy.Descent.Point
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Triple.Decouple
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Similarity.Share.Cells
import SpontaneousStochasticity.Brown.Clock
import SpontaneousStochasticity.Tight.DiscountedExit

/-!
# Convergence of the path and the exit probability (Theorem 3.18, Step 2, 11:67)

`X̃` converges in law to `√2 W`.  With `V_Q = y_Q + □_{n+K}`, `K → ∞`: `ℙ[T(V_Q) ≤ t₀τ_n] → 0`,
since leaving `V_Q` forces `sup_{s ≤ t₀} |X̃_s| ≥ (3^K − 1)/2` and `X̃` is tight.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Elementwise

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

section Sequence

variable (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {m n : ℕ → ℤ}
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) {t₀ : ℝ} (ht₀ : 0 < t₀)

include hcstar hγ0 hM hRot hmn ht₀

/-- The rescaled stopped path `X̃` converges in law to `√2 W` (tested on bounded Lipschitz
functions). -/
theorem llpath1_tendsto_path (Ψ : C(Set.Icc (0 : ℝ) t₀, Vec d) →ᵇ ℝ≥0)
    (hΨ : ∃ L, LipschitzWith L Ψ) :
    Tendsto (fun N ↦ ∫⁻ p, Ψ (windowOf 0 t₀ (diffusiveTime (M N) (n N)) fun t ↦
          (3 : ℝ) ^ (-n N) • (p.2 (stoppedTime (cube 0 (m N)) t p.2) - p.2 0))
        ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
      (𝓝 (∫⁻ w, Ψ (windowOf 0 t₀ 1 fun t ↦ w t)
        ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure)) := by
  have hJ : Tendsto (fun N ↦ ∫⁻ _p, (1 : ℝ≥0∞) ∂(Laws.lljoint_law (M N) hd (hγ N) (m N)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have := Laws.lljoint_isProbabilityMeasure (M N) (hM N) hcstar.1 hd (hγ N) (m N)
    rw [lintegral_const, measure_univ, one_mul]
  have h := llpath1_tendsto_decouple hd hcstar hγ hγ0 hM hRot hmn ht₀ Ψ hΨ (fun _ _ _ ↦ 1)
    (fun _ _ ↦ measurable_const) 1 (fun _ _ _ ↦ le_rfl) hJ
  simpa only [one_mul] using h

/-- `ℙ[T(V_Q) ≤ t₀τ_n] → 0` for the concentric enlargements `V_Q = y_Q + □_{n+K}`, `K → ∞`, of the
cell `Q` of the starting point. -/
theorem llpath1_tendsto_exit {k : ℕ → ℤ} (hk : Tendsto k atTop atTop)
    (hkm : ∀ᶠ N in atTop, n N + k N ≤ m N - 2) :
    Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun _ w ↦
        if ContinuousPath.exitTime (cube (latticePt (n N) (cellOf (n N) (w 0))) (n N + k N)) w ≤
          ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0) atTop (𝓝 0) := by
  set BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBW
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  set W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
    windowOf 0 t₀ 1 fun t ↦ w t with hWd
  have hW : Measurable W := by
    have h := llpath1_measurable_window (d := d) t₀ 1 1 0
    simp only [one_smul, sub_zero] at h
    exact h
  -- the Lipschitz tests of the event `sup |X̃| ≥ j + 1`
  set g : ℕ → C(Set.Icc (0 : ℝ) t₀, Vec d) → ℝ := fun j φ ↦ max (min (‖φ‖ - j) 1) 0 with hg
  have hg0 : ∀ j φ, 0 ≤ g j φ := fun j φ ↦ le_max_right _ _
  have hg1 : ∀ j φ, g j φ ≤ 1 := fun j φ ↦ max_le (min_le_right _ _) zero_le_one
  have hgL : ∀ j φ φ', |g j φ - g j φ'| ≤ dist φ φ' := by
    intro j φ φ'
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), dist_eq_norm,
      sub_sub_sub_cancel_right]
    exact abs_norm_sub_norm_le φ φ'
  have hgc : ∀ j, Continuous (g j) := fun j ↦ by
    simp only [hg]
    fun_prop
  set f : ℕ → C(Set.Icc (0 : ℝ) t₀, Vec d) →ᵇ ℝ≥0 := fun j ↦
    BoundedContinuousFunction.mkOfBound ⟨fun φ ↦ (g j φ).toNNReal,
      continuous_real_toNNReal.comp (hgc j)⟩ 1 (fun φ φ' ↦ by
        change dist (g j φ).toNNReal (g j φ').toNNReal ≤ 1
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (hg0 _ _), Real.coe_toNNReal _ (hg0 _ _), abs_le]
        constructor <;> linarith [hg0 j φ, hg0 j φ', hg1 j φ, hg1 j φ']) with hf
  have hfL : ∀ j, ∃ L, LipschitzWith L (f j) := fun j ↦
    ⟨1, LipschitzWith.of_dist_le_mul fun φ φ' ↦ by
      change dist (g j φ).toNNReal (g j φ').toNNReal ≤ _
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (hg0 _ _), Real.coe_toNNReal _ (hg0 _ _),
        NNReal.coe_one, one_mul]
      exact hgL _ _ _⟩
  have hfm : ∀ j, Measurable fun φ ↦ (f j φ : ℝ≥0∞) := fun j ↦
    (f j).continuous.measurable.coe_nnreal_ennreal
  have ha : Tendsto (fun j ↦ ∫⁻ w, f j (W w) ∂BW) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := BW)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun j ↦ (hfm j).comp hW) (fun j ↦ ae_of_all _ fun w ↦ ?_) (by simp)
      (ae_of_all _ fun w ↦ ?_)
    · change ((g j (W w)).toNNReal : ℝ≥0∞) ≤ 1
      exact_mod_cast Real.toNNReal_le_one.2 (hg1 _ _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨J, hJ⟩ := exists_nat_ge ‖W w‖
      refine (eventually_ge_atTop J).mono fun j hj ↦ ?_
      have hle : ‖W w‖ - j ≤ 0 := sub_nonpos.2 (hJ.trans (Nat.cast_le.2 hj))
      change (0 : ℝ≥0∞) = ((g j (W w)).toNNReal : ℝ≥0∞)
      rw [hg]
      dsimp only
      rw [max_eq_right ((min_le_left _ _).trans hle), Real.toNNReal_zero, ENNReal.coe_zero]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := (ha.eventually_lt_const hε).exists
  have hX := llpath1_tendsto_path hd hcstar hγ hγ0 hM hRot hmn ht₀ (f j) (hfL j)
  have hbig : ∀ᶠ N in atTop, (j : ℝ) + 1 ≤ ((3 : ℝ) ^ (k N) - 1) / 2 := by
    refine (hk.eventually_ge_atTop (2 * j + 3 : ℤ)).mono fun N hN ↦ ?_
    have h1 : (3 : ℝ) ^ (2 * j + 3 : ℤ) ≤ 3 ^ (k N) := zpow_le_zpow_right₀ (by norm_num) hN
    have h2 : (2 : ℝ) * j + 3 ≤ 3 ^ (2 * j + 3 : ℤ) := by
      rw [show (2 * j + 3 : ℤ) = ((2 * j + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) (2 * j + 3)
      norm_num at h ⊢
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    linarith
  filter_upwards [hX.eventually_lt_const hj, hbig, hkm,
    hmn.eventually_ge_atTop 2] with N hN hNbig hNkm hNmn
  refine le_trans ?_ hN.le
  rw [← Laws.lljoint_lagExpect_eq (M N) (hM N) hcstar.1 hd (hγ N) (m N)
    (G := fun _ w ↦ (f j (windowOf 0 t₀ (diffusiveTime (M N) (n N)) fun t ↦
      (3 : ℝ) ^ (-n N) • (w (stoppedTime (cube 0 (m N)) t w) - w 0)) : ℝ≥0∞))
    ((hfm j).comp ((llpath1_measurable_stoppedWindow
      (cube_isDomain (0 : Vec d) (m N)).1 t₀ _ _).comp measurable_snd))]
  refine Laws.lljoint_lagExpect_le_of_ae (M N) (hM N) hcstar.1 hd (hγ N) (m N)
    ((llpath1_ae_start_mem (M N) (hM N) hcstar.1 hd (hγ N) (m N)).mono fun p hp ↦ ?_)
  split_ifs with hexit
  swap
  · exact zero_le
  set w := p.2 with hw
  set τ := diffusiveTime (M N) (n N) with hτd
  have hτ : 0 < τ := div_pos (zpow_pos (by norm_num) _) (Share.sigmaBar_pos _ _)
  set y := latticePt (n N) (cellOf (n N) (w 0)) with hy
  set V := cube y (n N + k N) with hV
  have hVo : IsOpen V := (cube_isDomain y (n N + k N)).1
  have hVm : V ⊆ cube (0 : Vec d) (m N) :=
    liosc_cube_subset hNkm (gndesc_cellOf_mem (by omega) hp)
  set T := ContinuousPath.exitTime V w with hT
  have hTtop : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hexit
  set s0 := T.toNNReal with hs0
  have hs0T : (s0 : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTtop
  -- the exit is attained
  have hout : w s0 ∉ V := by
    obtain ⟨⟨s, hs⟩, hsV⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy V hVo s0 w).1 hs0T.ge
    have h1 : T ≤ (s : ℝ≥0∞) := ContinuousPath.exitTime_le_of_notMem V w s hsV
    have h2 : s = s0 := le_antisymm hs (ENNReal.coe_le_coe.1 (hs0T.le.trans h1))
    exact h2 ▸ hsV
  have hstop : stoppedTime (cube 0 (m N)) s0 w = s0 := by
    have hmono : T ≤ ContinuousPath.exitTime (cube (0 : Vec d) (m N)) w :=
      ContinuousPath.exitTime_mono hVm w
    unfold stoppedTime
    rw [min_eq_left (hs0T.le.trans hmono), ENNReal.toNNReal_coe]
  have hs0t : (s0 : ℝ) ≤ t₀ * τ := by
    have h := ENNReal.toReal_le_of_le_ofReal (mul_pos ht₀ hτ).le hexit
    exact h
  have hσ : (s0 : ℝ) / τ ∈ Set.Icc (0 : ℝ) t₀ :=
    ⟨div_nonneg s0.2 hτ.le, (div_le_iff₀ hτ).2 hs0t⟩
  set Xt := windowOf 0 t₀ τ fun t ↦
    (3 : ℝ) ^ (-n N) • (w (stoppedTime (cube 0 (m N)) t w) - w 0) with hXt
  have hXt' : Xt ⟨_, hσ⟩ = (3 : ℝ) ^ (-n N) • (w s0 - w 0) := by
    have hcont : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦ (3 : ℝ) ^ (-n N) •
        (w (stoppedTime (cube 0 (m N)) ((s : ℝ) * τ).toNNReal w) - w 0) := by
      have hs := llpath1_continuous_stoppedTime (cube (0 : Vec d) (m N)) w
      fun_prop
    rw [hXt, windowOf_apply hcont]
    dsimp only
    rw [div_mul_cancel₀ _ hτ.ne', Real.toNNReal_coe, hstop]
  have hnorm : (j : ℝ) + 1 ≤ ‖Xt‖ := by
    refine hNbig.trans (le_trans ?_ (ContinuousMap.norm_coe_le_norm Xt ⟨_, hσ⟩))
    have h3 : (0 : ℝ) < 3 ^ (n N) := zpow_pos (by norm_num) _
    have hfar : (3 : ℝ) ^ (n N + k N) / 2 ≤ ‖w s0 - y‖ := by
      rw [hV, mem_cube_iff_norm_sub_lt, not_lt] at hout
      exact hout
    have hnear : ‖w 0 - y‖ ≤ (3 : ℝ) ^ (n N) / 2 := llpath1_norm_sub_cell_le _ _
    have htri := norm_sub_le_norm_sub_add_norm_sub (w s0) (w 0) y
    rw [hXt', norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) _).le, zpow_neg,
      le_inv_mul_iff₀ h3]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hfar
    linarith
  change (1 : ℝ≥0∞) ≤ ((g j Xt).toNNReal : ℝ≥0∞)
  have h1 : g j Xt = 1 := by
    rw [hg]
    dsimp only
    rw [min_eq_right (by linarith), max_eq_left zero_le_one]
  rw [h1, Real.toNNReal_one, ENNReal.coe_one]

end Sequence

end LagrangianIntermittency.PathLaw
