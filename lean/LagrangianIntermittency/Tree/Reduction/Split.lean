module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Translated.Cell
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Tree.Reduction.Exit
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import LagrangianIntermittency.Decay.Low.Gaussian
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Tree.Reduction.Increments
import LagrangianIntermittency.Tree.Reduction.Measurable

/-! # Lemma 16.2, Step 2: the Markov splitting

`sections/13-tree.tex:39-42, 55-58`. The Markov property at the times `t_{j+1} − t_j` and `τ_n`
gives `f_j(x) = 𝔼^x_ω[1_{τ_n<T°} Φ_j(𝔹(x), D_0) (P_{α_j τ_{s_j}} f_{j+1})(X_{τ_n})]`, hence
`e.tree.split`; and the mean bound `e.tree.mean` for the Gaussian average. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- Every path starts at `x`, `𝖯^x_ω`-almost surely, for every sample `ω`. -/
theorem lltree2_ae_start (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    ∀ᵐ w ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure, w 0 = x := by
  by_cases hω : ω ∈ OmegaReg d γ
  · exact Process.ljmartA_ae_start hd hγ ν m hω x
  · rw [(cutoffDiffusion_spec hd hγ ν m ω).2 hω x]
    exact (ae_dirac_iff ((ContinuousPath.measurable_coordinateProcess 0)
      (measurableSet_singleton x))).2 rfl

/-- The restart identity for nonnegative bounded real observables. -/
private theorem lltree2_restart_nonneg (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (t : ℝ≥0) {G F : ContinuousPath (Vec d) → ℝ}
    (hG : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] G)
    (hF : Measurable F) (hG0 : ∀ w, 0 ≤ G w) (hF0 : ∀ w, 0 ≤ F w)
    (hF2 : ∀ w, F w ≤ 2) :
    ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * F (ContinuousPath.shift t w)) w ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure =
      ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * ∫ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
  have hS := Process.llmarkov_measurableSet_alive (d := d) hU t
  have hGm : Measurable G := hG.mono
    (ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t) le_rfl
  have hk := Process.llmarkov_measurable_kernel hd hγ ν m ω
  have hprob : ∀ y, IsProbabilityMeasure (cutoffDiffusion hd hγ ν m ω y).toMeasure := fun y ↦
    (cutoffDiffusion hd hγ ν m ω y).2
  set E := fun y ↦ ∫ v, F v ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure with hE
  have hEm : Measurable E := (hF.stronglyMeasurable.integral_kernel
    (κ := (⟨_, hk⟩ : Kernel (Vec d) (ContinuousPath (Vec d))))).measurable
  have hE0 : ∀ y, 0 ≤ E y := fun y ↦ integral_nonneg hF0
  have hofE : ∀ y, ENNReal.ofReal (E y) =
      ∫⁻ v, ENNReal.ofReal (F v) ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure := fun y ↦
    ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hF.aestronglyMeasurable 2
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (hF0 w)]; exact hF2 w)) (ae_of_all _ hF0)
  have key := Process.llmarkov_restart hd hγ ν m ω hU x t
    (G := fun w ↦ ENNReal.ofReal (G w)) (ENNReal.measurable_ofReal.comp hG)
    (F := fun w ↦ ENNReal.ofReal (F w)) (ENNReal.measurable_ofReal.comp hF)
  simp only [← hofE] at key
  have conv : ∀ H : ContinuousPath (Vec d) → ℝ, Measurable H → (∀ w, 0 ≤ H w) →
      ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ G w * H w) w
          ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure =
        (∫⁻ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ ENNReal.ofReal (G w) * ENNReal.ofReal (H w)) w
          ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure).toReal := by
    intro H hH hH0
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦
      Set.indicator_nonneg (fun w _ ↦ mul_nonneg (hG0 w) (hH0 w)) w)
      ((hGm.mul hH).indicator hS).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
    · simp only [Set.indicator_of_mem hw, ENNReal.ofReal_mul (hG0 w)]
    · simp only [Set.indicator_of_notMem hw, ENNReal.ofReal_zero]
  rw [conv (fun w ↦ F (ContinuousPath.shift t w))
    (hF.comp (ContinuousPath.measurable_shift_fixed t))
      (fun w ↦ hF0 _), conv (fun w ↦ E (w t))
      (hEm.comp (ContinuousPath.measurable_coordinateProcess t)) fun w ↦ hE0 _, key]

/-- **The restart identity for bounded real observables**: on `{t < T(U)}`, with an
`ℱ_t`-measurable multiplier `G`, `F(X_{t+·})` may be replaced by `𝔼^{X_t}_ω F`. -/
theorem lltree2_restart (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (t : ℝ≥0) {G F : ContinuousPath (Vec d) → ℝ}
    (hG : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] G)
    (hF : Measurable F) (hG1 : ∀ w, |G w| ≤ 1) (hF1 : ∀ w, |F w| ≤ 1) :
    ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * F (ContinuousPath.shift t w)) w ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure =
      ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ G w * ∫ v, F v ∂(cutoffDiffusion hd hγ ν m ω (w t)).toMeasure) w
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure with hμ
  set S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} with hSdef
  have hS : MeasurableSet S := Process.llmarkov_measurableSet_alive (d := d) hU t
  have hμp : IsProbabilityMeasure μ := (cutoffDiffusion hd hγ ν m ω x).2
  have hprob : ∀ y, IsProbabilityMeasure (cutoffDiffusion hd hγ ν m ω y).toMeasure := fun y ↦
    (cutoffDiffusion hd hγ ν m ω y).2
  have hk := Process.llmarkov_measurable_kernel hd hγ ν m ω
  have hGm : Measurable G := hG.mono
    (ContinuousPath.canonicalFiltration.le (Ω := ContinuousPath (Vec d)) t) le_rfl
  set E := fun y ↦ ∫ v, F v ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure with hE
  have hEm : Measurable E := (hF.stronglyMeasurable.integral_kernel
    (κ := (⟨_, hk⟩ : Kernel (Vec d) (ContinuousPath (Vec d))))).measurable
  have hE1 : ∀ y, |E y| ≤ 1 := fun y ↦ lltree2_abs_integral_le_one _ hF1
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  have hcoord := ContinuousPath.measurable_coordinateProcess (alpha := Vec d) t
  have hFi : ∀ y, Integrable F (cutoffDiffusion hd hγ ν m ω y).toMeasure := fun y ↦
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF1)
  have hE1' : ∀ y, ∫ v, (F v + 1) ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure = E y + 1 := by
    intro y
    rw [integral_add (hFi y) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hone : ∀ y, ∫ _, (1 : ℝ) ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure = 1 := fun y ↦ by
    rw [integral_const, probReal_univ, one_smul]
  have hG0 : ∀ w, 0 ≤ G w + 1 := fun w ↦ by linarith [(abs_le.1 (hG1 w)).1]
  have hG2 : ∀ w, G w + 1 ≤ 2 := fun w ↦ by linarith [(abs_le.1 (hG1 w)).2]
  have hF0 : ∀ w, 0 ≤ F w + 1 := fun w ↦ by linarith [(abs_le.1 (hF1 w)).1]
  have hF2 : ∀ w, F w + 1 ≤ 2 := fun w ↦ by linarith [(abs_le.1 (hF1 w)).2]
  have h11 := lltree2_restart_nonneg hd hγ ν m ω hU x t (G := fun w ↦ G w + 1)
    (F := fun w ↦ F w + 1) (hG.add_const 1) (hF.add_const 1) hG0 hF0 hF2
  have h01 := lltree2_restart_nonneg hd hγ ν m ω hU x t (G := fun _ ↦ 1)
    (F := fun w ↦ F w + 1) measurable_const (hF.add_const 1) (fun _ ↦ zero_le_one) hF0 hF2
  simp only [hE1'] at h11 h01
  have hint : ∀ H : ContinuousPath (Vec d) → ℝ, Measurable H → (∀ w, |H w| ≤ 4) →
      Integrable (S.indicator H) μ := fun H hH h4 ↦
    (Integrable.of_bound hH.aestronglyMeasurable 4 (ae_of_all _ h4)).indicator hS
  have h4 : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 2 → |a * b| ≤ 4 := fun a b ha hb ↦ by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  have hGa : ∀ w, |G w + 1| ≤ 2 := fun w ↦ abs_le.2 ⟨by linarith [hG0 w], hG2 w⟩
  have hFa : ∀ w, |F w + 1| ≤ 2 := fun w ↦ abs_le.2 ⟨by linarith [hF0 w], hF2 w⟩
  have hEa : ∀ y, |E y + 1| ≤ 2 := fun y ↦ abs_le.2
    ⟨by linarith [(abs_le.1 (hE1 y)).1], by linarith [(abs_le.1 (hE1 y)).2]⟩
  have h1a : |(1 : ℝ)| ≤ 2 := by norm_num
  have combine : ∀ a b : ContinuousPath (Vec d) → ℝ, Measurable b → (∀ w, |b w + 1| ≤ 2) →
      (∫ w, S.indicator (fun w ↦ G w * b w) w ∂μ) =
        (∫ w, S.indicator (fun w ↦ (G w + 1) * (b w + 1)) w ∂μ) -
          (∫ w, S.indicator (fun w ↦ (G w + 1) * 1) w ∂μ) -
          (∫ w, S.indicator (fun w ↦ 1 * (b w + 1)) w ∂μ) +
          ∫ w, S.indicator (fun _ ↦ (1 : ℝ) * 1) w ∂μ := by
    intro _ b hb hb2
    have i1 := hint (fun w ↦ (G w + 1) * (b w + 1)) ((hGm.add_const 1).mul (hb.add_const 1))
      fun w ↦ h4 _ _ (hGa w) (hb2 w)
    have i2 := hint (fun w ↦ (G w + 1) * 1) ((hGm.add_const 1).mul_const 1)
      fun w ↦ h4 _ _ (hGa w) h1a
    have i3 := hint (fun w ↦ 1 * (b w + 1)) ((hb.add_const 1).const_mul 1)
      fun w ↦ h4 _ _ h1a (hb2 w)
    have i4 := hint (fun _ ↦ (1 : ℝ) * 1) measurable_const fun _ ↦ h4 _ _ h1a h1a
    have i12 : Integrable (fun w ↦ S.indicator (fun w ↦ (G w + 1) * (b w + 1)) w -
        S.indicator (fun w ↦ (G w + 1) * 1) w) μ := i1.sub i2
    have i123 : Integrable (fun w ↦ S.indicator (fun w ↦ (G w + 1) * (b w + 1)) w -
        S.indicator (fun w ↦ (G w + 1) * 1) w - S.indicator (fun w ↦ 1 * (b w + 1)) w) μ :=
      i12.sub i3
    rw [← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ S
    · simp only [Set.indicator_of_mem hw]; ring
    · simp only [Set.indicator_of_notMem hw]; ring
  rw [combine G (fun w ↦ F (ContinuousPath.shift t w)) (hF.comp hshift) (fun w ↦ hFa _),
    combine G (fun w ↦ E (w t)) (hEm.comp hcoord) (fun w ↦ hEa _), h11, h01]

/-- Before the exit time of `U` the path is in `U`. -/
private theorem lltree2_mem_of_lt {U : Set (Vec d)} {t : ℝ≥0} {w : ContinuousPath (Vec d)}
    (h : (t : ℝ≥0∞) < ContinuousPath.exitTime U w) : w t ∈ U := by
  by_contra hw
  exact absurd (h.trans_le (ContinuousPath.exitTime_le_of_notMem U w t hw)) (lt_irrefl _)

/-- Before `T°`, `D_t = 3^{-n}(u(X_{t+τ_n}) − u(X_t))`. -/
private theorem lltree2_treeInc_of_lt [NeZero d] (M : ABKModel d) {m n : ℤ} (ξ : Vec d)
    (ω : ℤ → ShellField d) {t : ℝ} {w : ContinuousPath (Vec d)}
    (hw : ((t + diffusiveTime M n).toNNReal : ℝ≥0∞) <
      ContinuousPath.exitTime (cube 0 (m - 2)) w) :
    treeInc M m n ξ m ω t w = (3 : ℝ) ^ (-n) *
      (continuousSolution M m ξ ω (w (t + diffusiveTime M n).toNNReal) -
        continuousSolution M m ξ ω (w t.toNNReal)) := by
  have key : ∀ u : ℝ≥0, u ≤ (t + diffusiveTime M n).toNNReal → stoppedTime (cube 0 m) u w = u := by
    intro u hu
    have h1 : (u : ℝ≥0∞) ≤ ContinuousPath.exitTime (cube 0 m) w := by
      by_contra h
      have h2 := lltree2_exitTime_le_of_subset
        (gnsplit_cube_mono (d := d) (by omega : m - 2 ≤ m)) u (not_le.1 h).le
      exact absurd ((hw.trans_le' (ENNReal.coe_le_coe.2 hu)).trans_le h2) (lt_irrefl _)
    unfold stoppedTime
    rw [min_eq_left h1, ENNReal.toNNReal_coe]
  have ht : t.toNNReal ≤ (t + diffusiveTime M n).toNNReal :=
    Real.toNNReal_le_toNNReal (by linarith [(lltree2_diffusiveTime_pos M n).le])
  unfold treeInc pathIncrement
  rw [key _ le_rfl, key _ ht]
  ring

/-- `t_{j+1} = t_j + τ_n + α_j τ_{s_j}`. -/
theorem lltree2_treeTime_succ (M : ABKModel d) (n : ℤ) (s : Fin (r - 1) → ℤ)
    (α : Fin (r - 1) → ℝ) (j : Fin r) (h : j.val + 1 < r) :
    treeTime M n s α ⟨j.val + 1, h⟩ = treeTime M n s α j + diffusiveTime M n +
      α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩) := by
  have e : ∀ l : Fin (r - 1),
      (if l.val < j.val + 1 then α l * diffusiveTime M (s l) else 0) =
        (if l.val < j.val then α l * diffusiveTime M (s l) else 0) +
          if l = ⟨j.val, by omega⟩ then
            α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩) else 0 := by
    intro l
    by_cases hl : l = ⟨j.val, by omega⟩
    · subst hl
      simp
    · have : l.val ≠ j.val := fun e ↦ hl (Fin.ext e)
      have h1 : (l.val < j.val + 1) = (l.val < j.val) := propext (by omega)
      simp only [h1, hl, ite_false, add_zero]
  simp only [treeTime, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  ring

variable [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m n : ℤ}
  (ξ : Vec d)

/-- **The Markov splitting** (`13:55`): for `j < r`,
`f_j(x) = 𝔼^x_ω[1_{τ_n<T°} Φ_j(𝔹(x), D_0) (P_{α_j τ_{s_j}} f_{j+1})(X_{τ_n})]` on `V`. -/
theorem lltree2_treeF_split {Φ : Fin r → Mat d → ℝ → ℝ}
    (hΦm : ∀ j, Measurable (Function.uncurry (Φ j))) (hΦ : ∀ j B a, |Φ j B a| ≤ 1)
    (s : Fin (r - 1) → ℤ) {α : Fin (r - 1) → ℝ} (hα : ∀ l, 0 ≤ α l) (j : Fin r)
    (h : j.val + 1 < r) (ω : ℤ → ShellField d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) (m - 2)) :
    treeF M hd hγ m n ξ Φ s α j ω x =
      ∫ w, {w | ENNReal.ofReal (diffusiveTime M n) <
            ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
          (fun w ↦ Φ j (treeB M m n ω x) ((3 : ℝ) ^ (-n) *
              (continuousSolution M m ξ ω (w (diffusiveTime M n).toNNReal) -
                continuousSolution M m ξ ω x)) *
            Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
              (α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩)).toNNReal
              (treeF M hd hγ m n ξ Φ s α ⟨j.val + 1, h⟩ ω) (w (diffusiveTime M n).toNNReal)) w
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  set τ := diffusiveTime M n with hτ
  set σ := α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩) with hσ
  set j' : Fin r := ⟨j.val + 1, h⟩ with hj'
  set R := treeEnd M n s α - treeTime M n s α j' + τ with hR
  set V := cube (0 : Vec d) (m - 2) with hV
  have hVo : IsOpen V := (cube_isDomain (0 : Vec d) (m - 2)).1
  have hτ0 : 0 ≤ τ := (lltree2_diffusiveTime_pos M n).le
  have hσ0 : 0 ≤ σ := mul_nonneg (hα _) (lltree2_diffusiveTime_pos M _).le
  have hR0 : τ ≤ R := by
    have := (lltree2_treeTime_mem M n s hα j').2
    rw [hR]; linarith
  have htj : treeTime M n s α j' = treeTime M n s α j + τ + σ :=
    lltree2_treeTime_succ M n s α j h
  have hu : ∀ l ∈ Finset.Ici j', treeTime M n s α j' ≤ treeTime M n s α l := by
    intro l hl
    have hl' : j.val + 1 ≤ l.val := Fin.le_def.1 (Finset.mem_Ici.1 hl)
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hl') hτ0)
      (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1 (by simp only [hj'] at h1 ⊢; omega)
    · exact mul_nonneg (hα _) (lltree2_diffusiveTime_pos M _).le
    · exact le_rfl
  set F' : ContinuousPath (Vec d) → ℝ := fun w ↦
    {w | ENNReal.ofReal R < ContinuousPath.exitTime V w}.indicator
      (fun w ↦ ∏ l ∈ Finset.Ici j', Φ l
        (treeB M m n ω (w (treeTime M n s α l - treeTime M n s α j').toNNReal))
        (treeInc M m n ξ m ω (treeTime M n s α l - treeTime M n s α j') w)) w with hF'
  have hF'm : Measurable F' := by
    refine Measurable.indicator ?_ (Process.llmarkov_measurableSet_alive hVo R.toNNReal)
    refine Finset.measurable_prod _ fun l _ ↦ (hΦm l).comp
      (((lltree2_measurable_treeB M m n ω).comp
        (ContinuousPath.measurable_coordinateProcess _)).prodMk
        ((lltree2_measurable_treeInc M m n ξ m _).comp measurable_prodMk_left))
  have hF'1 : ∀ w, |F' w| ≤ 1 := fun w ↦ lltree2_abs_indicator_le_one _
    (fun w ↦ lltree2_abs_prod_le_one _ fun l ↦ hΦ _ _ _) w
  set K : ContinuousPath (Vec d) → ℝ := fun w ↦
    {w | (σ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w}.indicator
      (fun w ↦ F' (ContinuousPath.shift σ.toNNReal w)) w with hK
  have hKm : Measurable K :=
    (hF'm.comp (ContinuousPath.measurable_shift_fixed _)).indicator
      (Process.llmarkov_measurableSet_alive hVo _)
  have hK1 : ∀ w, |K w| ≤ 1 := fun w ↦ lltree2_abs_indicator_le_one _ (fun w ↦ hF'1 _) w
  -- the expectation of `K` is the killed operator applied to `f_{j+1}`
  have hKE : ∀ y : Vec d, ∫ w, K w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω y).toMeasure =
      Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω V σ.toNNReal
        (treeF M hd hγ m n ξ Φ s α j' ω) y := by
    intro y
    have h1 := lltree2_restart hd hγ ⟨M.nu, M.nu_pos⟩ m ω hVo y σ.toNNReal
      (G := fun _ ↦ 1) (F := F') measurable_const hF'm (fun _ ↦ by simp) hF'1
    simp only [one_mul] at h1
    refine h1.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
    by_cases hw : w ∈ {w : ContinuousPath (Vec d) |
        (σ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w}
    · simp only [Set.indicator_of_mem hw]
      unfold treeF
      rw [Set.indicator_of_mem (lltree2_mem_of_lt hw)]
    · simp only [Set.indicator_of_notMem hw]
  set Gm : ContinuousPath (Vec d) → ℝ := fun w ↦
    Φ j (treeB M m n ω x) ((3 : ℝ) ^ (-n) *
      (continuousSolution M m ξ ω (w τ.toNNReal) - continuousSolution M m ξ ω x)) with hGm
  have hu_meas := lltree2_measurable_solution_apply M m ξ ω
  have hGmm : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) τ.toNNReal] Gm := by
    have h1 : Measurable fun y : Vec d ↦ Φ j (treeB M m n ω x)
        ((3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω y - continuousSolution M m ξ ω x)) :=
      (hΦm j).comp (measurable_const.prodMk ((hu_meas.sub_const _).const_mul _))
    exact h1.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration _)
  have hsplit := lltree2_restart hd hγ ⟨M.nu, M.nu_pos⟩ m ω hVo x τ.toNNReal (G := Gm) (F := K)
    hGmm hKm (fun _ ↦ hΦ _ _ _) hK1
  simp only [hKE] at hsplit
  refine Eq.trans ?_ hsplit
  unfold treeF
  rw [Set.indicator_of_mem hx]
  refine integral_congr_ae ?_
  filter_upwards [lltree2_ae_start hd hγ ⟨M.nu, M.nu_pos⟩ m ω x] with w hw0
  have hE : treeEnd M n s α - treeTime M n s α j + τ = τ + σ + R := by
    rw [hR, htj]; ring
  rw [← hτ, hE]
  have hadd : (τ + σ + R).toNNReal = τ.toNNReal + (σ.toNNReal + R.toNNReal) := by
    rw [add_assoc, Real.toNNReal_add hτ0 (add_nonneg hσ0 (hτ0.trans hR0)),
      Real.toNNReal_add hσ0 (hτ0.trans hR0)]
  have hiff : ENNReal.ofReal (τ + σ + R) < ContinuousPath.exitTime V w ↔
      (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w ∧
        (σ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V (ContinuousPath.shift τ.toNNReal w) ∧
        (R.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V
          (ContinuousPath.shift σ.toNNReal (ContinuousPath.shift τ.toNNReal w)) := by
    change ((τ + σ + R).toNNReal : ℝ≥0∞) < _ ↔ _
    rw [hadd, ContinuousPath.coe_add_lt_exitTime_iff, ContinuousPath.coe_add_lt_exitTime_iff]
  by_cases hw : ENNReal.ofReal (τ + σ + R) < ContinuousPath.exitTime V w
  swap
  · rw [Set.indicator_of_notMem (show w ∉ {w | ENNReal.ofReal (τ + σ + R) <
      ContinuousPath.exitTime V w} from hw)]
    by_cases h1 : w ∈ {w : ContinuousPath (Vec d) |
        (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w}
    swap
    · rw [Set.indicator_of_notMem h1]
    rw [Set.indicator_of_mem h1]
    simp only [hK, hF']
    by_cases h2 : ContinuousPath.shift τ.toNNReal w ∈ {w : ContinuousPath (Vec d) |
        (σ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w}
    swap
    · rw [Set.indicator_of_notMem h2, mul_zero]
    rw [Set.indicator_of_mem h2, Set.indicator_of_notMem
      (show ContinuousPath.shift σ.toNNReal (ContinuousPath.shift τ.toNNReal w) ∉
        {w : ContinuousPath (Vec d) | ENNReal.ofReal R < ContinuousPath.exitTime V w} from
          fun h3 ↦ hw (hiff.2 ⟨h1, h2, h3⟩)), mul_zero]
  obtain ⟨h1, h2, h3⟩ := hiff.1 hw
  rw [Set.indicator_of_mem (show w ∈ {w | ENNReal.ofReal (τ + σ + R) <
      ContinuousPath.exitTime V w} from hw),
    Set.indicator_of_mem (show w ∈ {w : ContinuousPath (Vec d) |
      (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w} from h1)]
  simp only [hK, hF']
  rw [Set.indicator_of_mem (show ContinuousPath.shift τ.toNNReal w ∈
      {w : ContinuousPath (Vec d) | (σ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w} from h2),
    Set.indicator_of_mem (show ContinuousPath.shift σ.toNNReal
        (ContinuousPath.shift τ.toNNReal w) ∈
      {w : ContinuousPath (Vec d) | ENNReal.ofReal R < ContinuousPath.exitTime V w} from h3)]
  have hI : Finset.Ici j = insert j (Finset.Ici j') := by
    ext i
    simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, hj']
    omega
  have hjI : j ∉ Finset.Ici j' := by
    simp only [Finset.mem_Ici, Fin.le_def, hj']
    omega
  have hlt : ∀ u : ℝ, u ≤ τ + σ + R → (u.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w :=
    fun u hu' ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu') hw
  rw [hI, Finset.prod_insert hjI, sub_self, Real.toNNReal_zero, hw0]
  congr 1
  · have hτ1 : τ ≤ τ + σ + R := by linarith
    rw [lltree2_treeInc_of_lt M ξ ω (by rw [zero_add]; exact hlt τ hτ1), zero_add,
      Real.toNNReal_zero, hw0]
  · refine Finset.prod_congr rfl fun l hl ↦ ?_
    set u := treeTime M n s α l - treeTime M n s α j' with hudef
    have hu0 : 0 ≤ u := sub_nonneg.2 (hu l hl)
    have huR : u + τ ≤ R := by
      have := (lltree2_treeTime_mem M n s hα l).2
      rw [hR, hudef]; linarith
    have el : treeTime M n s α l - treeTime M n s α j = τ + σ + u := by
      rw [hudef, htj]; ring
    have hsh : ∀ v : ℝ, 0 ≤ v → ContinuousPath.shift σ.toNNReal
        (ContinuousPath.shift τ.toNNReal w) v.toNNReal = w (τ + σ + v).toNNReal := by
      intro v hv
      rw [ContinuousPath.shift_apply, ContinuousPath.shift_apply, add_assoc,
        Real.toNNReal_add hτ0 (add_nonneg hσ0 hv), Real.toNNReal_add hσ0 hv]
    rw [el, ← hsh u hu0]
    congr 1
    have hlt' : ((u + τ).toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V
        (ContinuousPath.shift σ.toNNReal (ContinuousPath.shift τ.toNNReal w)) :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal huR) h3
    rw [lltree2_treeInc_of_lt M ξ ω hlt', hsh _ (add_nonneg hu0 hτ0), hsh u hu0,
      lltree2_treeInc_of_lt M ξ ω (hlt _ (by linarith)),
      show τ + σ + u + diffusiveTime M n = τ + σ + (u + τ) by rw [← hτ]; ring]

/-- `f_r = φ_r`. -/
theorem lltree2_treeF_last (Φ : Fin r → Mat d → ℝ → ℝ) (s : Fin (r - 1) → ℤ)
    (α : Fin (r - 1) → ℝ) (j : Fin r) (h : j.val + 1 = r) (ω : ℤ → ShellField d) (x : Vec d) :
    treeF M hd hγ m n ξ Φ s α j ω x = treePhi M hd hγ m n ξ (Φ j) ω x := by
  have hI : Finset.Ici j = {j} := by
    ext i
    simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  have hend : treeEnd M n s α = treeTime M n s α j := by
    have e : ∀ l : Fin (r - 1), l.val < j.val := fun l ↦ by omega
    simp only [treeEnd, treeTime, e, ite_true]
    rw [show j.val = r - 1 by omega]
  unfold treeF treePhi
  by_cases hx : x ∈ cube (0 : Vec d) (m - 2)
  swap
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  refine integral_congr_ae ?_
  filter_upwards [lltree2_ae_start hd hγ ⟨M.nu, M.nu_pos⟩ m ω x] with w hw
  simp only [hend, sub_self, zero_add, hI, Finset.prod_singleton, Real.toNNReal_zero]
  by_cases hwS : w ∈ {w : ContinuousPath (Vec d) | ENNReal.ofReal (diffusiveTime M n) <
      ContinuousPath.exitTime (cube 0 (m - 2)) w}
  · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hw]
  · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS]

/-- `g_r = ψ_r` and `g_j = ψ_j · 𝖦_j g_{j+1}` vanish outside `V`. -/
theorem lltree2_treeG_eq_zero (hn : n ≤ m - 2) (Φ : Fin r → Mat d → ℝ → ℝ)
    (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) (j : Fin r) (ω : ℤ → ShellField d) {x : Vec d}
    (hx : x ∉ cube (0 : Vec d) (m - 2)) : treeG M m n ξ Φ s α j ω x = 0 := by
  have h : treePsi M m n ξ (Φ j) ω x = 0 := by
    refine Set.indicator_of_notMem (fun hx' ↦ hx ?_) _
    exact (gncells_cube_sub hn hx'.2) hx'.1
  rw [treeG]
  split_ifs
  · rw [h, zero_mul]
  · exact h

/-- **`e.tree.split`** (`13:56-58`): `|f_j − g_j| ≤ |φ_j − ψ_j| + e_j`. -/
theorem lltree2_abs_sub_le (hn : n ≤ m - 2) {Φ : Fin r → Mat d → ℝ → ℝ}
    (hΦm : ∀ j, Measurable (Function.uncurry (Φ j))) (hΦ : ∀ j B a, |Φ j B a| ≤ 1)
    (s : Fin (r - 1) → ℤ) {α : Fin (r - 1) → ℝ} (hα : ∀ l, 0 ≤ α l) (j : Fin r)
    (h : j.val + 1 < r) (ω : ℤ → ShellField d) (x : Vec d) :
    |treeF M hd hγ m n ξ Φ s α j ω x - treeG M m n ξ Φ s α j ω x| ≤
      |treePhi M hd hγ m n ξ (Φ j) ω x - treePsi M m n ξ (Φ j) ω x| +
        treeErr M hd hγ m n ξ Φ s α j h ω x := by
  by_cases hx : x ∈ cube (0 : Vec d) (m - 2)
  swap
  · rw [lltree2_treeG_eq_zero M ξ hn Φ s α j ω hx]
    simp only [treeF, treeErr, Set.indicator_of_notMem hx, sub_zero, abs_zero, add_zero,
      abs_nonneg]
  set A := treeAvg (treeVar (α ⟨j.val, by omega⟩) (s ⟨j.val, by omega⟩))
    (treeG M m n ξ Φ s α ⟨j.val + 1, h⟩ ω) x with hA
  have hA1 : |A| ≤ 1 :=
    lltree2_abs_treeAvg_le _ (fun y ↦ lltree2_abs_treeG_le M m n ξ hΦ s α _ ω y) x
  have hg : treeG M m n ξ Φ s α j ω x = treePsi M m n ξ (Φ j) ω x * A := by
    rw [treeG, dite_eq_left h]
  set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hμ
  have : IsProbabilityMeasure μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  set S : Set (ContinuousPath (Vec d)) := {w | ENNReal.ofReal (diffusiveTime M n) <
    ContinuousPath.exitTime (cube 0 (m - 2)) w} with hS
  have hSm : MeasurableSet S := Process.llmarkov_measurableSet_alive
    (cube_isDomain (0 : Vec d) (m - 2)).1 (diffusiveTime M n).toNNReal
  set Gm : ContinuousPath (Vec d) → ℝ := fun w ↦
    Φ j (treeB M m n ω x) ((3 : ℝ) ^ (-n) *
      (continuousSolution M m ξ ω (w (diffusiveTime M n).toNNReal) -
        continuousSolution M m ξ ω x)) with hGm
  set P : ContinuousPath (Vec d) → ℝ := fun w ↦
    Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
      (α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩)).toNNReal
      (treeF M hd hγ m n ξ Φ s α ⟨j.val + 1, h⟩ ω) (w (diffusiveTime M n).toNNReal) with hP
  have hGmm : Measurable Gm := by
    have h1 := lltree2_measurable_solution_apply M m ξ ω
    exact (hΦm j).comp (measurable_const.prodMk
      (((h1.comp (ContinuousPath.measurable_coordinateProcess _)).sub_const _).const_mul _))
  have hPm : Measurable P := by
    have hf : Measurable (treeF M hd hγ m n ξ Φ s α ⟨j.val + 1, h⟩ ω) := by
      unfold treeF
      refine Measurable.indicator ?_ (measurableSet_cube _ _)
      have hH : Measurable (Function.uncurry fun (y : Vec d) (w : ContinuousPath (Vec d)) ↦
          {w | ENNReal.ofReal (treeEnd M n s α - treeTime M n s α ⟨j.val + 1, h⟩ +
              diffusiveTime M n) < ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
            (fun w ↦ ∏ l ∈ Finset.Ici (⟨j.val + 1, h⟩ : Fin r),
              Φ l (treeB M m n ω (w (treeTime M n s α l -
                  treeTime M n s α ⟨j.val + 1, h⟩).toNNReal))
                (treeInc M m n ξ m ω (treeTime M n s α l -
                  treeTime M n s α ⟨j.val + 1, h⟩) w)) w) := by
        refine lltree2_measurable_alive _ _ (Finset.measurable_prod _ fun l _ ↦ (hΦm l).comp
          (((lltree2_measurable_treeB M m n ω).comp
            ((ContinuousPath.measurable_coordinateProcess _).comp measurable_snd)).prodMk
            ((lltree2_measurable_treeInc M m n ξ m _).comp
              (measurable_const.prodMk measurable_snd))))
      have : IsSFiniteKernel (⟨_, Process.llmarkov_measurable_kernel hd hγ ⟨M.nu, M.nu_pos⟩ m ω⟩ :
          Kernel (Vec d) (ContinuousPath (Vec d))) := by
        have : IsMarkovKernel (⟨_, Process.llmarkov_measurable_kernel hd hγ ⟨M.nu, M.nu_pos⟩ m ω⟩ :
            Kernel (Vec d) (ContinuousPath (Vec d))) :=
          ⟨fun y ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω y).2⟩
        infer_instance
      exact (hH.stronglyMeasurable.integral_kernel_prod_right'
        (κ := (⟨_, Process.llmarkov_measurable_kernel hd hγ ⟨M.nu, M.nu_pos⟩ m ω⟩ :
          Kernel (Vec d) (ContinuousPath (Vec d))))).measurable
    exact (Process.llmarkov_killedIntegral_measurable hd hγ _ m ω
      (cube_isDomain (0 : Vec d) (m - 2)).1 _ hf).comp
      (ContinuousPath.measurable_coordinateProcess _)
  have hGm1 : ∀ w, |Gm w| ≤ 1 := fun w ↦ hΦ _ _ _
  have hP1 : ∀ w, |P w| ≤ 1 := fun w ↦ by
    rw [← Real.norm_eq_abs]
    refine Process.llmarkov_killedIntegral_norm_le hd hγ _ m ω (fun y ↦ ?_) _ _
    exact lltree2_abs_treeF_le M hd hγ m n ξ hΦ s α _ ω y
  have hf : treeF M hd hγ m n ξ Φ s α j ω x = ∫ w, S.indicator (fun w ↦ Gm w * P w) w ∂μ :=
    lltree2_treeF_split M hd hγ ξ hΦm hΦ s hα j h ω hx
  have hφ : treePhi M hd hγ m n ξ (Φ j) ω x = ∫ w, S.indicator Gm w ∂μ := by
    unfold treePhi
    rw [Set.indicator_of_mem hx]
    refine integral_congr_ae ?_
    filter_upwards [lltree2_ae_start hd hγ ⟨M.nu, M.nu_pos⟩ m ω x] with w hw
    change S.indicator _ w = S.indicator Gm w
    by_cases hwS : w ∈ S
    · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, lltree2_treeInc_of_lt M ξ ω
        (show (((0 : ℝ) + diffusiveTime M n).toNNReal : ℝ≥0∞) < _ by rw [zero_add]; exact hwS),
        zero_add, Real.toNNReal_zero, hw]
    · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS]
  have hGi : Integrable (S.indicator Gm) μ :=
    (Integrable.of_bound hGmm.aestronglyMeasurable 1 (ae_of_all _ hGm1)).indicator hSm
  have hGPi : Integrable (S.indicator fun w ↦ Gm w * P w) μ :=
    (Integrable.of_bound (hGmm.mul hPm).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hGm1 w) (hP1 w) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1))).indicator hSm
  have hei : Integrable (S.indicator fun w ↦ |P w - A|) μ :=
    ((Integrable.of_bound hPm.aestronglyMeasurable 1 (ae_of_all _ hP1)).sub
      (integrable_const A)).abs.indicator hSm
  have he : treeErr M hd hγ m n ξ Φ s α j h ω x = ∫ w, S.indicator (fun w ↦ |P w - A|) w ∂μ := by
    unfold treeErr
    rw [Set.indicator_of_mem hx]
  have hid : treeF M hd hγ m n ξ Φ s α j ω x - treeG M m n ξ Φ s α j ω x =
      (∫ w, (S.indicator (fun w ↦ Gm w * P w) w - S.indicator Gm w * A) ∂μ) +
        (treePhi M hd hγ m n ξ (Φ j) ω x - treePsi M m n ξ (Φ j) ω x) * A := by
    rw [integral_sub hGPi (hGi.mul_const A), integral_mul_const, hf, hg, hφ]
    ring
  have hbound : |∫ w, (S.indicator (fun w ↦ Gm w * P w) w - S.indicator Gm w * A) ∂μ| ≤
      treeErr M hd hγ m n ξ Φ s α j h ω x := by
    rw [he, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hei (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ S
    · simp only [Set.indicator_of_mem hw]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hGm1 w) (abs_nonneg _)).trans_eq (one_mul _)
    · simp only [Set.indicator_of_notMem hw, zero_mul, sub_self, norm_zero, le_refl]
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm, abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hA1 (abs_nonneg _)).trans_eq (mul_one _)) hbound

omit [NeZero d] in
/-- **`e.tree.mean`** (`13:39-42`): if `f` vanishes outside `V` and has mean zero on each cell of
`𝒞_l(V)`, `l ≤ m − 2`, then `sup |𝖦 f| ≤ C 3^{l−s} sup |f|`. -/
theorem lltree2_abs_treeAvg_mean_le {a : ℝ} (ha : 0 < a) (s : ℤ) {l : ℤ} (hl : l ≤ m - 2)
    {f : Vec d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hfV : ∀ y ∉ cube (0 : Vec d) (m - 2), f y = 0)
    (h0 : ∀ z ∈ cellIndex d l (m - 2), ∫ y in cube (latticePt l z) l, f y = 0) (x : Vec d) :
    |treeAvg (treeVar a s) f x| ≤ B * (2 ^ d * d / Real.sqrt (2 * a)) * (3 : ℝ) ^ (l - s) := by
  have h9 : (0 : ℝ) < 9 ^ s := zpow_pos (by norm_num) _
  have hv : treeVar a s ≠ 0 := by
    rw [treeVar, Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have e : (cube (0 : Vec d) (m - 2)).indicator f = f := by
    funext y
    by_cases hy : y ∈ cube (0 : Vec d) (m - 2)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hfV y hy]
  have hsq : Real.sqrt (treeVar a s) = Real.sqrt (2 * a) * 3 ^ s := by
    rw [treeVar, Real.coe_toNNReal _ (by positivity), Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (9 : ℝ) ^ s = ((3 : ℝ) ^ s) ^ 2 by
      rw [← zpow_natCast ((3 : ℝ) ^ s) 2, ← zpow_mul, mul_comm, zpow_mul]; norm_num,
      Real.sqrt_sq (zpow_pos (by norm_num) _).le]
  have h := Decay.lldec3_gaussian_cells x hv hl hf hB h0
  rw [e, hsq] at h
  refine h.trans_eq ?_
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  field_simp

end

end LagrangianIntermittency.Tree
