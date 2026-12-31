module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Tree.Induction.Smooth
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Process.Markov.KilledReal
import LagrangianIntermittency.Tree.Reduction.Measurable
import LagrangianIntermittency.Tree.Reduction.Split
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! # Lemma 16.2, Step 4: the six terms of one increment

`sections/13-tree.tex:63-69`. `lltree3_dev A B x = 𝔼^x_ω[1_{τ_n < T°} |(P_t A)(X_{τ_n}) − 𝖦
B(x)|]` is the error `e_j` of `e.tree.split` for `A = f_{j+1}`, `B = g_{j+1}`, `t = α_j τ_{s_j}`. With `ḡ` the
box average of `[B]_{s−K}` over cubes of side `3^{s−2K}`, it is split into the six terms of the paper
(`lltree3_dev_le`). All of them but the fourth, `lltree3_dev ḡ ḡ`, and the second, `P_t([B]_n − [B]_{s−K})`,
are bounded in `lltree3_lintegral_dev_le` by the subinvariance of the killed semigroup, the `L¹` contraction
of `𝖦` and `e.tree.mean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ} (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)

/-- `(ω, x) ↦ P^{□_k}_t F(ω, ·)(x)` is Borel for Borel `F`. -/
theorem lltree3_measurable_killed (m k : ℤ) (t : ℝ≥0)
    {F : (ℤ → ShellField d) × Vec d → ℝ} (hF : Measurable F) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 (cube 0 k) t
        (fun y ↦ F (p.1, y)) p.2 := by
  have h : Measurable (Function.uncurry fun (p : (ℤ → ShellField d) × Vec d)
      (w : ContinuousPath (Vec d)) ↦ F (p.1, w t)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((ContinuousPath.measurable_coordinateProcess t).comp measurable_snd))
  have h' := lltree2_measurable_alive k t h
  rw [ENNReal.ofReal_coe_nnreal] at h'
  exact lltree2_measurable_integral_law hd hγ ⟨M.nu, M.nu_pos⟩ m h'

/-- Subinvariance for one regular sample, averaged over `V = □_k`. -/
private theorem lltree3_lintegral_killed_fiber (m k : ℤ) (t : ℝ≥0) {ω : ℤ → ShellField d}
    (hω : ω ∈ OmegaReg d γ) {f : Vec d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    ∫⁻ x, ENNReal.ofReal |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) t f x|
        ∂(volume[|cube (0 : Vec d) k]) ≤
      ∫⁻ x, ENNReal.ofReal |f x| ∂(volume[|cube (0 : Vec d) k]) := by
  have hQ : cube (0 : Vec d) k = openCube 0 ((3 : ℝ) ^ k) :=
    IntermittentField.ivcell_cube_eq_openCube 0 k
  have h : ∫ x in cube (0 : Vec d) k,
        ‖Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) t f x‖ ≤
      ∫ x in cube (0 : Vec d) k, ‖f x‖ := by
    have h := Process.llmarkov_killedIntegral_norm_subinvariance hd hγ m ω M 0
      (zpow_pos (by norm_num : (0 : ℝ) < 3) k) hω t hf (C := C) (fun y ↦ by simpa using hC y)
    rwa [← hQ] at h
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) k)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  have hint (g : Vec d → ℝ) (hg : Measurable g) (hgC : ∀ x, ‖g x‖ ≤ C) :
      ∫⁻ x in cube (0 : Vec d) k, ENNReal.ofReal |g x| =
        ENNReal.ofReal (∫ x in cube (0 : Vec d) k, ‖g x‖) :=
    (ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hPm : Measurable (Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) t f) :=
    Process.llmarkov_killedIntegral_measurable hd hγ _ m ω (cube_isDomain (0 : Vec d) k).1 t hf
  have hPb (x : Vec d) :
      ‖Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 k) t f x‖ ≤ C :=
    Process.llmarkov_killedIntegral_norm_le hd hγ _ m ω (fun y ↦ by simpa using hC y) t x
  rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]
  refine mul_le_mul_right ?_ _
  rw [hint _ hPm hPb, hint f hf fun x ↦ by simpa using hC x]
  exact ENNReal.ofReal_le_ofReal h

/-- The **subinvariance** of the killed semigroup in `L¹(ℙ ⊗ dx|_V)`. -/
theorem lltree3_lintegral_killed_le {cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (m : ℤ) (t : ℝ≥0) {F : (ℤ → ShellField d) × Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) :
    ∫⁻ p, ENNReal.ofReal |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 (cube 0 (m - 2)) t
        (fun y ↦ F (p.1, y)) p.2| ∂treeStart M m ≤
      ∫⁻ p, ENNReal.ofReal |F p| ∂treeStart M m := by
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    have h := IntermittentField.ivbridge_regEvent_properties M hM hc
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  have hK : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
      |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 (cube 0 (m - 2)) t
        (fun y ↦ F (p.1, y)) p.2| :=
    (lltree3_measurable_killed M hd hγ m (m - 2) t hF).abs.ennreal_ofReal
  have hF' : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal |F p| :=
    hF.abs.ennreal_ofReal
  unfold treeStart
  rw [lintegral_prod _ hK.aemeasurable, lintegral_prod _ hF'.aemeasurable]
  exact lintegral_mono_ae (hΩ.mono fun ω hω ↦ lltree3_lintegral_killed_fiber M hd hγ m (m - 2) t
    hω (hF.comp measurable_prodMk_left) fun y ↦ hC (ω, y))

/-- `𝔼^x_ω[1_{τ_n < T°} |(P_t A)(X_{τ_n}) − 𝖦 B(x)|]` with `t = a τ_s` and the Gaussian average
`𝖦` of variance `2 a 9^s`: the error `e_j` of `e.tree.split` for `A = f_{j+1}`, `B = g_{j+1}`. -/
@[expose] def lltree3_dev (m n s : ℤ) (a : ℝ) (ω : ℤ → ShellField d) (A B : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  ∫ w, {w | ENNReal.ofReal (diffusiveTime M n) <
        ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
      (fun w ↦ |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
            (a * diffusiveTime M s).toNNReal A (w (diffusiveTime M n).toNNReal) -
          treeAvg (treeVar a s) B x|) w
    ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure

/-- `𝖦 f(x)` is Borel in `(a, x)` when `f = F(a, ·)` with `F` Borel. -/
private theorem lltree3_measurable_treeAvg {α : Type*} [MeasurableSpace α] (v : ℝ≥0)
    {F : α × Vec d → ℝ} (hF : Measurable F) :
    Measurable fun p : α × Vec d ↦ treeAvg v (fun y ↦ F (p.1, y)) p.2 := by
  have h : Measurable fun q : (α × Vec d) × Vec d ↦ F (q.1.1, q.1.2 + q.2) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  simp only [lltree2_treeAvg_eq]
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)).measurable

/-- `(ω, x) ↦ lltree3_dev` is Borel for Borel `A`, `B`. -/
theorem lltree3_measurable_dev (m n s : ℤ) (a : ℝ) {A B : (ℤ → ShellField d) × Vec d → ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      lltree3_dev M hd hγ m n s a p.1 (fun y ↦ A (p.1, y)) (fun y ↦ B (p.1, y)) p.2 := by
  have hK := lltree3_measurable_killed M hd hγ m (m - 2) (a * diffusiveTime M s).toNNReal hA
  have hG := lltree3_measurable_treeAvg (treeVar a s) hB
  have hw : Measurable fun q : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) ↦
      q.2 (diffusiveTime M n).toNNReal :=
    (ContinuousPath.measurable_coordinateProcess _).comp measurable_snd
  exact lltree2_measurable_integral_law hd hγ ⟨M.nu, M.nu_pos⟩ m
    (lltree2_measurable_alive (m - 2) (diffusiveTime M n)
      ((hK.comp ((measurable_fst.comp measurable_fst).prodMk hw)).sub
        (hG.comp measurable_fst)).abs)

/-- `P_t(f − g) = P_t f − P_t g` for bounded Borel `f`, `g`. -/
private theorem lltree3_killed_sub (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (t : ℝ≥0) {f g : Vec d → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hfC : ∀ y, |f y| ≤ C) (hgD : ∀ y, |g y| ≤ D) (x : Vec d) :
    Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω U t (fun y ↦ f y - g y) x =
      Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω U t f x -
        Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω U t g x := by
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  have hint (h : Vec d → ℝ) (hh : Measurable h) (E : ℝ) (hE : ∀ y, |h y| ≤ E) :
      Integrable ({w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        fun w ↦ h (w t)) (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
    refine (Integrable.of_bound (μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure)
      (hh.comp (ContinuousPath.measurable_coordinateProcess t)).aestronglyMeasurable E
      (ae_of_all _ fun w ↦ by simpa using hE _)).indicator
      (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU))
  simp only [Process.killedIntegral]
  rw [← integral_sub (hint f hf C hfC) (hint g hg D hgD)]
  exact integral_congr_ae (ae_of_all _ fun w ↦
    congrFun (Set.indicator_sub' _ (fun w ↦ f (w t)) fun w ↦ g (w t)) w)

/-- **The six terms** of Step 4 (`13:63-66`), pointwise in the shells and the point. -/
theorem lltree3_dev_le (m n s : ℤ) (a : ℝ) (ω : ℤ → ShellField d) {A B C D : Vec d → ℝ}
    (hA : Measurable A) (hC : Measurable C) (hD : Measurable D)
    (hA1 : ∀ y, |A y| ≤ 1) (hC1 : ∀ y, |C y| ≤ 1)
    (hD1 : ∀ y, |D y| ≤ 1) (E : Vec d → ℝ) (hE : Measurable E) (hE1 : ∀ y, |E y| ≤ 1)
    (x : Vec d) :
    let P := fun (t : ℝ≥0) (f : Vec d → ℝ) ↦
      Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2)) t f
    let τ := (diffusiveTime M n).toNNReal
    let t := (a * diffusiveTime M s).toNNReal
    let G := treeAvg (d := d) (treeVar a s)
    lltree3_dev M hd hγ m n s a ω A B x ≤
      P τ (fun y ↦ |P t (fun z ↦ A z - C z) y|) x +
      P τ (fun y ↦ |P t (fun z ↦ C z - D z) y|) x +
      P τ (fun y ↦ |P t (fun z ↦ D z - E z) y|) x +
      lltree3_dev M hd hγ m n s a ω E E x +
      |G E x - G D x| + |G D x - G B x| := by
  intro P τ t G
  have hU : IsOpen (cube (0 : Vec d) (m - 2)) := (cube_isDomain (0 : Vec d) (m - 2)).1
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hμ
  set S : Set (ContinuousPath (Vec d)) := {w | ENNReal.ofReal (diffusiveTime M n) <
    ContinuousPath.exitTime (cube 0 (m - 2)) w} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime _ hU)
  have hPm (f : Vec d → ℝ) (hf : Measurable f) : Measurable (P t f) :=
    Process.llmarkov_killedIntegral_measurable hd hγ _ m ω hU t hf
  have hPb (f : Vec d → ℝ) (c : ℝ) (hf : ∀ y, |f y| ≤ c) (y : Vec d) : |P t f y| ≤ c :=
    Process.llmarkov_killedIntegral_norm_le hd hγ _ m ω (fun y ↦ by simpa using hf y) t y
  have h2 (f g : Vec d → ℝ) (hf : ∀ y, |f y| ≤ 1) (hg : ∀ y, |g y| ≤ 1) (y : Vec d) :
      |f y - g y| ≤ 2 := (abs_sub _ _).trans (by linarith [hf y, hg y])
  have hint (f : ContinuousPath (Vec d) → ℝ) (hf : Measurable f) (c : ℝ) (hc : ∀ w, |f w| ≤ c) :
      Integrable (S.indicator f) μ :=
    (Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ fun w ↦ by simpa using hc w)
      ).indicator hSm
  -- the three terms under the semigroup
  have hterm (f : Vec d → ℝ) (hf : Measurable f) (hfb : ∀ y, |f y| ≤ 2) :
      Integrable (S.indicator fun w ↦ |P t f (w τ)|) μ :=
    hint _ ((hPm f hf).comp (ContinuousPath.measurable_coordinateProcess τ)).abs 2
      fun w ↦ by rw [abs_abs]; exact hPb f 2 hfb _
  have i1 := hterm (fun z ↦ A z - C z) (hA.sub hC) (h2 A C hA1 hC1)
  have i2 := hterm (fun z ↦ C z - D z) (hC.sub hD) (h2 C D hC1 hD1)
  have i3 := hterm (fun z ↦ D z - E z) (hD.sub hE) (h2 D E hD1 hE1)
  have i4 : Integrable (S.indicator fun w ↦ |P t E (w τ) - G E x|) μ :=
    hint _ (((hPm E hE).comp (ContinuousPath.measurable_coordinateProcess τ)).sub_const _).abs
      (1 + |G E x|) fun w ↦ by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hPb E 1 hE1 _) le_rfl)
  set c : ℝ := |G E x - G D x| + |G D x - G B x| with hc
  have hc0 : 0 ≤ c := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hpt (w : ContinuousPath (Vec d)) :
      S.indicator (fun w ↦ |P t A (w τ) - G B x|) w ≤
        S.indicator (fun w ↦ |P t (fun z ↦ A z - C z) (w τ)|) w +
          S.indicator (fun w ↦ |P t (fun z ↦ C z - D z) (w τ)|) w +
          S.indicator (fun w ↦ |P t (fun z ↦ D z - E z) (w τ)|) w +
          S.indicator (fun w ↦ |P t E (w τ) - G E x|) w + c := by
    by_cases hw : w ∈ S
    · simp only [Set.indicator_of_mem hw]
      have e (f g : Vec d → ℝ) (hf : Measurable f) (hg : Measurable g) (hfb : ∀ y, |f y| ≤ 1)
          (hgb : ∀ y, |g y| ≤ 1) (y : Vec d) :
          P t (fun z ↦ f z - g z) y = P t f y - P t g y :=
        lltree3_killed_sub M hd hγ m ω hU t hf hg hfb hgb y
      rw [e A C hA hC hA1 hC1, e C D hC hD hC1 hD1, e D E hD hE hD1 hE1, hc]
      have habc (u v z q r s' : ℝ) : |u - q| ≤
          |u - v| + |v - z| + |z - r| + |r - s'| + (|s' - z| + 0) + (|s' - q| + 0) →
          True := fun _ ↦ trivial
      have key : P t A (w τ) - G B x =
          (P t A (w τ) - P t C (w τ)) + (P t C (w τ) - P t D (w τ)) +
            (P t D (w τ) - P t E (w τ)) + (P t E (w τ) - G E x) + (G E x - G D x) +
            (G D x - G B x) := by ring
      rw [key]
      refine (abs_add_le _ _).trans ?_
      rw [← add_assoc]
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    · simp only [Set.indicator_of_notMem hw, add_zero, zero_add]
      exact hc0
  have i12 : Integrable (fun w ↦ S.indicator (fun w ↦ |P t (fun z ↦ A z - C z) (w τ)|) w +
      S.indicator (fun w ↦ |P t (fun z ↦ C z - D z) (w τ)|) w) μ := i1.add i2
  have i123 : Integrable (fun w ↦ S.indicator (fun w ↦ |P t (fun z ↦ A z - C z) (w τ)|) w +
      S.indicator (fun w ↦ |P t (fun z ↦ C z - D z) (w τ)|) w +
      S.indicator (fun w ↦ |P t (fun z ↦ D z - E z) (w τ)|) w) μ := i12.add i3
  have i1234 : Integrable (fun w ↦ S.indicator (fun w ↦ |P t (fun z ↦ A z - C z) (w τ)|) w +
      S.indicator (fun w ↦ |P t (fun z ↦ C z - D z) (w τ)|) w +
      S.indicator (fun w ↦ |P t (fun z ↦ D z - E z) (w τ)|) w +
      S.indicator (fun w ↦ |P t E (w τ) - G E x|) w) μ := i123.add i4
  have hmono := integral_mono_of_nonneg (μ := μ)
    (f := S.indicator fun w ↦ |P t A (w τ) - G B x|)
    (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) w)
    (i1234.add (integrable_const c)) (ae_of_all _ hpt)
  rw [integral_add' i1234 (integrable_const c), integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2, integral_const, probReal_univ, one_smul, hc, ← add_assoc] at hmono
  exact hmono

/-- A translation-invariant bound for the Gaussian average: `∫ 𝖦|f| dx ≤ ∫ |f| dx`. -/
private theorem lltree3_lintegral_treeAvg_le (v : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f)
    (U : Set (Vec d)) :
    ∫⁻ x in U, ENNReal.ofReal |treeAvg v f x| ≤ ∫⁻ x, ENNReal.ofReal |f x| := by
  set γd : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v with hγd
  have hm : Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal |f (q.1 + q.2)| :=
    (hf.comp (measurable_fst.add measurable_snd)).abs.ennreal_ofReal
  have hpt (x : Vec d) : ENNReal.ofReal |treeAvg v f x| ≤
      ∫⁻ y, ENNReal.ofReal |f (x + y)| ∂γd := by
    rw [lltree2_treeAvg_eq, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono hpt).trans_eq ?_)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have e (y : Vec d) : ∫⁻ x, ENNReal.ofReal |f (x + y)| = ∫⁻ x, ENNReal.ofReal |f x| :=
    lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal |f x|) y
  rw [lintegral_congr e, lintegral_const, measure_univ, mul_one]

/-- The average over `V` of a function of `x` whose integral is at most `c |V|` is at most `c`. -/
private theorem lltree3_lintegral_cond_le (k : ℤ) {f : Vec d → ℝ≥0∞} {c : ℝ}
    (h : ∫⁻ x in cube (0 : Vec d) k, f x ≤ ENNReal.ofReal (c * ((3 : ℝ) ^ k) ^ d)) :
    ∫⁻ x, f x ∂(volume[|cube (0 : Vec d) k]) ≤ ENNReal.ofReal c := by
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := pow_pos (zpow_pos (by norm_num) _) _
  have hv : volume (cube (0 : Vec d) k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← ofReal_measureReal (volume_cube_lt_top _ _).ne]
    exact congrArg _ (TwoLevel.chain_volume_cube _ _)
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, hv,
    ← ENNReal.ofReal_inv_of_pos h3]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_pos.2 h3).le]
  congr 1
  field_simp

/-- **One increment of Step 4** (`13:63-66`), all the terms but the second and the fourth being
bounded: for Borel `A = f_{j+1}` and `B = g_{j+1}` with values in `[-1,1]`, `B` vanishing outside
`V = □_{m-2}`, `0 ≤ K` and `s ≤ m − 2`. -/
theorem lltree3_lintegral_dev_le {cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    {m n s K : ℤ} {a : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hsm : s ≤ m - 2)
    {A B : (ℤ → ShellField d) × Vec d → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA1 : ∀ p, |A p| ≤ 1) (hB1 : ∀ p, |B p| ≤ 1)
    (hB0 : ∀ ω x, x ∉ cube (0 : Vec d) (m - 2) → B (ω, x) = 0) :
    let g := fun (l : ℤ) (p : (ℤ → ShellField d) × Vec d) ↦
      lltree3_cellMean l (m - 2) (fun y ↦ B (p.1, y)) p.2
    let h := fun p : (ℤ → ShellField d) × Vec d ↦
      lltree3_boxAvg (s - 2 * K) (fun y ↦ g (s - K) (p.1, y)) p.2
    ∫⁻ p, ENNReal.ofReal (lltree3_dev M hd hγ m n s a p.1 (fun y ↦ A (p.1, y))
        (fun y ↦ B (p.1, y)) p.2) ∂treeStart M m ≤
      (∫⁻ p, ENNReal.ofReal |A p - B p| ∂treeStart M m) +
      (∫⁻ p, ENNReal.ofReal |B p - g n p| ∂treeStart M m) +
      (∫⁻ p, ENNReal.ofReal |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1
        (cube 0 (m - 2)) (a * diffusiveTime M s).toNNReal (fun y ↦ g n (p.1, y) - g (s - K) (p.1, y))
          p.2| ∂treeStart M m) +
      (∫⁻ p, ENNReal.ofReal (lltree3_dev M hd hγ m n s a p.1 (fun y ↦ h (p.1, y))
        (fun y ↦ h (p.1, y)) p.2) ∂treeStart M m) +
      ENNReal.ofReal ((4 * d + 2 * (2 ^ d * d / Real.sqrt (2 * a))) * (3 : ℝ) ^ (-K)) := by
  intro g h
  have hl : s - K ≤ m - 2 := by omega
  have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  have hgm (l : ℤ) : Measurable (g l) := lltree3_measurable_cellMean l (m - 2) hB
  have hg1 (l : ℤ) (p : (ℤ → ShellField d) × Vec d) : |g l p| ≤ 1 :=
    lltree3_abs_cellMean_le l (m - 2) zero_le_one (fun y ↦ hB1 _) _
  have hhm : Measurable h := lltree3_measurable_boxAvg (s - 2 * K) (hgm (s - K))
  have hh1 (p : (ℤ → ShellField d) × Vec d) : |h p| ≤ 1 :=
    lltree3_abs_boxAvg_le _ (fun y ↦ hg1 _ _) _
  set τ := (diffusiveTime M n).toNNReal with hτ
  set t := (a * diffusiveTime M s).toNNReal with ht
  set v := treeVar a s with hv
  -- the three terms under the semigroup
  have hterm (F : (ℤ → ShellField d) × Vec d → ℝ) (hF : Measurable F) (hFb : ∀ p, |F p| ≤ 2) :
      let Q := fun p : (ℤ → ShellField d) × Vec d ↦ Process.killedIntegral hd hγ
        ⟨M.nu, M.nu_pos⟩ m p.1 (cube 0 (m - 2)) t (fun y ↦ F (p.1, y)) p.2
      Measurable (fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
        (Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 (cube 0 (m - 2)) τ
          (fun y ↦ |Q (p.1, y)|) p.2)) ∧
      ∫⁻ p, ENNReal.ofReal (Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m p.1
          (cube 0 (m - 2)) τ (fun y ↦ |Q (p.1, y)|) p.2) ∂(treeStart M m) ≤
        ∫⁻ p, ENNReal.ofReal |Q p| ∂(treeStart M m) ∧
      ∫⁻ p, ENNReal.ofReal |Q p| ∂(treeStart M m) ≤ ∫⁻ p, ENNReal.ofReal |F p| ∂(treeStart M m) := by
    intro Q
    have hQm : Measurable Q := lltree3_measurable_killed M hd hγ m (m - 2) t hF
    have hQb (p : (ℤ → ShellField d) × Vec d) : |Q p| ≤ 2 :=
      Process.llmarkov_killedIntegral_norm_le hd hγ _ m p.1
        (fun y ↦ by simpa using hFb (p.1, y)) t p.2
    refine ⟨(lltree3_measurable_killed M hd hγ m (m - 2) τ hQm.abs).ennreal_ofReal, ?_,
      lltree3_lintegral_killed_le M hd hγ hM hc m t hF hFb⟩
    refine (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      ((lltree3_lintegral_killed_le M hd hγ hM hc m τ hQm.abs (C := 2)
        fun p ↦ by rw [abs_abs]; exact hQb p).trans_eq ?_)
    simp only [abs_abs]
  have h2 (F G : (ℤ → ShellField d) × Vec d → ℝ) (hF : ∀ p, |F p| ≤ 1) (hG : ∀ p, |G p| ≤ 1)
      (p : (ℤ → ShellField d) × Vec d) : |F p - G p| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hF p, hG p])
  obtain ⟨m1, b1, c1⟩ := hterm (fun p ↦ A p - g n p) (hA.sub (hgm n)) (h2 A (g n) hA1 (hg1 n))
  obtain ⟨m2, b2, -⟩ := hterm (fun p ↦ g n p - g (s - K) p) ((hgm n).sub (hgm (s - K)))
    (h2 (g n) (g (s - K)) (hg1 n) (hg1 (s - K)))
  obtain ⟨m3, b3, c3⟩ := hterm (fun p ↦ g (s - K) p - h p) ((hgm (s - K)).sub hhm)
    (h2 (g (s - K)) h (hg1 (s - K)) hh1)
  -- the first term
  have T1 : ∫⁻ p, ENNReal.ofReal |A p - g n p| ∂(treeStart M m) ≤
      (∫⁻ p, ENNReal.ofReal |A p - B p| ∂(treeStart M m)) + ∫⁻ p, ENNReal.ofReal |B p - g n p| ∂(treeStart M m) := by
    have hAB : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal |A p - B p| :=
      (hA.sub hB).abs.ennreal_ofReal
    rw [← lintegral_add_left hAB]
    refine lintegral_mono fun p ↦ ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  -- the third and the fifth terms
  have h3K : (3 : ℝ) ^ (s - 2 * K) / (3 : ℝ) ^ (s - K) = (3 : ℝ) ^ (-K) := by
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hbox (ω : ℤ → ShellField d) :
      ∫⁻ x, ENNReal.ofReal |g (s - K) (ω, x) - h (ω, x)| ≤
        ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K) * ((3 : ℝ) ^ (m - 2)) ^ d) := by
    have e := lltree3_lintegral_boxAvg_sub_le (d := d) (j := s - 2 * K) (l := s - K) (k := m - 2)
      hl (f := fun y ↦ B (ω, y)) (B := 1) zero_le_one (fun y ↦ hB1 _)
    refine (lintegral_congr fun x ↦ by rw [abs_sub_comm]).trans_le (e.trans_eq ?_)
    rw [← h3K]
    ring_nf
  have c1' : ∫⁻ p, ENNReal.ofReal |g (s - K) p - h p| ∂(treeStart M m) ≤
      ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K)) := by
    have hm : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
        ENNReal.ofReal |g (s - K) p - h p| := ((hgm (s - K)).sub hhm).abs.ennreal_ofReal
    rw [treeStart, lintegral_prod _ hm.aemeasurable]
    refine (lintegral_mono fun ω ↦ lltree3_lintegral_cond_le (m - 2)
      ((setLIntegral_le_lintegral _ _).trans (hbox ω))).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hG5m : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      ENNReal.ofReal |treeAvg v (fun y ↦ h (p.1, y)) p.2 -
        treeAvg v (fun y ↦ g (s - K) (p.1, y)) p.2| :=
    ((lltree3_measurable_treeAvg v hhm).sub
      (lltree3_measurable_treeAvg v (hgm (s - K)))).abs.ennreal_ofReal
  have T5 : ∫⁻ p, ENNReal.ofReal |treeAvg v (fun y ↦ h (p.1, y)) p.2 -
      treeAvg v (fun y ↦ g (s - K) (p.1, y)) p.2| ∂(treeStart M m) ≤
        ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K)) := by
    rw [treeStart, lintegral_prod _ hG5m.aemeasurable]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K))) fun ω ↦
      lltree3_lintegral_cond_le (m - 2) ?_).trans_eq ?_
    swap
    · rw [lintegral_const, measure_univ, mul_one]
    have hf : Measurable fun y ↦ h (ω, y) - g (s - K) (ω, y) :=
      (hhm.sub (hgm (s - K))).comp measurable_prodMk_left
    have e (x : Vec d) : treeAvg v (fun y ↦ h (ω, y)) x - treeAvg v (fun y ↦ g (s - K) (ω, y)) x =
        treeAvg v (fun y ↦ h (ω, y) - g (s - K) (ω, y)) x := by
      have hint (f : Vec d → ℝ) (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
          Integrable f (Measure.pi fun i ↦ gaussianReal (x i) v) :=
        Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by simpa using hf1 y)
      exact (integral_sub (hint _ (hhm.comp measurable_prodMk_left) fun y ↦ hh1 _)
        (hint _ ((hgm (s - K)).comp measurable_prodMk_left) fun y ↦ hg1 _ _)).symm
    simp only [e]
    refine (lltree3_lintegral_treeAvg_le v hf _).trans ?_
    exact (lintegral_congr fun x ↦ by rw [abs_sub_comm]).trans_le (hbox ω)
  -- the sixth term
  have T6 (p : (ℤ → ShellField d) × Vec d) :
      |treeAvg v (fun y ↦ g (s - K) (p.1, y)) p.2 - treeAvg v (fun y ↦ B (p.1, y)) p.2| ≤
        2 * (2 ^ d * d / Real.sqrt (2 * a)) * (3 : ℝ) ^ (-K) := by
    have hgω : Measurable fun y ↦ g (s - K) (p.1, y) := (hgm (s - K)).comp measurable_prodMk_left
    have hBω : Measurable fun y ↦ B (p.1, y) := hB.comp measurable_prodMk_left
    have hmean := lltree2_abs_treeAvg_mean_le (d := d) (m := m) ha s hl
      (f := fun y ↦ g (s - K) (p.1, y) - B (p.1, y)) (hgω.sub hBω) (B := 2)
      (fun y ↦ h2 (g (s - K)) B (hg1 (s - K)) hB1 (p.1, y))
      (fun y hy ↦ by
        change lltree3_cellMean (s - K) (m - 2) (fun y ↦ B (p.1, y)) y - B (p.1, y) = 0
        rw [lltree3_cellMean_eq_zero hl _ hy, hB0 _ _ hy, sub_zero])
      (fun z hz ↦ by
        have hint (f : Vec d → ℝ) (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
            IntegrableOn f (cube (latticePt (s - K) z) (s - K)) :=
          IntegrableOn.of_bound (volume_cube_lt_top _ _) hf.aestronglyMeasurable 1
            (ae_of_all _ fun y ↦ by simpa using hf1 y)
        rw [integral_sub (hint _ hgω fun y ↦ hg1 _ _) (hint _ hBω fun y ↦ hB1 _)]
        exact sub_eq_zero.2 (lltree3_setIntegral_cellMean hz fun y ↦ B (p.1, y))) p.2
    have e : treeAvg v (fun y ↦ g (s - K) (p.1, y) - B (p.1, y)) p.2 =
        treeAvg v (fun y ↦ g (s - K) (p.1, y)) p.2 - treeAvg v (fun y ↦ B (p.1, y)) p.2 := by
      have hint (f : Vec d → ℝ) (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
          Integrable f (Measure.pi fun i ↦ gaussianReal (p.2 i) v) :=
        Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by simpa using hf1 y)
      exact integral_sub (hint _ hgω fun y ↦ hg1 _ _) (hint _ hBω fun y ↦ hB1 _)
    rw [← e]
    refine hmean.trans_eq ?_
    rw [show s - K - s = -K by omega]
  -- the sum
  have hpt (p : (ℤ → ShellField d) × Vec d) :=
    lltree3_dev_le M hd hγ m n s a p.1 (A := fun y ↦ A (p.1, y)) (B := fun y ↦ B (p.1, y))
      (C := fun y ↦ g n (p.1, y)) (D := fun y ↦ g (s - K) (p.1, y))
      (hA.comp measurable_prodMk_left)
      ((hgm n).comp measurable_prodMk_left) ((hgm (s - K)).comp measurable_prodMk_left)
      (fun y ↦ hA1 _) (fun y ↦ hg1 _ _) (fun y ↦ hg1 _ _)
      (fun y ↦ h (p.1, y)) (hhm.comp measurable_prodMk_left) (fun y ↦ hh1 _) p.2
  have m4 : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
      (lltree3_dev M hd hγ m n s a p.1 (fun y ↦ h (p.1, y)) (fun y ↦ h (p.1, y)) p.2) :=
    (lltree3_measurable_dev M hd hγ m n s a hhm hhm).ennreal_ofReal
  set c6 : ℝ := 2 * (2 ^ d * d / Real.sqrt (2 * a)) * (3 : ℝ) ^ (-K) with hc6
  have hc60 : 0 ≤ c6 := by positivity
  have hsum := lintegral_mono (μ := treeStart M m) fun p ↦
    (ENNReal.ofReal_le_ofReal ((hpt p).trans (add_le_add le_rfl (T6 p)))).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add
        (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add
          ENNReal.ofReal_add_le le_rfl)) le_rfl)) le_rfl)) le_rfl))
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hG5m,
    lintegral_add_right _ m4, lintegral_add_right _ m3, lintegral_add_right _ m2,
    lintegral_const, measure_univ, mul_one] at hsum
  refine hsum.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (b1.trans (c1.trans T1)) b2) (b3.trans (c3.trans c1'))) le_rfl) T5) le_rfl).trans_eq ?_)
  have e : ENNReal.ofReal ((4 * d + 2 * (2 ^ d * d / Real.sqrt (2 * a))) * (3 : ℝ) ^ (-K)) =
      ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K)) + ENNReal.ofReal (2 * d * (3 : ℝ) ^ (-K)) +
        ENNReal.ofReal c6 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hc60, hc6]
    congr 1
    ring
  rw [e]
  ac_rfl

end

end LagrangianIntermittency.Tree
