module

public import LagrangianIntermittency.Tree.Gauss.Main
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Split.Basic
import LagrangianIntermittency.Brownian.Gauss.Project
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Measurable
import Mathlib.MeasureTheory.Integral.Pi

/-! # Lemma 16.2, Step 2: the two expectations of `e.tree.reduction`

`sections/13-tree.tex:55`. The first expectation of `e.tree.reduction`, with `Δ_j` or with `Δ°_j`,
differs from `𝔼[⨍_V f_1]` by at most `ℙ[T° ≤ t_r + τ_n]`; and, since the `N_j` are independent, the
second one is `𝔼[⨍_V g_1]`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- A time before the exit time is not stopped. -/
theorem lltree2_stoppedTime_eq {U : Set (Vec d)} {t : ℝ≥0} {w : ContinuousPath (Vec d)}
    (h : (t : ℝ≥0∞) ≤ ContinuousPath.exitTime U w) : stoppedTime U t w = t := by
  unfold stoppedTime
  rw [min_eq_left h, ENNReal.toNNReal_coe]

/-- The times `t_j` are nonnegative and at most `t_r`. -/
theorem lltree2_treeTime_mem (M : ABKModel d) (n : ℤ) (s : Fin (r - 1) → ℤ)
    {α : Fin (r - 1) → ℝ} (hα : ∀ l, 0 ≤ α l) (j : Fin r) :
    0 ≤ treeTime M n s α j ∧ treeTime M n s α j ≤ treeEnd M n s α := by
  have hτ := fun l ↦ (lltree2_diffusiveTime_pos M l).le
  have hsum : ∀ l, 0 ≤ α l * diffusiveTime M (s l) := fun l ↦ mul_nonneg (hα l) (hτ _)
  have hj : j.val ≤ r - 1 := by omega
  refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hτ _))
    (Finset.sum_nonneg fun l _ ↦ by split_ifs <;> simp [hsum]), ?_⟩
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (hτ _))
    (Finset.sum_le_sum fun l _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact hsum l

/-- The first time is `0`. -/
theorem lltree2_treeTime_zero (M : ABKModel d) (n : ℤ) (s : Fin (r - 1) → ℤ)
    (α : Fin (r - 1) → ℝ) (hr : 0 < r) : treeTime M n s α ⟨0, hr⟩ = 0 := by
  simp [treeTime]

/-- Before `T°`, the increments stopped at `T(□_k)`, `k ≥ m − 2`, are those stopped at
`T = T(□_m)`. -/
private theorem lltree2_treeInc_eq [NeZero d] (M : ABKModel d) {m n k : ℤ} (ξ : Vec d)
    (hk : m - 2 ≤ k) (ω : ℤ → ShellField d) {t E : ℝ} (htE : t ≤ E)
    {w : ContinuousPath (Vec d)}
    (hw : ENNReal.ofReal (E + diffusiveTime M n) < ContinuousPath.exitTime (cube 0 (m - 2)) w) :
    treeInc M m n ξ k ω t w = treeInc M m n ξ m ω t w := by
  have hτ := (lltree2_diffusiveTime_pos M n).le
  have key : ∀ l, m - 2 ≤ l → ∀ u : ℝ, u ≤ E + diffusiveTime M n →
      stoppedTime (cube (0 : Vec d) l) u.toNNReal w = u.toNNReal := by
    intro l hl u hu
    refine lltree2_stoppedTime_eq ?_
    by_contra h
    have h1 := lltree2_exitTime_le_of_subset (gnsplit_cube_mono (d := d) hl) u.toNNReal
      (not_le.1 h).le
    exact absurd (hw.trans_le (h1.trans (ENNReal.ofReal_le_ofReal hu))) (lt_irrefl _)
  unfold treeInc pathIncrement
  rw [key k hk _ (by linarith), key k hk _ (by linarith), key m (by omega) _ (by linarith),
    key m (by omega) _ (by linarith)]

/-- **The first expectation of `e.tree.reduction`** (`13:55`), with `Δ_j` (`k = m`) or with `Δ°_j`
(`k = m − 2`): it differs from `𝔼[⨍_V f_1]` by at most `ℙ[T° ≤ t_r + τ_n]`. -/
theorem lltree2_integral_prod_sub_le [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m n k : ℤ} (hn : n ≤ m - 2) (hk : m - 2 ≤ k) (ξ : Vec d)
    {Φ : Fin r → Mat d → ℝ → ℝ} (hΦm : ∀ j, Measurable (Function.uncurry (Φ j)))
    (hΦ : ∀ j B a, |Φ j B a| ≤ 1) (s : Fin (r - 1) → ℤ) {α : Fin (r - 1) → ℝ}
    (hα : ∀ l, 0 ≤ α l) (hr : 0 < r) :
    |(∫ p, ∫ w, ∏ j, Φ j (treeB M m n p.1 (w (treeTime M n s α j).toNNReal))
            (treeInc M m n ξ k p.1 (treeTime M n s α j) w)
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure ∂treeStart M m) -
        ∫ p, treeF M hd hγ m n ξ Φ s α ⟨0, hr⟩ p.1 p.2 ∂treeStart M m| ≤
      (∫⁻ p, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure
        {w | ContinuousPath.exitTime (cube 0 (m - 2)) w ≤
          ENNReal.ofReal (treeEnd M n s α + diffusiveTime M n)} ∂treeStart M m).toReal := by
  obtain ⟨B, hB, hBe⟩ := lltree2_exists_measurable_treeB M hn
  set L := fun p : (ℤ → ShellField d) × Vec d ↦
    (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure with hL
  have hprob : ∀ p, IsProbabilityMeasure (L p) := fun p ↦
    (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).2
  set G := fun (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) ↦
    ∏ j, Φ j (treeB M m n ω (w (treeTime M n s α j).toNNReal))
      (treeInc M m n ξ k ω (treeTime M n s α j) w) with hG
  set E : Set (ContinuousPath (Vec d)) := {w | ContinuousPath.exitTime (cube 0 (m - 2)) w ≤
    ENNReal.ofReal (treeEnd M n s α + diffusiveTime M n)} with hE
  have hEm : MeasurableSet E := by
    have h := (Process.llmarkov_measurableSet_alive (d := d) (cube_isDomain (0 : Vec d) (m - 2)).1
      (treeEnd M n s α + diffusiveTime M n).toNNReal).compl
    have e : E = {w | ENNReal.ofReal (treeEnd M n s α + diffusiveTime M n) <
        ContinuousPath.exitTime (cube 0 (m - 2)) w}ᶜ := by
      ext w
      simp only [hE, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [e]
    exact h
  have hGb : ∀ ω w, |G ω w| ≤ 1 := fun ω w ↦ lltree2_abs_prod_le_one _ fun j ↦ hΦ _ _ _
  have hGm : ∀ ω, Measurable (G ω) := fun ω ↦ Finset.measurable_prod _ fun j _ ↦
    (hΦm j).comp (((lltree2_measurable_treeB M m n ω).comp
      (ContinuousPath.measurable_coordinateProcess _)).prodMk
      ((lltree2_measurable_treeInc M m n ξ k _).comp measurable_prodMk_left))
  -- the first integrand is a.e. measurable
  have hint : Integrable (fun p ↦ ∫ w, G p.1 w ∂L p) (treeStart M m) := by
    have hm : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
        ∫ w, ∏ j, Φ j (B (p.1, w (treeTime M n s α j).toNNReal))
          (treeInc M m n ξ k p.1 (treeTime M n s α j) w) ∂L p := by
      refine lltree2_measurable_integral_law hd hγ _ m (Finset.measurable_prod _ fun j _ ↦ ?_)
      exact (hΦm j).comp ((hB.comp ((measurable_fst.comp measurable_fst).prodMk
        ((ContinuousPath.measurable_coordinateProcess _).comp measurable_snd))).prodMk
        ((lltree2_measurable_treeInc M m n ξ k _).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    refine Integrable.of_bound (C := 1) (hm.aestronglyMeasurable.congr ?_) (ae_of_all _ fun p ↦
      lltree2_abs_integral_le_one _ (hGb p.1))
    unfold treeStart
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBe] with p hp
    simp only [hG, hp]
  have hintF : Integrable (fun p ↦ treeF M hd hγ m n ξ Φ s α ⟨0, hr⟩ p.1 p.2) (treeStart M m) := by
    obtain ⟨F, hF, hFe⟩ := lltree2_exists_measurable_treeF M hd hγ hn ξ hΦm s α ⟨0, hr⟩
    refine Integrable.of_bound (C := 1) (hF.aestronglyMeasurable.congr ?_) (ae_of_all _ fun p ↦
      lltree2_abs_treeF_le M hd hγ m n ξ hΦ s α _ _ _)
    unfold treeStart
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFe] with p hp
    exact (hp _).symm
  have hV : ∀ᵐ p ∂treeStart M m, p.2 ∈ cube (0 : Vec d) (m - 2) := by
    have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
    unfold treeStart
    exact Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem (measurableSet_cube _ _))
  have hle : ∀ᵐ p ∂treeStart M m,
      ‖(∫ w, G p.1 w ∂L p) - treeF M hd hγ m n ξ Φ s α ⟨0, hr⟩ p.1 p.2‖ ≤ (L p E).toReal := by
    filter_upwards [hV] with p hp
    set H := fun w : ContinuousPath (Vec d) ↦ Eᶜ.indicator (G p.1) w with hH
    have hf : treeF M hd hγ m n ξ Φ s α ⟨0, hr⟩ p.1 p.2 = ∫ w, H w ∂L p := by
      unfold treeF
      rw [Set.indicator_of_mem hp]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      rw [lltree2_treeTime_zero]
      simp only [sub_zero, hH]
      have e : w ∈ {w : ContinuousPath (Vec d) |
          ENNReal.ofReal (treeEnd M n s α + diffusiveTime M n) <
            ContinuousPath.exitTime (cube 0 (m - 2)) w} ↔ w ∈ Eᶜ := by
        simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      by_cases hw : w ∈ Eᶜ
      · rw [Set.indicator_of_mem (e.2 hw), Set.indicator_of_mem hw]
        have hI : Finset.Ici (⟨0, hr⟩ : Fin r) = Finset.univ := by
          ext l
          simp [Fin.le_def]
        rw [hI]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [lltree2_treeInc_eq M ξ hk p.1 (lltree2_treeTime_mem M n s hα j).2 (e.2 hw)]
      · rw [Set.indicator_of_notMem (fun h ↦ hw (e.1 h)), Set.indicator_of_notMem hw]
    have hGi : Integrable (G p.1) (L p) :=
      Integrable.of_bound (hGm _).aestronglyMeasurable 1 (ae_of_all _ (hGb p.1))
    have hHi : Integrable H (L p) := hGi.indicator hEm.compl
    rw [hf, ← integral_sub hGi hHi]
    refine (norm_integral_le_of_norm_le (g := E.indicator 1)
      ((integrable_const (1 : ℝ)).indicator hEm) (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
    · by_cases hw : w ∈ E
      · simpa [hH, hw] using hGb p.1 w
      · simp [hH, hw]
    · rw [integral_indicator_one hEm, measureReal_def]
  have hm : Measurable fun p ↦ L p E := lltree2_measurable_law_apply hd hγ _ m hEm
  rw [← integral_sub hint hintF, ← Real.norm_eq_abs, ← integral_toReal hm.aemeasurable
    (ae_of_all _ fun p ↦ measure_lt_top _ _)]
  refine norm_integral_le_of_norm_le ?_ hle
  exact Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))

/-- `g_j` is Borel in `x`, for every sample. -/
theorem lltree2_measurable_treeG_apply [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    {Φ : Fin r → Mat d → ℝ → ℝ} (hΦ : ∀ j, Measurable (Function.uncurry (Φ j)))
    (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) (j : Fin r) (ω : ℤ → ShellField d) :
    Measurable (treeG M m n ξ Φ s α j ω) := by
  have hψ : ∀ j : Fin r, Measurable (treePsi M m n ξ (Φ j) ω) := by
    intro j
    have hB := lltree2_measurable_treeB M m n ω
    have hv : Measurable fun A : Mat d ↦ Book.Ch02.vecNorm (matVecMul A ξ) := by
      refine Brownian.llgauss_continuous_vecNorm.measurable.comp (Measurable.of_eval fun i ↦ ?_)
      unfold matVecMul
      exact Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul_const _
    have h2 : Measurable fun q : Vec d × ℝ ↦ Φ j (treeB M m n ω q.1)
        (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (treeB M m n ω q.1) ξ) * q.2) :=
      (hΦ j).comp ((hB.comp measurable_fst).prodMk
        ((((hv.comp hB).comp measurable_fst).const_mul _).mul measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right'.measurable.indicator
      (measurableSet_treeCellSet n m)
  have key : ∀ (k : ℕ) (j : Fin r), r - j.val = k → Measurable (treeG M m n ξ Φ s α j ω) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      by_cases h : j.val + 1 < r
      swap
      · have e : treeG M m n ξ Φ s α j ω = treePsi M m n ξ (Φ j) ω := by
          funext x
          rw [treeG, dite_eq_right h]
        rw [e]
        exact hψ j
      have hF := ih (r - (j.val + 1)) (by omega) ⟨j.val + 1, h⟩ rfl
      set v := treeVar (α ⟨j.val, by omega⟩) (s ⟨j.val, by omega⟩) with hv
      have e : treeG M m n ξ Φ s α j ω = fun x ↦ treePsi M m n ξ (Φ j) ω x *
          ∫ y, treeG M m n ξ Φ s α ⟨j.val + 1, h⟩ ω (x + y)
            ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 v := by
        funext x
        rw [treeG, dite_eq_left h, lltree2_treeAvg_eq]
      rw [e]
      have h2 : Measurable fun q : Vec d × Vec d ↦
          treeG M m n ξ Φ s α ⟨j.val + 1, h⟩ ω (q.1 + q.2) :=
        hF.comp (measurable_fst.add measurable_snd)
      exact (hψ j).mul h2.stronglyMeasurable.integral_prod_right'.measurable
  exact key _ j rfl

/-- Resampling one coordinate of independent variables does not change their joint law. -/
private theorem lltree2_measurePreserving_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    MeasurePreserving (fun p : E × (ι → E) ↦ Function.update p.2 j p.1)
      ((μ j).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun p : E × (ι → E) ↦ Function.update p.2 j p.1 := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
  have e : (fun p : E × (ι → E) ↦ Function.update p.2 j p.1) ⁻¹' Set.univ.pi t =
      t j ×ˢ Set.univ.pi (Function.update t j Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun i ↦ ?_⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h1
      · simpa [hi] using h2 i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), e, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (Function.update t j Set.univ i))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (t i)) (Finset.mem_univ j),
    Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- `√(2α) 3^s N` is the centred Gaussian vector of variance `2 α 9^s` per coordinate. -/
private theorem lltree2_integral_smul {a : ℝ} (ha : 0 ≤ a) (s : ℤ) {f : Vec d → ℝ}
    (hf : Measurable f) (x : Vec d) :
    ∫ N, f (x + (Real.sqrt (2 * a) * (3 : ℝ) ^ s) • N)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = treeAvg (treeVar a s) f x := by
  set c : ℝ := Real.sqrt (2 * a) * (3 : ℝ) ^ s with hc
  have hmap : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun N : Vec d ↦ c • N) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (treeVar a s) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun _ t ↦ c * t) fun _ ↦ (measurable_const_mul c).aemeasurable
    have e : (gaussianReal 0 1).map (fun t ↦ c * t) = gaussianReal 0 (treeVar a s) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      refine NNReal.coe_injective ?_
      have h9 : ((3 : ℝ) ^ s) ^ 2 = (9 : ℝ) ^ s := by
        rw [← zpow_natCast ((3 : ℝ) ^ s) 2, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      rw [NNReal.coe_mk, treeVar, Real.coe_toNNReal _ (mul_nonneg (mul_nonneg zero_le_two ha)
        (zpow_pos (by norm_num) _).le), hc, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two ha), h9]
    rw [e] at h
    exact h
  have hfm : Measurable fun y ↦ f (x + y) := hf.comp (measurable_const_add x)
  rw [lltree2_treeAvg_eq, ← hmap, integral_map (measurable_const_smul c).aemeasurable
    hfm.aestronglyMeasurable]

/-- `𝔼_N ∏_j ψ_j(x + r_j) = g_1(x)`: the independent displacements integrated one at a time. -/
theorem lltree2_integral_prod_treePsi [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    {Φ : Fin r → Mat d → ℝ → ℝ} (hΦm : ∀ j, Measurable (Function.uncurry (Φ j)))
    (hΦ : ∀ j B a, |Φ j B a| ≤ 1) (s : Fin (r - 1) → ℤ) {α : Fin (r - 1) → ℝ}
    (hα : ∀ l, 0 ≤ α l) (hr : 0 < r) (ω : ℤ → ShellField d) (x : Vec d) :
    ∫ ν, ∏ j, treePsi M m n ξ (Φ j) ω (x + treeShift α s ν j)
        ∂(Measure.pi fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      treeG M m n ξ Φ s α ⟨0, hr⟩ ω x := by
  set μ := Measure.pi fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hμ
  have hψm : ∀ j : Fin r, Measurable (treePsi M m n ξ (Φ j) ω) := by
    intro j
    have e : treePsi M m n ξ (Φ j) ω =
        treeG M m n ξ (fun _ : Fin 1 ↦ Φ j) (fun _ ↦ 0) (fun _ ↦ 0) 0 ω := by
      funext y
      rw [treeG, dite_eq_right (by simp)]
    rw [e]
    exact lltree2_measurable_treeG_apply M m n ξ (fun _ ↦ hΦm j) _ _ _ ω
  set F : Fin r → Vec d → (Fin (r - 1) → Vec d) → ℝ := fun j y ν ↦
    ∏ i ∈ Finset.Ici j, treePsi M m n ξ (Φ i) ω (y + ∑ l : Fin (r - 1),
      if j.val ≤ l.val ∧ l.val < i.val then (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l) • ν l else 0)
    with hF
  have hFm : ∀ j y, Measurable (F j y) := by
    intro j y
    refine Finset.measurable_prod _ fun i _ ↦ (hψm i).comp (measurable_const.add
      (Finset.measurable_sum _ fun l _ ↦ ?_))
    split_ifs
    · exact (measurable_pi_apply (X := fun _ : Fin (r - 1) ↦ Vec d) l).const_smul
        (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l)
    · exact measurable_const
  have hFi : ∀ j y, Integrable (F j y) μ := fun j y ↦
    Integrable.of_bound (hFm j y).aestronglyMeasurable 1 (ae_of_all _ fun ν ↦
      lltree2_abs_prod_le_one _ fun i ↦ lltree2_abs_treePsi_le M m n ξ (hΦ i) ω _)
  have key : ∀ (k : ℕ) (j : Fin r), r - j.val = k → ∀ y, ∫ ν, F j y ν ∂μ =
      treeG M m n ξ Φ s α j ω y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk y
      have hself : ∀ ν : Fin (r - 1) → Vec d, (∑ l : Fin (r - 1),
          if j.val ≤ l.val ∧ l.val < j.val then
            (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l) • ν l else 0) = 0 := fun ν ↦
        Finset.sum_eq_zero fun l _ ↦ ite_eq_right (by omega)
      by_cases h : j.val + 1 < r
      swap
      · have hI : Finset.Ici j = {j} := by
          ext i
          simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
          omega
        have e : ∀ ν, F j y ν = treePsi M m n ξ (Φ j) ω y := fun ν ↦ by
          simp only [hF, hI, Finset.prod_singleton, hself, add_zero]
        rw [treeG, dite_eq_right h]
        simp only [e, integral_const, probReal_univ, one_smul]
      set J : Fin (r - 1) := ⟨j.val, by omega⟩ with hJ
      set j' : Fin r := ⟨j.val + 1, h⟩ with hj'
      have hI : Finset.Ici j = insert j (Finset.Ici j') := by
        ext i
        simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, hj']
        omega
      have hjI : j ∉ Finset.Ici j' := by
        simp only [Finset.mem_Ici, Fin.le_def, hj']
        omega
      have hstep : ∀ (N : Vec d) (ν : Fin (r - 1) → Vec d), F j y (Function.update ν J N) =
          treePsi M m n ξ (Φ j) ω y *
            F j' (y + (Real.sqrt (2 * α J) * (3 : ℝ) ^ s J) • N) ν := by
        intro N ν
        simp only [hF, hI]
        rw [Finset.prod_insert hjI, hself, add_zero]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : j.val + 1 ≤ i.val := Fin.le_def.1 (Finset.mem_Ici.1 hi)
        congr 1
        rw [add_assoc]
        congr 1
        have e : ∀ l : Fin (r - 1),
            (if j.val ≤ l.val ∧ l.val < i.val then
              (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l) • Function.update ν J N l else 0) =
            (if l = J then (Real.sqrt (2 * α J) * (3 : ℝ) ^ s J) • N else 0) +
              if j'.val ≤ l.val ∧ l.val < i.val then
                (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l) • ν l else 0 := by
          intro l
          by_cases hl : l = J
          · subst hl
            have h1 : j.val ≤ J.val ∧ J.val < i.val := ⟨le_rfl, by simp only [hJ]; omega⟩
            have h2 : ¬(j'.val ≤ J.val ∧ J.val < i.val) := by simp only [hJ, hj']; omega
            rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right h2, Function.update_self, add_zero]
          · have hne : l.val ≠ j.val := fun e ↦ hl (Fin.ext e)
            have h1 : (j.val ≤ l.val ∧ l.val < i.val) ↔ (j'.val ≤ l.val ∧ l.val < i.val) := by
              simp only [hj']; omega
            simp only [h1, hl, ite_false, zero_add, Function.update_of_ne hl]
        simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hmp := lltree2_measurePreserving_update
        (fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) J
      have hcomp : Integrable (fun p : Vec d × (Fin (r - 1) → Vec d) ↦
          F j y (Function.update p.2 J p.1))
          ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod μ) :=
        (hmp.integrable_comp (hFm j y).aestronglyMeasurable).2 (hFi j y)
      have hchange : ∫ ν, F j y ν ∂μ = ∫ p, F j y (Function.update p.2 J p.1)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod μ := by
        conv_lhs => rw [hμ, ← hmp.map_eq]
        rw [integral_map hmp.measurable.aemeasurable (hFm j y).aestronglyMeasurable]
      have hG := lltree2_measurable_treeG_apply M m n ξ hΦm s α j' ω
      rw [hchange, integral_prod _ hcomp]
      simp only [hstep, integral_const_mul]
      simp only [ih (r - j'.val) (by simp only [hj']; omega) j' rfl]
      rw [lltree2_integral_smul (hα J) (s J) hG, treeG, dite_eq_left h]
  rw [← key _ ⟨0, hr⟩ rfl x]
  refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
  have hI : Finset.Ici (⟨0, hr⟩ : Fin r) = Finset.univ := by
    ext l
    simp [Fin.le_def]
  simp only [hF, hI, treeShift, Nat.zero_le, true_and]

/-- **The second expectation of `e.tree.reduction`** (`13:55`): `𝔼[1_{G_in} ∏_j ψ_j(x_j)]`, written
as the expectation of `e.tree.gauss` with `g` the product of the `Φ_j`, is `𝔼[⨍_V g_1]`. -/
theorem lltree2_integral_treeTest_eq [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2)
    (ξ : Vec d) {Φ : Fin r → Mat d → ℝ → ℝ} (hΦm : ∀ j, Measurable (Function.uncurry (Φ j)))
    (hΦ : ∀ j B a, |Φ j B a| ≤ 1) (g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ)
    (hg : ∀ c, g c = ∏ j, Φ j (c j).1 (c j).2.2) (s : Fin (r - 1) → ℤ) {α : Fin (r - 1) → ℝ}
    (hα : ∀ l, 0 ≤ α l) (hr : 0 < r) :
    ∫ p, treeTest M m n ξ g (fun j ↦ p.2.1 + treeShift α s p.2.2.1 j) p.1 p.2.2.2
        ∂treeMeasure M m r =
      ∫ p, treeG M m n ξ Φ s α ⟨0, hr⟩ p.1 p.2 ∂treeStart M m := by
  have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  set μN := Measure.pi fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hμN
  set μZ := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hμZ
  set H := fun (ω : ℤ → ShellField d) (a : Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ)) ↦
    treeTest M m n ξ g (fun j ↦ a.1 + treeShift α s a.2.1 j) ω a.2.2 with hH
  have hX : Measurable fun a : Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ) ↦
      fun j : Fin r ↦ a.1 + treeShift α s a.2.1 j := by
    refine Measurable.of_eval fun j ↦ measurable_fst.add ?_
    unfold treeShift
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    split_ifs
    · exact (((measurable_pi_apply (X := fun _ : Fin (r - 1) ↦ Vec d) l).comp
        (measurable_fst.comp measurable_snd))).const_smul
        (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l)
    · exact measurable_const
  have hHi : Integrable (fun p : (ℤ → ShellField d) ×
        (Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ)) ↦ H p.1 p.2)
      (M.P.toMeasure.prod ((volume[|cube (0 : Vec d) (m - 2)]).prod (μN.prod μZ))) :=
    Integrable.of_bound (aestronglyMeasurable_treeTest M hn ξ g _ hX
      (measurable_snd.comp measurable_snd)) ‖g‖ (ae_of_all _ fun p ↦ norm_treeTest_le ..)
  have hGi : Integrable (fun p ↦ treeG M m n ξ Φ s α ⟨0, hr⟩ p.1 p.2) (treeStart M m) := by
    obtain ⟨F, hF, hFe⟩ := lltree2_exists_measurable_treeG M hn ξ hΦm s α ⟨0, hr⟩
    refine Integrable.of_bound (C := 1) (hF.aestronglyMeasurable.congr ?_) (ae_of_all _ fun p ↦
      lltree2_abs_treeG_le M m n ξ hΦ s α _ _ _)
    unfold treeStart
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFe] with p hp
    exact (hp _).symm
  change ∫ p, H p.1 p.2 ∂M.P.toMeasure.prod
    ((volume[|cube (0 : Vec d) (m - 2)]).prod (μN.prod μZ)) = _
  unfold treeStart at hGi ⊢
  rw [integral_prod _ hHi, integral_prod _ hGi]
  refine integral_congr_ae ?_
  filter_upwards [hHi.prod_right_ae] with ω hω
  rw [integral_prod _ hω]
  refine integral_congr_ae ?_
  filter_upwards [hω.prod_right_ae] with x hx
  rw [integral_prod _ hx, ← lltree2_integral_prod_treePsi M m n ξ hΦm hΦ s hα hr ω x]
  refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
  have e : ∀ z : Fin r → ℝ, H ω (x, ν, z) = ∏ j, (treeCellSet d n m).indicator (fun y ↦
      Φ j (treeB M m n ω y) (Real.sqrt 2 * Book.Ch02.vecNorm
        (matVecMul (treeB M m n ω y) ξ) * z j)) (x + treeShift α s ν j) := by
    intro z
    simp only [hH, treeTest]
    by_cases h : ∀ j, x + treeShift α s ν j ∈ treeCellSet d n m
    · rw [Set.indicator_of_mem (show (fun j ↦ x + treeShift α s ν j) ∈
        {X : Fin r → Vec d | ∀ j, X j ∈ treeCellSet d n m} from h), hg]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (h j)]
      simp only [treeMark, treeB, Set.indicator_of_mem (h j)]
    · rw [Set.indicator_of_notMem (show (fun j ↦ x + treeShift α s ν j) ∉
        {X : Fin r → Vec d | ∀ j, X j ∈ treeCellSet d n m} from h)]
      obtain ⟨j, hj⟩ := not_forall.1 h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  simp only [e]
  rw [hμZ, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (j : Fin r) (t : ℝ) ↦
    (treeCellSet d n m).indicator (fun y ↦ Φ j (treeB M m n ω y) (Real.sqrt 2 *
      Book.Ch02.vecNorm (matVecMul (treeB M m n ω y) ξ) * t)) (x + treeShift α s ν j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  unfold treePsi
  by_cases h : x + treeShift α s ν j ∈ treeCellSet d n m
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, integral_zero]

end

end LagrangianIntermittency.Tree
