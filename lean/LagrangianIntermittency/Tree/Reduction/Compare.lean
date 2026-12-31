module

public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Translated.Cell
import LagrangianIntermittency.Brownian.Gauss.Project
import LagrangianIntermittency.Common.Elementary
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Increments
import LagrangianIntermittency.Tree.Reduction.Measurable
import LagrangianIntermittency.Tree.Reduction.Split
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Lemma 16.2, Step 3: `φ_j` is close to `ψ_j` at one point

`sections/13-tree.tex:59-60`. For `x` in a cell `Q = y + □_n`, on the affine approximation around
`Q` and the invariance principle at the scale of the cells,
`|φ(x) − ψ(x)|` is at most the affine error of `Q`, plus exit probabilities, plus `(L+3) e`,
plus `2` if `|𝔹_Q ξ| > L`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise RealInnerProductSpace

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

private theorem lltree2_vecDot_sub (a v v' : Vec d) :
    vecDot a (v - v') = vecDot a v - vecDot a v' := by
  rw [Common.vecDot_eq_inner, Common.vecDot_eq_inner, Common.vecDot_eq_inner, WithLp.toLp_sub,
    inner_sub_right]

/-- A linear form of a standard Gaussian vector is a centred Gaussian of the corresponding
standard deviation. -/
private theorem lltree2_map_vecDot (b : Vec d) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun v ↦ vecDot b v) =
      (gaussianReal 0 1).map (fun z ↦ Book.Ch02.vecNorm b * z) := by
  set L := innerSL ℝ (WithLp.toLp 2 b) with hL
  have e : (fun v : Vec d ↦ vecDot b v) = L ∘ WithLp.toLp 2 := by
    funext v
    rw [Common.vecDot_eq_inner]
    rfl
  rw [e, ← Measure.map_map L.continuous.measurable (WithLp.measurable_toLp 2 _),
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  rw [hL, innerSL_apply_norm]
  exact Real.toNNReal_of_nonneg (sq_nonneg _)

private theorem lltree2_integral_vecDot (b : Vec d) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ v, h (vecDot b v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ z, h (Book.Ch02.vecNorm b * z) ∂gaussianReal 0 1 := by
  have hm : Measurable fun v : Vec d ↦ vecDot b v :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
  rw [← integral_map hm.aemeasurable hh.aestronglyMeasurable, lltree2_map_vecDot,
    integral_map (measurable_const_mul _).aemeasurable hh.aestronglyMeasurable]

/-- **`|φ − ψ|` at one point** (`13:59-60`). Here `x` lies in the cell `y + □_n`, `u = u_m[ξ]`,
`3^n X` bounds the affine error of `u` on `y + □_{n+K'}`, and `e` is the error of the invariance
principle (`e.clt.fixed` and the exit bound) on `y + □_{n+K}` at the point `x`. -/
theorem lltree2_abs_phi_sub_psi_le [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m n : ℤ} (ξ : Vec d) {Φ : Mat d → ℝ → ℝ}
    (hΦm : Measurable (Function.uncurry Φ)) (hΦ1 : ∀ B a, |Φ B a| ≤ 1)
    (hΦL : ∀ B a b, |Φ B a - Φ B b| ≤ |a - b|) (ω : ℤ → ShellField d) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (hn : n ≤ m - 2) {x : Vec d}
    (hx : x ∈ cube (latticePt n z) n) {K K' : ℤ} (hK' : 1 ≤ K') {X e L : ℝ}
    (hX : ∀ y ∈ cube (latticePt n z) (n + K'), ∀ y' ∈ cube (latticePt n z) (n + K'),
      |continuousSolution M m ξ ω y - continuousSolution M m ξ ω y' -
        vecDot (matVecMul (treeB M m n ω x) ξ) (y - y')| ≤ (3 : ℝ) ^ n * X)
    (he : 0 ≤ e) (hL : 0 ≤ L)
    (hinv : ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
      (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
      |∫ w, {w : ContinuousPath (Vec d) | ((diffusiveTime M n).toNNReal : ℝ≥0∞) <
              ContinuousPath.exitTime (cube (latticePt n z) (n + K)) w}.indicator
            (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (diffusiveTime M n).toNNReal - x))) w
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure -
        ∫ v, ψ (Real.sqrt 2 • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e)
    (hU : (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime (cube (latticePt n z) (n + K)) w ≤
          ENNReal.ofReal (2 * diffusiveTime M n)} ≤ ENNReal.ofReal e) :
    |treePhi M hd hγ m n ξ Φ ω x - treePsi M m n ξ Φ ω x| ≤
      X + 2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure.real
          {w | ContinuousPath.exitTime (cube 0 (m - 2)) w ≤
            ENNReal.ofReal (diffusiveTime M n)} +
        2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure.real
          {w | ContinuousPath.exitTime (cube (latticePt n z) (n + K')) w ≤
            ENNReal.ofReal (diffusiveTime M n)} +
        (L + 3) * e +
        2 * min 1 (max 0 (Book.Ch02.vecNorm (matVecMul (treeB M m n ω x) ξ) - L)) := by
  set P := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hP
  have : IsProbabilityMeasure P := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
  set B := treeB M m n ω x with hB
  set b := matVecMul B ξ with hb
  set τ := diffusiveTime M n with hτ
  set t := τ.toNNReal with ht
  have hτ0 : 0 < τ := lltree2_diffusiveTime_pos M n
  set V := cube (0 : Vec d) (m - 2) with hV
  set W := cube (latticePt n z) (n + K') with hW
  set U := cube (latticePt n z) (n + K) with hU'
  have hQV : cube (latticePt n z) n ⊆ V := gncells_cube_sub hn hz
  have hxW : x ∈ W := compare_cube_mono _ (by omega) hx
  have hX0 : 0 ≤ X := by
    have h := hX x hxW x hxW
    simp only [sub_self, zero_sub, abs_neg] at h
    have h0 : vecDot b (0 : Vec d) = 0 := by simp [vecDot]
    rw [h0, abs_zero] at h
    exact (mul_nonneg_iff_of_pos_left (zpow_pos (by norm_num : (0 : ℝ) < 3) n)).1 h
  -- the three exit events
  set SV := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime V w} with hSV
  set SW := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime W w} with hSW
  set SU := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} with hSU
  have hSVm : MeasurableSet SV :=
    Process.llmarkov_measurableSet_alive (cube_isDomain (0 : Vec d) _).1 t
  have hSWm : MeasurableSet SW :=
    Process.llmarkov_measurableSet_alive (cube_isDomain (latticePt n z) _).1 t
  have hSUm : MeasurableSet SU :=
    Process.llmarkov_measurableSet_alive (cube_isDomain (latticePt n z) _).1 t
  set A : ContinuousPath (Vec d) → ℝ :=
    fun w ↦ Φ B (vecDot b ((3 : ℝ) ^ (-n) • (w t - x))) with hA
  set D : ContinuousPath (Vec d) → ℝ := fun w ↦ Φ B (treeInc M m n ξ m ω 0 w) with hD
  have hevm : Measurable fun w : ContinuousPath (Vec d) ↦ (3 : ℝ) ^ (-n) • (w t - x) :=
    (measurable_const_smul ((3 : ℝ) ^ (-n))).comp
      ((ContinuousPath.measurable_coordinateProcess t).sub_const x)
  have hbm : Measurable fun v : Vec d ↦ vecDot b v :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hΦB : Measurable (Φ B) := hΦm.comp measurable_prodMk_left
  have hAm : Measurable A := hΦB.comp (hbm.comp hevm)
  have hDm : Measurable D := by
    have h := (lltree2_measurable_treeInc M m n ξ m 0).comp
      (measurable_prodMk_left (x := ω) :
        Measurable fun w : ContinuousPath (Vec d) ↦ (ω, w))
    exact hΦB.comp h
  have hint : ∀ {S : Set (ContinuousPath (Vec d))} {f : ContinuousPath (Vec d) → ℝ},
      MeasurableSet S → Measurable f → (∀ w, |f w| ≤ 1) → Integrable (S.indicator f) P :=
    fun hS hf hf1 ↦ (Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by simpa using hf1 w)).indicator hS
  -- from `φ` to the invariance integral
  have hφ : treePhi M hd hγ m n ξ Φ ω x = ∫ w, SV.indicator D w ∂P :=
    Set.indicator_of_mem (hQV hx) _
  have h1 : |∫ w, SV.indicator D w ∂P - ∫ w, SU.indicator A w ∂P| ≤
      X + 2 * P.real SVᶜ + 2 * P.real SWᶜ + 2 * P.real SUᶜ := by
    rw [← integral_sub (hint hSVm hDm fun _ ↦ hΦ1 _ _) (hint hSUm hAm fun _ ↦ hΦ1 _ _),
      ← Real.norm_eq_abs]
    have hi : ∀ {S : Set (ContinuousPath (Vec d))}, MeasurableSet S →
        Integrable (fun w ↦ 2 * Sᶜ.indicator (1 : ContinuousPath (Vec d) → ℝ) w) P := fun hS ↦
      ((integrable_const (1 : ℝ)).indicator hS.compl).const_mul 2
    have i1 := (integrable_const (μ := P) X).add (hi hSVm)
    have i2 := i1.add (hi hSWm)
    have i3 := i2.add (hi hSUm)
    refine (norm_integral_le_of_norm_le i3 ?_).trans_eq ?_
    swap
    · rw [integral_add' i2 (hi hSUm), integral_add' i1 (hi hSWm),
        integral_add' (integrable_const _) (hi hSVm), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_indicator_one hSVm.compl, integral_indicator_one hSWm.compl,
        integral_indicator_one hSUm.compl, integral_const, probReal_univ, one_smul]
    filter_upwards [lltree2_ae_start hd hγ ⟨M.nu, M.nu_pos⟩ m ω x] with w hw
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h01 : ∀ S : Set (ContinuousPath (Vec d)),
        0 ≤ Sᶜ.indicator (1 : ContinuousPath (Vec d) → ℝ) w := fun S ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
    have hbad : ∀ S : Set (ContinuousPath (Vec d)), w ∉ S →
        |SV.indicator D w - SU.indicator A w| ≤
          2 * Sᶜ.indicator (1 : ContinuousPath (Vec d) → ℝ) w := by
      intro S hS
      rw [Set.indicator_of_mem (Set.mem_compl hS), Pi.one_apply, mul_one]
      refine (abs_sub _ _).trans ?_
      have h1 := lltree2_abs_indicator_le_one SV (f := D) (fun _ ↦ hΦ1 _ _) w
      have h2 := lltree2_abs_indicator_le_one SU (f := A) (fun _ ↦ hΦ1 _ _) w
      linarith
    by_cases hwV : w ∈ SV
    swap
    · linarith [hbad SV hwV, h01 SW, h01 SU]
    by_cases hwW : w ∈ SW
    swap
    · linarith [hbad SW hwW, h01 SV, h01 SU]
    by_cases hwU : w ∈ SU
    swap
    · linarith [hbad SU hwU, h01 SV, h01 SW]
    suffices h : |SV.indicator D w - SU.indicator A w| ≤ X by
      linarith [h01 SV, h01 SW, h01 SU]
    rw [Set.indicator_of_mem hwV, Set.indicator_of_mem hwU]
    have hwtW : w t ∈ W := by
      by_contra h
      exact absurd ((show (t : ℝ≥0∞) < ContinuousPath.exitTime W w from hwW).trans_le
        (ContinuousPath.exitTime_le_of_notMem W w t h)) (lt_irrefl _)
    have hst : stoppedTime (cube (0 : Vec d) m) t w = t := by
      have h : (t : ℝ≥0∞) ≤ ContinuousPath.exitTime (cube 0 m) w := by
        by_contra h
        have h' := lltree2_exitTime_le_of_subset (gnsplit_cube_mono (d := d)
          (show m - 2 ≤ m by omega)) (t : ℝ≥0∞) (not_le.1 h).le
        exact absurd ((show (t : ℝ≥0∞) < ContinuousPath.exitTime V w from hwV).trans_le
          (show ContinuousPath.exitTime V w ≤ (t : ℝ≥0∞) from h')) (lt_irrefl _)
      exact lltree2_stoppedTime_eq h
    have hst0 : stoppedTime (cube (0 : Vec d) m) 0 w = 0 := by
      unfold stoppedTime
      simp
    have hD0 : treeInc M m n ξ m ω 0 w =
        (3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω (w t) - continuousSolution M m ξ ω x) := by
      unfold treeInc pathIncrement
      rw [zero_add, Real.toNNReal_zero, ← hτ, ← ht, hst, hst0, hw, sub_self, sub_zero]
    refine (hΦL _ _ _).trans ?_
    rw [hD0, vecDot_smul_right, ← mul_sub, abs_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n)), zpow_neg,
      inv_mul_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 3) n)]
    exact hX _ hwtW x hxW
  -- the exit probabilities
  have hSc : ∀ O : Set (Vec d), {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime O w}ᶜ =
        {w | ContinuousPath.exitTime O w ≤ ENNReal.ofReal τ} := fun O ↦ by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact Iff.rfl
  have hPU : P.real SUᶜ ≤ e := by
    refine ENNReal.toReal_le_of_le_ofReal he (le_trans (measure_mono ?_) hU)
    rw [hSU, hSc]
    exact fun w hw ↦ le_trans hw (ENNReal.ofReal_le_ofReal (by linarith))
  rw [hSc, hSc] at h1
  -- from the invariance integral to `ψ`
  have hψ : treePsi M m n ξ Φ ω x =
      ∫ y, Φ B (Real.sqrt 2 * Book.Ch02.vecNorm b * y) ∂gaussianReal 0 1 :=
    Set.indicator_of_mem (show x ∈ treeCellSet d n m by
      rw [treeCellSet_eq_biUnion]; exact Set.mem_biUnion hz hx) _
  have h2 : |∫ w, SU.indicator A w ∂P - treePsi M m n ξ Φ ω x| ≤
      (L + 1) * e + 2 * min 1 (max 0 (Book.Ch02.vecNorm b - L)) := by
    have hg0 : 0 ≤ min 1 (max 0 (Book.Ch02.vecNorm b - L)) :=
      le_min zero_le_one (le_max_left _ _)
    have hL1 : (0 : ℝ) < L + 1 := by linarith
    by_cases hbL : Book.Ch02.vecNorm b ≤ L + 1
    swap
    · have hg : min 1 (max 0 (Book.Ch02.vecNorm b - L)) = 1 :=
        min_eq_left (le_trans (by linarith [not_le.1 hbL]) (le_max_right _ _))
      have h3 : |∫ w, SU.indicator A w ∂P| ≤ 1 :=
        lltree2_abs_integral_le_one _ fun w ↦
          lltree2_abs_indicator_le_one _ (fun _ ↦ hΦ1 _ _) w
      have h4 := lltree2_abs_treePsi_le M m n ξ hΦ1 ω x
      rw [hg]
      refine (abs_sub _ _).trans ?_
      linarith [mul_nonneg hL1.le he]
    set ψt : Vec d → ℝ := fun v ↦ Φ B (vecDot b v) / (L + 1) with hψt
    have ht1 : ∀ v, |ψt v| ≤ 1 := fun v ↦ by
      rw [hψt]
      simp only [abs_div, abs_of_pos hL1]
      rw [div_le_one hL1]
      exact (hΦ1 _ _).trans (by linarith)
    have ht2 : ∀ v v', |ψt v - ψt v'| ≤ Book.Ch02.vecNorm (v - v') := fun v v' ↦ by
      rw [hψt]
      simp only [← sub_div, abs_div, abs_of_pos hL1]
      rw [div_le_iff₀ hL1]
      refine (hΦL _ _ _).trans ?_
      rw [← lltree2_vecDot_sub, mul_comm]
      exact (Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_right hbL (norm_nonneg (WithLp.toLp 2 (v - v'))))
    have h := hinv ψt ht1 ht2
    have e1 : ∫ w, SU.indicator (fun w ↦ ψt ((3 : ℝ) ^ (-n) • (w t - x))) w ∂P =
        (∫ w, SU.indicator A w ∂P) / (L + 1) := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : w ∈ SU
      · simp only [Set.indicator_of_mem hw, hψt, hA]
      · simp only [Set.indicator_of_notMem hw, zero_div]
    have e2 : ∫ v, ψt (Real.sqrt 2 • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        treePsi M m n ξ Φ ω x / (L + 1) := by
      simp only [hψt, vecDot_smul_right, integral_div]
      rw [lltree2_integral_vecDot b (h := fun s ↦ Φ B (Real.sqrt 2 * s))
        (hΦB.comp (measurable_id.const_mul _)), hψ]
      simp only [mul_assoc]
    rw [e1, e2, ← sub_div, abs_div, abs_of_pos hL1, div_le_iff₀ hL1, mul_comm] at h
    linarith
  rw [hφ]
  refine (abs_sub_le _ (∫ w, SU.indicator A w ∂P) _).trans ?_
  linarith

end

end LagrangianIntermittency.Tree
