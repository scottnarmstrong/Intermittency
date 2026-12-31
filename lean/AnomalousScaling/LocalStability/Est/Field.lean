module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.LocalStability.Est.Diffusivity
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Dipole.Representer
import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section5.Support.ShellPerturbation

/-!
# The modified field on a Whitney cube: `(e.loc.field)`

AZ `sections/12-local-stability.tex:115-124`. On `9Q`, `Q` a Whitney cube of scale `l`, the
matrices `Ψ_Q`, `Ψ_Q⁺` are bounded by `C σ_Q E_Q` and Lipschitz with constant
`C σ_Q E_Q 3^{-l}` (`exists_patchPsi_bounds`). Matrices carry the entrywise supremum norm and
points the supremum metric; the constants depend on `d` and `c_*`.

The bound is stated off the exceptional set of the shell sequence: on it the cutoff fields are
`ν I` and `Ψ_Q = (σ_Q - ν) I`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The contribution of the shell of scale `k` to `Ψ`: bound and Lipschitz constant
`C_d 3^{-(k-l)} 3^{γk} M_k(27Q)`, the second divided by `3^l`. Here `w` is the weight of the
shell in the modified field. -/
private theorem locEst_shellTerm [NeZero d] (γ : ℝ) (j : ShellField d) (c : Vec d) {l k : ℤ}
    (hk : l < k) (w : Vec d → ℝ)
    (hw : ∀ x ∈ cube c (l + 2), w x ∈ Set.Icc (0 : ℝ) 1)
    (hwlip : ∀ x ∈ cube c (l + 2), ∀ y ∈ cube c (l + 2),
      |w x - w y| ≤ (3 : ℝ) ^ (-l) * dist x y)
    (hw1 : l + 3 < k → ∀ x ∈ cube c (l + 2), w x = 1) :
    let avg : Mat d := if l + 2 < k then volumeAverageMat (cube c (l + 2)) (fun y ↦ j y) else 0
    let B := (3 : ℝ) ^ (-(k - l)) *
      ((3 : ℝ) ^ (γ * k) * (Root.shellSize γ k (cube c (l + 3)) j).toReal)
    (∀ x ∈ cube c (l + 2), ‖avg - w x • j x‖ ≤ 27 * (9 * d + 1) * B) ∧
      ∀ x ∈ cube c (l + 2), ∀ y ∈ cube c (l + 2),
        ‖(avg - w x • j x) - (avg - w y • j y)‖ ≤
          27 * (9 * d + 1) * B * (3 : ℝ) ^ (-l) * dist x y := by
  intro avg B
  set H := (3 : ℝ) ^ (γ * k) * (Root.shellSize γ k (cube c (l + 3)) j).toReal with hH
  have hH0 : 0 ≤ H := mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  -- the cubes `9Q ⊆ 27Q` are balls
  have hcube : ∀ m : ℤ, cube c m = Metric.ball c ((3 : ℝ) ^ m / 2) := fun m ↦
    TwoLevel.azDipole_cube_eq_ball c m
  set U := cube c (l + 2) with hU
  have hUV : U ⊆ cube c (l + 3) := by
    rw [hU, hcube, hcube]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) zero_le_two)
  have hVb : Bornology.IsBounded (cube c (l + 3)) := hcube (l + 3) ▸ Metric.isBounded_ball
  have hUb : Bornology.IsBounded U := hVb.subset hUV
  have hUconv : Convex ℝ U := by
    rw [hU, hcube]
    exact convex_ball _ _
  have hUm : MeasurableSet U := by
    rw [hU, hcube]
    exact measurableSet_ball
  have hUvol : 0 < (volume U).toReal := by
    refine ENNReal.toReal_pos ?_ hUb.measure_lt_top.ne
    rw [hU, hcube]
    exact (Metric.measure_ball_pos volume c (half_pos (zpow_pos three_pos _))).ne'
  have hbounds : ∀ x ∈ U, ‖j x‖ ≤ H ∧
      ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ (3 : ℝ) ^ (-k) * H := fun x hx ↦ by
    have h := locEst_shell_bounds γ k j hVb (hUV hx)
    exact ⟨(Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans h.1, h.2.1⟩
  -- regularity of the single shell
  have hsum : (fun x ↦ ∑ i ∈ ({k} : Finset ℤ), (fun _ ↦ j) i x) = fun x ↦ j x := by
    funext x
    rw [Finset.sum_singleton]
  have hreg := locEst_isSkewW2Infty_sum (fun _ ↦ j) {k} hUconv hUb
  rw [hsum] at hreg
  have hder : ∀ y ∈ U, Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (fun x ↦ j x) y) ≤ (3 : ℝ) ^ (-k) * H := fun y hy ↦
    ((hreg.2 y).1.trans_eq (Finset.sum_singleton _ _)).trans (hbounds y hy).2
  have hlip : ∀ x ∈ U, ∀ y ∈ U, ‖j x - j y‖ ≤ d * ((3 : ℝ) ^ (-k) * H) * dist x y :=
    fun x hx y hy ↦ perturb_norm_sub_le hUconv hreg.1 hder hx hy
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 9 * (3 : ℝ) ^ l := by
    intro x hx y hy
    rw [hU, hcube] at hx hy
    have h9 : (3 : ℝ) ^ (l + 2) = 9 * 3 ^ l := by
      rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
      norm_num
    have h := dist_triangle_right x y c
    rw [Metric.mem_ball] at hx hy
    linarith only [h, hx, hy, h9]
  have hosc : ∀ x ∈ U, ‖j x - volumeAverageMat U (fun y ↦ j y)‖ ≤
      d * ((3 : ℝ) ^ (-k) * H) * (9 * 3 ^ l) :=
    (perturb_centering hUconv hUm hUvol subset_rfl hreg.1 hder hdiam).2
  have hpow : (3 : ℝ) ^ (-k) * 3 ^ l = 3 ^ (-(k - l)) := by
    rw [← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    ring
  have hB : B = (3 : ℝ) ^ (-(k - l)) * H := rfl
  have hB0 : 0 ≤ B := mul_nonneg (zpow_nonneg zero_le_three _) hH0
  have hnear : k ≤ l + 3 → H ≤ 27 * B := by
    intro h
    have h27 : (1 : ℝ) ≤ 27 * (3 : ℝ) ^ (-(k - l)) := by
      have h1 : (1 / 27 : ℝ) ≤ 3 ^ (-(k - l)) :=
        calc (1 / 27 : ℝ) = 3 ^ (-3 : ℤ) := by norm_num
          _ ≤ 3 ^ (-(k - l)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [h1]
    rw [hB, ← mul_assoc]
    exact le_mul_of_one_le_left hH0 h27
  have hsmul : ∀ x ∈ U, ‖w x • j x‖ ≤ H := fun x hx ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hw x hx).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw x hx).2).trans (hbounds x hx).1
  have hK : (27 : ℝ) ≤ 27 * (9 * d + 1) := by linarith only [hd]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · by_cases hfar : l + 3 < k
    · have havg : avg = volumeAverageMat U (fun y ↦ j y) := ite_eq_left (by omega)
      rw [havg, hw1 hfar x hx, one_smul, norm_sub_rev]
      refine (hosc x hx).trans ?_
      have h : d * ((3 : ℝ) ^ (-k) * H) * (9 * 3 ^ l) = 9 * d * B := by
        rw [hB, ← hpow]
        ring
      rw [h]
      exact mul_le_mul_of_nonneg_right (by linarith only [hd]) hB0
    · have hH27 := hnear (by omega)
      have hmain : ‖avg - w x • j x‖ ≤ (9 * d + 1) * H := by
        by_cases h2 : l + 2 < k
        · have havg : avg = volumeAverageMat U (fun y ↦ j y) := ite_eq_left h2
          have hk3 : k = l + 3 := by omega
          have h1 : ‖j x - avg‖ ≤ 9 * d * H := by
            rw [havg]
            refine (hosc x hx).trans ?_
            have h : d * ((3 : ℝ) ^ (-k) * H) * (9 * 3 ^ l) =
                9 * d * ((3 : ℝ) ^ (-(k - l)) * H) := by
              rw [← hpow]
              ring
            rw [h]
            refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hH0 ?_) (by positivity)
            exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          have h2' : ‖(1 - w x) • j x‖ ≤ H := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hw x hx).2)]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (sub_le_self _ (hw x hx).1)).trans (hbounds x hx).1
          have heq : avg - w x • j x = (1 - w x) • j x - (j x - avg) := by
            rw [sub_smul, one_smul]
            abel
          rw [heq]
          exact (norm_sub_le _ _).trans ((add_le_add h2' h1).trans_eq (by ring))
        · have havg : avg = 0 := ite_eq_right h2
          rw [havg, zero_sub, norm_neg]
          exact (hsmul x hx).trans (le_mul_of_one_le_left hH0 (by linarith only [hd]))
      refine hmain.trans ((mul_le_mul_of_nonneg_left hH27 (by positivity)).trans_eq (by ring))
  · have heq : (avg - w x • j x) - (avg - w y • j y) =
        -((w x - w y) • j x + w y • (j x - j y)) := by
      rw [sub_smul, smul_sub]
      abel
    rw [heq, norm_neg]
    have hxy : 0 ≤ dist x y := dist_nonneg
    by_cases hfar : l + 3 < k
    · rw [hw1 hfar x hx, hw1 hfar y hy, sub_self, zero_smul, zero_add, one_smul]
      refine (hlip x hx y hy).trans ?_
      have h : d * ((3 : ℝ) ^ (-k) * H) = d * B * (3 : ℝ) ^ (-l) := by
        rw [hB, ← hpow, zpow_neg 3 l]
        field_simp
      rw [h]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hd]) hB0)
        (zpow_nonneg zero_le_three _)) hxy
    · have hH27 := hnear (by omega)
      have h1 : ‖(w x - w y) • j x‖ ≤ (3 : ℝ) ^ (-l) * dist x y * H := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hwlip x hx y hy) (hbounds x hx).1 (norm_nonneg _)
          (mul_nonneg (zpow_nonneg zero_le_three _) hxy)
      have h2 : ‖w y • (j x - j y)‖ ≤ d * ((3 : ℝ) ^ (-l) * H) * dist x y := by
        rw [norm_smul, Real.norm_of_nonneg (hw y hy).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hw y hy).2).trans ((hlip x hx y hy).trans ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) hH0) (Nat.cast_nonneg _)) hxy
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have h3 : (3 : ℝ) ^ (-l) * dist x y * H + d * ((3 : ℝ) ^ (-l) * H) * dist x y =
          (d + 1) * H * ((3 : ℝ) ^ (-l) * dist x y) := by ring
      have h4 : (d + 1) * H ≤ 27 * (9 * d + 1) * B := by
        refine (mul_le_mul_of_nonneg_left hH27 (by positivity)).trans ?_
        have : 0 ≤ (d : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        linarith only [this]
      rw [h3, mul_assoc _ ((3 : ℝ) ^ (-l))]
      exact mul_le_mul_of_nonneg_right h4 (mul_nonneg (zpow_nonneg zero_le_three _) hxy)

/-- `Ψ` as a sum over the shells of scales `l < k ≤ n`, off the exceptional set. -/
private theorem locEst_patchPsi_eq {ν : ℝ} {σbar : ℤ → ℝ} {W' : Set (Vec d)} {L' L n l : ℤ}
    {Q : TriadicCube d} (hQl : Q.scale = l) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (hlL : l + 2 ≤ L) (hLn : L ≤ n) {x : Vec d}
    (hx : x ∈ patch W' L') (ht : (l : ℝ) ≤ localScale W' L' x) (htL : localScale W' L' x ≤ L) :
    patchPsi ν σbar W' L' L n Q ω x =
      (σbar (l + 2) - interpDiffusivity σbar (localScale W' L' x)) • (1 : Mat d) +
        ∑ k ∈ Finset.Ioc l n,
          ((if l + 2 < k then
              volumeAverageMat (cube (cubeCenter Q) (l + 2)) (fun y ↦ ω k y) else 0) -
            (if k ≤ L then patchWeight k (localScale W' L' x) else 1) • ω k x) := by
  classical
  set t := localScale W' L' x with htdef
  set U := cube (cubeCenter Q) (l + 2) with hU
  -- the constant skew matrix
  have hskew : cubeSkew ν n Q ω =
      ∑ k ∈ Finset.Ioc l n, if l + 2 < k then volumeAverageMat U (fun y ↦ ω k y) else 0 := by
    have hfilter : (Finset.Ioc l n).filter (fun k ↦ l + 2 < k) = Finset.Ioc (l + 2) n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, hfilter, cubeSkew, hQl]
    simp only [coeffField_sub_coeffField hω (show l + 2 ≤ n by omega)]
    have hint : ∀ (k : ℤ) (a b : Fin d), IntegrableOn (fun y ↦ ω k y a b) U := by
      intro k a b
      have hc : Continuous fun y ↦ ω k y a b :=
        (continuous_apply b).comp ((continuous_apply a).comp (ω k).1.1.continuous)
      have hUb : Bornology.IsBounded U := by
        rw [hU, cube]
        exact (isBounded_openCubeSet _).vadd _
      exact (hc.continuousOn.integrableOn_compact hUb.isCompact_closure).mono_set subset_closure
    funext a b
    rw [Matrix.sum_apply]
    simp only [volumeAverageMat, volumeAverage, Matrix.sum_apply]
    rw [integral_finsetSum _ (fun k _ ↦ hint k a b), Finset.mul_sum]
  -- the modified field
  have hsplit : patchCoeffFine ν σbar W' L' L n ω x =
      interpDiffusivity σbar t • (1 : Mat d) +
        ∑ k ∈ Finset.Ioc l n, (if k ≤ L then patchWeight k t else 1) • ω k x := by
    have hfl : l ≤ ⌊t⌋ := Int.le_floor.2 ht
    have hfL : ⌊t⌋ ≤ L := (Int.floor_le_floor htL).trans_eq (Int.floor_intCast _)
    rw [patchCoeffFine, patchCoeff, ite_eq_left ⟨hω, hx⟩, coeffField_sub_coeffField hω hLn,
      ← htdef, add_assoc,
      ← Finset.Ioc_union_Ioc_eq_Ioc (show l ≤ L by omega) hLn,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    congr 2
    · refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.Ioc_subset_Ioc_left hfl) fun k hk hk' ↦ ?_)
      · rw [ite_eq_left (Finset.mem_Ioc.1 hk).2]
      · rw [Finset.mem_Ioc] at hk hk'
        have hkt : (k : ℝ) ≤ t :=
          le_trans (by exact_mod_cast (show k ≤ ⌊t⌋ by omega)) (Int.floor_le t)
        rw [ite_eq_left hk.2, patchWeight_of_le hkt, zero_smul]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (not_le.2 (Finset.mem_Ioc.1 hk).1), one_smul]
  rw [patchPsi, hskew, hsplit, hQl, Finset.sum_sub_distrib, sub_smul]
  abel

/-- **`(e.loc.field)`** (`12:121-123`). For `L ≤ n ≤ m`, on `9Q`, the matrix `Ψ` of cutoff `n`
(`Ψ_Q` at `n = L`, `Ψ_Q⁺` at `n = m`) is at most `C σ_Q E_Q`, and `3^l` times its Lipschitz
constant is at most `C σ_Q E_Q`. -/
theorem exists_patchPsi_bounds (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ (W' : Set (Vec d)) (L' L m : ℤ), L' < L → ∀ Q ∈ whitneyCubes W' L',
          ∀ n : ℤ, L ≤ n → n ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            let σQ := sigmaBar M (Q.scale + 2)
            let U := cube (cubeCenter Q) (Q.scale + 2)
            let E := patchSmoothSize γ (fun k ↦
              (Root.shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
            let Ψ := patchPsi M.nu (sigmaBar M) W' L' L n Q ω
            (∀ x ∈ U, ‖Ψ x‖ ≤ C * σQ * E) ∧
              LipschitzOnWith (C * σQ * E * (3 : ℝ) ^ (-Q.scale)).toNNReal Ψ U := by
  obtain ⟨Cs, γs, hCs, hγs, hinterp⟩ := exists_interpDiffusivity_patch_bounds d hc
  obtain ⟨Cr, γr, hCr, hγr, hroot⟩ := Root.sigmaBar_root_bounds d hc
  set A : ℝ := 27 * (9 * d + 1) with hA
  set K : ℝ := max Cs (A * (4 * (Real.sqrt cstar)⁻¹)) with hKdef
  have hK0 : 0 ≤ K := hCs.trans (le_max_left _ _)
  refine ⟨K, min (min γs γr) (1 / 4), hK0, lt_min (lt_min hγs hγr) (by norm_num), ?_⟩
  intro γ M hM hγ W' L' L m hL Q hQ n hLn hnm ω hω σQ U E Ψ
  have hb := hinterp γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) W' L' Q hQ
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  set l := Q.scale with hl
  have hlL' : l ≤ L' - 1 := whitney_scale_le hQ
  have hσ : ∀ a, 0 < sigmaBar M a := fun a ↦ (Annealed.sigmaBar M a).2
  have hσQ : 0 < σQ := hσ _
  set Msh : ℤ → ℝ := fun k ↦
    (Root.shellSize M.gamma k (cube (cubeCenter Q) (l + 3)) (ω k)).toReal with hMsh
  have hMsh0 : ∀ k, 0 ≤ Msh k := fun k ↦ ENNReal.toReal_nonneg
  obtain ⟨hmem, htlip⟩ := locEst_localScale hQ
  rw [← hl] at hmem htlip
  set t : Vec d → ℝ := localScale W' L' with htdef
  set w : ℤ → Vec d → ℝ := fun k x ↦ if k ≤ L then patchWeight k (t x) else 1 with hw
  have hterm := fun (k : ℤ) (hk : l < k) ↦ locEst_shellTerm M.gamma (ω k) (cubeCenter Q)
    (l := l) (k := k) hk (w k)
    (fun x _ ↦ by
      simp only [hw]
      split_ifs
      · exact patchWeight_mem_Icc _ _
      · exact ⟨zero_le_one, le_rfl⟩)
    (fun x hx y hy ↦ by
      simp only [hw]
      split_ifs
      · refine le_trans ?_ (htlip x hx y hy)
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
        refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
      · rw [sub_self, abs_zero]
        exact mul_nonneg (zpow_nonneg zero_le_three _) dist_nonneg)
    (fun hfar x hx ↦ by
      simp only [hw]
      split_ifs
      · have h1 : ((l + 4 : ℤ) : ℝ) ≤ k := by exact_mod_cast (show l + 4 ≤ k by omega)
        push_cast at h1
        exact patchWeight_of_add_one_le (by linarith only [(hmem x hx).2.2, h1])
      · rfl)
  -- the sum of the bounds of the shells
  set S := ∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(k - l)) * ((3 : ℝ) ^ (M.gamma * k) * Msh k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg zero_le_three _)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) (hMsh0 k))
  have hshell0 : ∀ a : ℤ, 0 ≤ shellSum M.gamma Msh l a := fun a ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (hMsh0 k)
  have hSle : S ≤ 4 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma * σQ *
      shellSum M.gamma Msh l m := by
    have hSeq : S = (3 : ℝ) ^ (M.gamma * l) * shellSum M.gamma Msh l n := by
      rw [hS, shellSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_intCast, ← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos,
        ← Real.rpow_add three_pos]
      congr 2
      push_cast
      ring
    have hmono : shellSum M.gamma Msh l n ≤ shellSum M.gamma Msh l m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hnm)
        fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (hMsh0 k)
    have hγr' : M.gamma ≤ γr := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h1 := (hroot M hcs hγr' l (l + 2) (by omega)).1
    have h2 := (hroot M hcs hγr' l (l + 2) (by omega)).2.1
    change (sigmaBar M l)⁻¹ * _ ≤ _ at h1
    change sigmaBar M l ≤ 2 * σQ at h2
    rw [inv_mul_le_iff₀ (hσ l)] at h1
    have h3 : (3 : ℝ) ^ (M.gamma * l) ≤
        4 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma * σQ := by
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
    rw [hSeq]
    exact mul_le_mul h3 hmono (hshell0 n) (by positivity)
  have hE : E = M.gamma * |Real.log M.gamma| ^ 2 +
      Real.sqrt M.gamma * shellSum M.gamma Msh l m := rfl
  have htotal : Cs * M.gamma * |Real.log M.gamma| ^ 2 * σQ + A * S ≤ K * σQ * E := by
    have h1 : Cs * M.gamma * |Real.log M.gamma| ^ 2 * σQ ≤
        K * σQ * (M.gamma * |Real.log M.gamma| ^ 2) := by
      refine le_trans (le_of_eq (show _ = Cs * σQ * (M.gamma * |Real.log M.gamma| ^ 2) by ring)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσQ.le)
        (by positivity)
    have h2 : A * S ≤ K * σQ * (Real.sqrt M.gamma * shellSum M.gamma Msh l m) := by
      refine (mul_le_mul_of_nonneg_left hSle (by positivity)).trans ?_
      refine le_trans (le_of_eq (show _ = A * (4 * (Real.sqrt cstar)⁻¹) * σQ *
        (Real.sqrt M.gamma * shellSum M.gamma Msh l m) by ring)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hσQ.le)
        (mul_nonneg (Real.sqrt_nonneg _) (hshell0 m))
    rw [hE, mul_add]
    exact add_le_add h1 h2
  have hrep : ∀ x ∈ U, Ψ x =
      (σQ - interpDiffusivity (sigmaBar M) (t x)) • (1 : Mat d) +
        ∑ k ∈ Finset.Ioc l n,
          ((if l + 2 < k then volumeAverageMat U (fun y ↦ ω k y) else 0) - w k x • ω k x) := by
    intro x hx
    have htL : t x ≤ L := (localScale_le (hmem x hx).1).trans (by exact_mod_cast hL.le)
    exact locEst_patchPsi_eq hl.symm hω (by omega) hLn (hmem x hx).1 (hmem x hx).2.1 htL
  have hone : ∀ a : ℝ, ‖a • (1 : Mat d)‖ ≤ |a| := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ((Matrix.norm_le_iff zero_le_one).2 fun i j ↦ ?_)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hsumB : ∀ f : ℤ → ℝ, (∀ k ∈ Finset.Ioc l n,
      f k = A * ((3 : ℝ) ^ (-(k - l)) * ((3 : ℝ) ^ (M.gamma * k) * Msh k))) →
      ∑ k ∈ Finset.Ioc l n, f k = A * S := fun f hf ↦ by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl hf
  refine ⟨fun x hx ↦ ?_, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · rw [hrep x hx]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((hone _).trans ?_)
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦
        (hterm k (Finset.mem_Ioc.1 hk).1).1 x hx).trans_eq (hsumB _ fun k _ ↦ rfl)))) htotal)
    rw [abs_sub_comm]
    exact (hb.1 x hx).1
  · have hE0 : 0 ≤ E := by
      rw [hE]
      exact add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (hshell0 m))
    have h3l : (0 : ℝ) ≤ (3 : ℝ) ^ (-l) := zpow_nonneg zero_le_three _
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (mul_nonneg hK0 hσQ.le) hE0) h3l),
      dist_eq_norm (Ψ x), hrep x hx, hrep y hy, add_sub_add_comm, ← sub_smul,
      ← Finset.sum_sub_distrib]
    have h1 : ‖((σQ - interpDiffusivity (sigmaBar M) (t x)) -
          (σQ - interpDiffusivity (sigmaBar M) (t y))) • (1 : Mat d)‖ ≤
        Cs * M.gamma * |Real.log M.gamma| ^ 2 * σQ * (3 : ℝ) ^ (-l) * dist x y := by
      refine (hone _).trans ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
      refine (hb.2.dist_le_mul x hx y hy).trans_eq ?_
      rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCs hγ0.le)
        (sq_nonneg _)) hσQ.le) h3l)]
    have h2 : ‖∑ k ∈ Finset.Ioc l n,
          (((if l + 2 < k then volumeAverageMat U (fun y ↦ ω k y) else 0) - w k x • ω k x) -
            ((if l + 2 < k then volumeAverageMat U (fun y ↦ ω k y) else 0) - w k y • ω k y))‖ ≤
        A * S * (3 : ℝ) ^ (-l) * dist x y := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦
        (hterm k (Finset.mem_Ioc.1 hk).1).2 x hx y hy).trans_eq ?_)
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsumB _ fun k _ ↦ rfl]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htotal h3l) dist_nonneg

end AnomalousScaling.LocalStability
