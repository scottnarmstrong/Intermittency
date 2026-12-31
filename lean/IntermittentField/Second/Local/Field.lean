module

public import IntermittentField.Second.Local.Defs

import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Second.Frac.Energy
import IntermittentField.Second.Green.Main
import IntermittentField.Second.Spectrum.Cov
import IntermittentField.Frozen.shellResponseC1_eq

/-! # The potentials of the random datum `J(·/s) e_b`

For every shell `j`, `ψ^b_(s) = shellResponseC1 (soloc_datum s b j)` is the `C¹(D̄)` representative of
`𝓡(J(·/s) e_b)`; it depends continuously on `j`, and it is bounded together with its gradient by the
supremum of `∇·(J(·/s) e_b)` (`sections/10-second.tex:105-106`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

open SpontaneousStochasticity in
theorem soloc_cube : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := by
  rw [sofrac_cube_eq]
  ext w
  simp only [openCube, mem_univ_pi, mem_Ioo, Pi.zero_apply, zero_sub, zero_add,
    mem_ball_zero_iff, pi_norm_lt_iff (show (0 : ℝ) < 1 / 2 by norm_num), Real.norm_eq_abs,
    abs_lt]

theorem soloc_datum_contDiff (s : ℝ) (b : Fin d) (j : ShellField d) :
    ContDiff ℝ 2 (soloc_datum s b j) := by
  have h : ContDiff ℝ 2 (fun w : Vec d ↦ j (s⁻¹ • w)) :=
    (ShellField.contDiff_two j).comp (contDiff_const_smul _)
  refine contDiff_pi.2 fun l ↦ ?_
  have e : (fun w ↦ soloc_datum s b j w l) = fun w ↦ j (s⁻¹ • w) l b := by
    funext w
    simp [soloc_datum, Matrix.mulVec_single]
  rw [e]
  exact (contDiff_pi.1 (contDiff_pi.1 h l)) b

/-- The datum `∇·(J(·/s) e_b)`. -/
@[expose] noncomputable def soloc_div (s : ℝ) (b : Fin d) (j : ShellField d) (w : Vec d) : ℝ :=
  ∑ l, fderiv ℝ (soloc_datum s b j) w (basisVec l) l

theorem soloc_entry_hasFDerivAt (s : ℝ) (a b : Fin d) (j : ShellField d) (w : Vec d) :
    HasFDerivAt (fun w : Vec d ↦ j (s⁻¹ • w) a b)
      (s⁻¹ • (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.comp
        (ShellField.deriv j (s⁻¹ • w))) w := by
  have h := (((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp (s⁻¹ • w)
    (ShellField.hasFDerivAt j (s⁻¹ • w)))).comp w ((hasFDerivAt_id w).const_smul s⁻¹)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
      (ShellField.deriv j (s⁻¹ • w) (s⁻¹ • v)) = s⁻¹ •
    (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap (ShellField.deriv j (s⁻¹ • w) v)
  rw [map_smul, map_smul]
theorem soloc_div_eq (s : ℝ) (b : Fin d) (j : ShellField d) (w : Vec d) :
    soloc_div s b j w = ∑ l, s⁻¹ * ShellField.deriv j (s⁻¹ • w) (basisVec l) l b := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have e : ∀ i, (fun w ↦ soloc_datum s b j w i) = fun w ↦ j (s⁻¹ • w) i b := by
    intro i
    funext w
    simp [soloc_datum, Matrix.mulVec_single]
  have hd : ∀ i, DifferentiableAt ℝ (fun w ↦ soloc_datum s b j w i) w := fun i ↦ by
    rw [e]; exact (soloc_entry_hasFDerivAt s i b j w).differentiableAt
  rw [fderiv_pi hd, ContinuousLinearMap.pi_apply, e, (soloc_entry_hasFDerivAt s l b j w).fderiv]
  rfl

/-- `(j, w) ↦ ∇·(J(·/s) e_b)(w)` is continuous. -/
theorem soloc_div_continuous (s : ℝ) (b : Fin d) :
    Continuous fun q : ShellField d × Vec d ↦ soloc_div s b q.1 q.2 := by
  have h1 : Continuous fun q : ShellField d × Vec d ↦ (ShellField.deriv q.1, s⁻¹ • q.2) :=
    (show Continuous (fun j : ShellField d ↦ ShellField.deriv j) from
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_fst
      |>.prodMk (continuous_snd.const_smul s⁻¹)
  have hD : Continuous fun q : ShellField d × Vec d ↦ ShellField.deriv q.1 (s⁻¹ • q.2) :=
    ContinuousEval.continuous_eval.comp h1
  have e : (fun q : ShellField d × Vec d ↦ soloc_div s b q.1 q.2) = fun q ↦
      ∑ l, s⁻¹ * ShellField.deriv q.1 (s⁻¹ • q.2) (basisVec l) l b :=
    funext fun q ↦ soloc_div_eq s b q.1 q.2
  rw [e]
  refine continuous_finsetSum _ fun l _ ↦ continuous_const.mul ?_
  exact (hD.clm_apply continuous_const).matrix_elem l b

variable [NeZero d]

/-- `ψ^b_(s)` is the `C¹(D̄)` representative of `𝓡(J(·/s) e_b)`, and vanishes outside `D`. -/
theorem soloc_psi (s : ℝ) (b : Fin d) (j : ShellField d) :
    IsShellResponseC1 (soloc_datum s b j) (shellResponseC1 (soloc_datum s b j)) ∧
      ∀ w ∉ cube (0 : Vec d) 0, shellResponseC1 (soloc_datum s b j) w = 0 := by
  obtain ⟨g, hg, h0⟩ := sogreen_c1 (F := soloc_datum s b j)
    ((soloc_datum_contDiff s b j).of_le one_le_two).contDiffOn
  rw [shellResponseC1_eq hg]
  exact ⟨hg, h0⟩

/-- The bounds of `𝓡F` and of its gradient by `sup |∇·F|`, for the representative vanishing off
`D`. -/
theorem soloc_green (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d,
    ContDiffOn ℝ 1 F (closure (cube (0 : Vec d) 0)) → ∀ M : ℝ,
    (∀ x ∈ cube (0 : Vec d) 0, |∑ i, fderiv ℝ F x (basisVec i) i| ≤ M) →
    ∀ g : Vec d → ℝ, IsShellResponseC1 F g → (∀ w ∉ cube (0 : Vec d) 0, g w = 0) →
      ∀ y ∈ cube (0 : Vec d) 0, ‖fderiv ℝ g y‖ ≤ C * M ∧ |g y| ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := sogreen_bound d
  refine ⟨C, hC0, fun F hF M hM g hg h0 y hy ↦ ?_⟩
  have hder := (hC F hF M hM g hg).1
  refine ⟨hder y hy, ?_⟩
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hCM : 0 ≤ C * M := (norm_nonneg _).trans (hder y hy)
  have hlip : LipschitzOnWith (C * M).toNNReal g (cube (0 : Vec d) 0) := by
    have hg1 := hg.1
    rw [hD] at hder hg1 ⊢
    refine (convex_ball (0 : Vec d) (1 / 2)).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun w hw ↦ ?_) fun w hw ↦ ?_
    · exact ((hg1.differentiableOn one_ne_zero).differentiableAt
        (mem_of_superset (isOpen_ball.mem_nhds hw) subset_closure))
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hCM]
      exact hder w hw
  set z : Vec d := Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 / 2) with hz
  have hzn : ‖z‖ = 1 / 2 := by rw [hz, Pi.norm_single]; norm_num
  have hzD : z ∉ cube (0 : Vec d) 0 := by
    rw [hD, mem_ball_zero_iff, hzn]
    exact lt_irrefl _
  have hzc : z ∈ closure (cube (0 : Vec d) 0) := by
    rw [hD, closure_ball _ (by norm_num), mem_closedBall_zero_iff, hzn]
  have h := (hlip.closure hg.1.continuousOn).dist_le_mul y (subset_closure hy) z hzc
  rw [h0 z hzD, Real.dist_0_eq_abs, Real.coe_toNNReal _ hCM] at h
  refine h.trans (mul_le_of_le_one_right hCM ?_)
  rw [dist_eq_norm]
  rw [hD, mem_ball_zero_iff] at hy
  exact (norm_sub_le _ _).trans (by linarith)

/-- `ψ^b_(s)(y)` and `∇ψ^b_(s)(y)`, `y ∈ D`, depend continuously on the shell. -/
theorem soloc_psi_continuous (s : ℝ) (b : Fin d) {y : Vec d} (hy : y ∈ cube (0 : Vec d) 0) :
    Continuous (fun j : ShellField d ↦ shellResponseC1 (soloc_datum s b j) y) ∧
      Continuous fun j : ShellField d ↦ fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y := by
  obtain ⟨C, hC0, hC⟩ := soloc_green d
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hcl : IsCompact (closure (cube (0 : Vec d) 0)) := by
    rw [hD]; exact isBounded_ball.isCompact_closure
  have hmem : MemLp (fun _ : Vec d ↦ (0 : ℝ)) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    MemLp.zero
  have hF : ∀ j : ShellField d, MemLp (soloc_datum s b j) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun j ↦
    sodir_memLp_of_continuous (soloc_datum_contDiff s b j).continuous
  have key : ∀ j₀ : ShellField d, ∀ ε > 0, ∀ᶠ j in 𝓝 j₀,
      ‖fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y -
        fderiv ℝ (shellResponseC1 (soloc_datum s b j₀)) y‖ ≤ C * ε ∧
      |shellResponseC1 (soloc_datum s b j) y - shellResponseC1 (soloc_datum s b j₀) y| ≤ C * ε := by
    intro j₀ ε hε
    have hev : ∀ᶠ j in 𝓝 j₀, ∀ w ∈ closure (cube (0 : Vec d) 0),
        |soloc_div s b j w - soloc_div s b j₀ w| ≤ ε := by
      refine hcl.eventually_forall_of_forall_eventually fun w _ ↦ ?_
      have hc : Continuous fun q : ShellField d × Vec d ↦
          |soloc_div s b q.1 q.2 - soloc_div s b j₀ q.2| :=
        ((soloc_div_continuous s b).sub ((soloc_div_continuous s b).comp
          (continuous_const.prodMk continuous_snd))).abs
      refine (hc.tendsto (j₀, w)).eventually (Iic_mem_nhds ?_)
      simpa using hε
    filter_upwards [hev] with j hj
    obtain ⟨h1, h10⟩ := soloc_psi s b j
    obtain ⟨h2, h20⟩ := soloc_psi s b j₀
    set g := shellResponseC1 (soloc_datum s b j) with hg
    set g₀ := shellResponseC1 (soloc_datum s b j₀) with hg₀
    set F : Vec d → Vec d := fun w ↦ soloc_datum s b j w + (-1 : ℝ) • soloc_datum s b j₀ w with hFd
    have hFC : ContDiff ℝ 1 F := ((soloc_datum_contDiff s b j).add
      ((soloc_datum_contDiff s b j₀).const_smul (-1 : ℝ))).of_le one_le_two
    have hdiff : IsShellResponseC1 F (fun w ↦ g w - g₀ w) := by
      refine ⟨h1.1.sub h2.1, ?_, fun w hw ↦ by simp only [h1.2.2 w hw, h2.2.2 w hw, sub_zero]⟩
      have hm : MemLp (fun w ↦ (-1 : ℝ) • soloc_datum s b j₀ w) 2
          (volume.restrict (cube (0 : Vec d) 0)) := (hF j₀).const_smul (-1 : ℝ)
      have e1 : sodirR F =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun w ↦
          sodirR (soloc_datum s b j) w + sodirR (fun w ↦ (-1 : ℝ) • soloc_datum s b j₀ w) w :=
        sodirR_add (hF j) hm
      have e2 := sodirR_smul (-1 : ℝ) (hF j₀)
      change _ =ᵐ[_] sodirR F
      filter_upwards [e1, e2, h1.2.1, h2.2.1] with w a1 a2 a3 a4
      change g w = sodirR (soloc_datum s b j) w at a3
      change g₀ w = sodirR (soloc_datum s b j₀) w at a4
      rw [a1, a2, a3, a4, smul_eq_mul]
      ring
    have hdiv : ∀ w ∈ cube (0 : Vec d) 0, |∑ i, fderiv ℝ F w (basisVec i) i| ≤ ε := by
      intro w hw
      have hd1 : ∀ j : ShellField d, DifferentiableAt ℝ (soloc_datum s b j) w := fun j ↦
        (soloc_datum_contDiff s b j).differentiable two_ne_zero w
      have e : ∑ i, fderiv ℝ F w (basisVec i) i = soloc_div s b j w - soloc_div s b j₀ w := by
        rw [soloc_div, soloc_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hFd, fderiv_fun_add (hd1 j) ((hd1 j₀).fun_const_smul (-1 : ℝ)),
          fderiv_fun_const_smul (hd1 j₀)]
        simp [sub_eq_add_neg]
      rw [e]
      exact hj w (subset_closure hw)
    obtain ⟨b1, b2⟩ := hC F hFC.contDiffOn ε hdiv _ hdiff
      (fun w hw ↦ by simp only [h10 w hw, h20 w hw, sub_zero]) y hy
    have hnhds : closure (cube (0 : Vec d) 0) ∈ 𝓝 y := by
      refine mem_of_superset ?_ subset_closure
      rw [hD] at hy ⊢
      exact isOpen_ball.mem_nhds hy
    rw [fderiv_fun_sub ((h1.1.differentiableOn one_ne_zero).differentiableAt hnhds)
      ((h2.1.differentiableOn one_ne_zero).differentiableAt hnhds)] at b1
    exact ⟨b1, b2⟩
  have hlim : ∀ ε > 0, ∃ δ > 0, C * δ < ε := fun ε hε ↦ by
    refine ⟨ε / (C + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  constructor
  · refine continuous_iff_continuousAt.2 fun j₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hlim ε hε
    filter_upwards [key j₀ δ hδ] with j hj
    exact (Real.dist_eq _ _).trans_lt (hj.2.trans_lt h)
  · refine continuous_iff_continuousAt.2 fun j₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hlim ε hε
    filter_upwards [key j₀ δ hδ] with j hj
    exact (dist_eq_norm _ _).trans_lt (hj.1.trans_lt h)

theorem soloc_L_continuous (k e : Fin d) (s : ℝ) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    Continuous (soloc_L k e s x) :=
  (soloc_psi_continuous s e hx).2.clm_apply continuous_const

omit [NeZero d] in
/-- A square-integrable bound for the shell and its derivative at the scale `s`, in the ball of
radius `r`. -/
theorem soloc_dom (M : ABKModel d) {s : ℝ} (hs0 : 0 < s) (r : ℝ) :
    ∃ G : ShellField d → ℝ, MemLp G 2 (M.P.toMeasure.map fun ω ↦ ω 0) ∧
      ∀ᵐ j ∂(M.P.toMeasure.map fun ω ↦ ω 0), 0 ≤ G j ∧ ∀ w : Vec d, ‖w‖ ≤ r →
        (∀ a b, |j (s⁻¹ • w) a b| ≤ G j) ∧
        (∀ (a b l : Fin d), |ShellField.deriv j (s⁻¹ • w) (basisVec l) a b| ≤ G j) ∧
        (∀ b, |soloc_div s b j w| ≤ (d * s⁻¹) * G j) := by
  obtain ⟨G, hG, h⟩ := sospec_dominator M (s⁻¹ * r)
  refine ⟨fun j ↦ |G j|, hG.abs, ?_⟩
  filter_upwards [h] with j hj
  refine ⟨abs_nonneg _, fun w hw ↦ ?_⟩
  have hw' : ‖s⁻¹ • w‖ ≤ s⁻¹ * r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hs0.le)
  obtain ⟨h0, h1, -⟩ := hj _ hw'
  have hv : ∀ l : Fin d, Book.Ch02.vecNorm (basisVec l : Vec d) ≤ 1 := fun l ↦ by
    have : (basisVec l : Vec d) = Pi.single l 1 := by
      funext i; simp [basisVec, Pi.single_apply]
    rw [this]
    unfold Book.Ch02.vecNorm
    simp
  have hder : ∀ (a b l : Fin d), |ShellField.deriv j (s⁻¹ • w) (basisVec l) a b| ≤ |G j| :=
    fun a b l ↦ (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans
      ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ (hv l)).trans
        (h1.trans (le_abs_self _)))
  refine ⟨fun a b ↦ (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans
    (h0.trans (le_abs_self _)), hder, fun b ↦ ?_⟩
  rw [soloc_div_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ ↦ show |s⁻¹ * ShellField.deriv j (s⁻¹ • w) (basisVec l) l b| ≤
    s⁻¹ * |G j| by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs0)]
      exact mul_le_mul_of_nonneg_left (hder l b l) (inv_nonneg.2 hs0.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end IntermittentField
