module

public import IntermittentField.Second.Local.Whole
public import IntermittentField.Second.Local.Field

import IntermittentField.Second.Local.Newton
import IntermittentField.Second.Repr.Main
import IntermittentField.Second.Spectrum.Basic
import IntermittentField.Second.Spectrum.Smooth

/-! # The profiles of one shell in the cube (`sections/10-second.tex:101-107, 126`)

By Lemma 13.2(ii) for the mark and the stationarity of `J`,
`𝖩_s(y) = 𝖩^∞_s(y - x) + ∫ 𝖧(w) ∇·𝖪_s(y - w) dw` (`soloc_J_repr`). Consequently
`𝖴^b_s = 𝓡(𝖩_s e_b)`: `𝖴_s ∈ C¹(D̄)` vanishes on `∂D`, `-Δ𝖴_s = ∇·𝖩_s`, and
`∂_a 𝖴^b_s = E[∂_a ψ^b_(s) L_(s)]` (`soloc_profiles`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d] {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- The bounds for the marked potential: `|L_(s)| ≤ C G`, `|ψ^b(y)|, |∇ψ^b(y)| ≤ C G` on `D`, with
`G ∈ L²`; and the bounds of the shell and of its derivative. -/
theorem soloc_moments (k e : Fin d) {s : ℝ} (hs0 : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (r : ℝ) :
    ∃ G : ShellField d → ℝ, MemLp G 2 μ₀ ∧ ∀ᵐ j ∂μ₀, 0 ≤ G j ∧ |soloc_L k e s x j| ≤ G j ∧
      (∀ (b : Fin d), ∀ y ∈ cube (0 : Vec d) 0,
        |shellResponseC1 (soloc_datum s b j) y| ≤ G j ∧
        ‖fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y‖ ≤ G j ∧
        |soloc_div s b j y| ≤ G j) ∧
      ∀ w : Vec d, ‖w‖ ≤ r → (∀ a b, |j (s⁻¹ • w) a b| ≤ G j) ∧
        (∀ (a b l : Fin d), |ShellField.deriv j (s⁻¹ • w) (basisVec l) a b| ≤ G j) ∧
        ∀ b, |soloc_div s b j w| ≤ G j := by
  obtain ⟨G, hG, h⟩ := soloc_dom M hs0 (max r 1)
  rw [hlaw] at hG h
  obtain ⟨C, hC0, hC⟩ := soloc_green d
  set K : ℝ := 1 + d * s⁻¹ + C * (d * s⁻¹) with hK
  have hds : 0 ≤ (d : ℝ) * s⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hs0.le)
  have hCds : 0 ≤ C * (d * s⁻¹) := mul_nonneg hC0 hds
  refine ⟨fun j ↦ K * G j, hG.const_mul K, ?_⟩
  filter_upwards [h] with j hj'
  obtain ⟨hG0, hj⟩ := hj'
  have h1 : G j ≤ K * G j := le_mul_of_one_le_left hG0 (by linarith)
  have h2 : (d : ℝ) * s⁻¹ * G j ≤ K * G j := mul_le_mul_of_nonneg_right (by linarith) hG0
  have h3 : C * (d * s⁻¹ * G j) ≤ K * G j := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hG0
  have hDr : ∀ y ∈ cube (0 : Vec d) 0, ‖y‖ ≤ max r 1 := fun y hy ↦ by
    rw [soloc_cube, mem_ball_zero_iff] at hy
    exact (show ‖y‖ ≤ 1 by linarith).trans (le_max_right _ _)
  have hpsi : ∀ (b : Fin d), ∀ y ∈ cube (0 : Vec d) 0,
      |shellResponseC1 (soloc_datum s b j) y| ≤ K * G j ∧
      ‖fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y‖ ≤ K * G j ∧
      |soloc_div s b j y| ≤ K * G j := by
    intro b y hy
    obtain ⟨hp, hp0⟩ := soloc_psi s b j
    have h4 := hC (soloc_datum s b j)
      ((soloc_datum_contDiff s b j).of_le one_le_two).contDiffOn (d * s⁻¹ * G j)
      (fun w hw ↦ (hj w (hDr w hw)).2.2 b) _ hp hp0 y hy
    exact ⟨h4.2.trans h3, h4.1.trans h3, ((hj y (hDr y hy)).2.2 b).trans h2⟩
  refine ⟨hG0.trans h1, ?_, hpsi, fun w hw ↦ ?_⟩
  · refine ((fderiv ℝ (shellResponseC1 (soloc_datum s e j)) x).le_opNorm _).trans ?_
    have h5 : ‖(Pi.single k 1 : Vec d)‖ ≤ 1 := by rw [Pi.norm_single]; simp
    exact (mul_le_of_le_one_right (norm_nonneg _) h5).trans (hpsi e x hx).2.1
  · obtain ⟨a1, a2, a3⟩ := hj w (hw.trans (le_max_left _ _))
    exact ⟨fun a b ↦ (a1 a b).trans h1, fun a b l ↦ (a2 a b l).trans h1,
      fun b ↦ (a3 b).trans h2⟩

omit [NeZero d] hlaw in
private theorem soloc_entry_aesm (s : ℝ) (y : Vec d) (a b : Fin d) (μ : Measure (ShellField d)) :
    AEStronglyMeasurable (fun j : ShellField d ↦ j (s⁻¹ • y) a b) μ :=
  (ShellField.measurable_eval_entry _ a b).aestronglyMeasurable

/-- The integrability of the three profiles. -/
theorem soloc_integrable (k e : Fin d) {s : ℝ} (hs0 : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    (∀ (y : Vec d) (a b : Fin d),
      Integrable (fun j : ShellField d ↦ j (s⁻¹ • y) a b * soloc_L k e s x j) μ₀) ∧
    ∀ (b : Fin d), ∀ y ∈ cube (0 : Vec d) 0,
      Integrable (fun j ↦ shellResponseC1 (soloc_datum s b j) y * soloc_L k e s x j) μ₀ ∧
      Integrable (fun j ↦ soloc_L k e s x j •
        fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y) μ₀ := by
  have hLm : AEStronglyMeasurable (soloc_L k e s x) μ₀ :=
    (soloc_L_continuous k e s hx).aestronglyMeasurable
  refine ⟨fun y a b ↦ ?_, fun b y hy ↦ ?_⟩
  · obtain ⟨G, hG, h⟩ := soloc_moments hlaw k e hs0 hx ‖y‖
    refine (hG.integrable_mul hG).mono' ((soloc_entry_aesm s y a b μ₀).mul hLm) ?_
    filter_upwards [h] with j hj'
    obtain ⟨hG0, hL, -, hj⟩ := hj'
    rw [norm_mul]
    exact mul_le_mul ((hj y le_rfl).1 a b) hL (norm_nonneg _) hG0
  · obtain ⟨G, hG, h⟩ := soloc_moments hlaw k e hs0 hx 0
    have hc := soloc_psi_continuous s b hy
    constructor
    · refine (hG.integrable_mul hG).mono' (hc.1.aestronglyMeasurable.mul hLm) ?_
      filter_upwards [h] with j hj'
      obtain ⟨hG0, hL, hj, -⟩ := hj'
      rw [norm_mul]
      exact mul_le_mul (hj b y hy).1 hL (norm_nonneg _) hG0
    · refine (hG.integrable_mul hG).mono' (hLm.smul hc.2.aestronglyMeasurable) ?_
      filter_upwards [h] with j hj'
      obtain ⟨hG0, hL, hj, -⟩ := hj'
      rw [norm_smul]
      exact mul_le_mul hL (hj b y hy).2.1 (norm_nonneg _) hG0

/-- `y ↦ 𝖩_s(y)_{ab}` is `C¹`, and its derivative is taken under the expectation. -/
theorem soloc_J_hasFDerivAt (k e : Fin d) {s : ℝ} (hs0 : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (a b : Fin d) (y : Vec d) :
    HasFDerivAt (fun y ↦ soloc_J μ₀ k e s x y a b)
      (∫ j, soloc_L k e s x j • (s⁻¹ • (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.comp
        (ShellField.deriv j (s⁻¹ • y))) ∂μ₀) y ∧
    Integrable (fun j ↦ soloc_L k e s x j •
      (s⁻¹ • (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.comp
        (ShellField.deriv j (s⁻¹ • y)))) μ₀ ∧
    Continuous fun y : Vec d ↦ ∫ j, soloc_L k e s x j •
      (s⁻¹ • (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.comp
        (ShellField.deriv j (s⁻¹ • y))) ∂μ₀ := by
  set E : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap with hE
  set D : Vec d → ShellField d → (Vec d →L[ℝ] ℝ) := fun y j ↦
    soloc_L k e s x j • (s⁻¹ • E.comp (ShellField.deriv j (s⁻¹ • y))) with hD
  have hLm : AEStronglyMeasurable (soloc_L k e s x) μ₀ :=
    (soloc_L_continuous k e s hx).aestronglyMeasurable
  have hDm : ∀ y, AEStronglyMeasurable (D y) μ₀ := by
    intro y
    have h1 : Continuous fun j : ShellField d ↦ E.comp (ShellField.deriv j (s⁻¹ • y)) :=
      continuous_const.clm_comp (ShellField.continuous_eval_deriv _)
    exact hLm.smul (h1.const_smul s⁻¹).aestronglyMeasurable
  have hDc : ∀ j, Continuous fun y ↦ D y j := by
    intro j
    have h1 : Continuous fun y : Vec d ↦ E.comp (ShellField.deriv j (s⁻¹ • y)) :=
      continuous_const.clm_comp ((ShellField.deriv j).continuous.comp (continuous_const_smul _))
    exact (h1.const_smul (s⁻¹ : ℝ)).const_smul (soloc_L k e s x j : ℝ)
  have key : ∀ y₀ : Vec d, ∃ B : ShellField d → ℝ, Integrable B μ₀ ∧
      ∀ᵐ j ∂μ₀, ∀ y ∈ ball y₀ 1, ‖D y j‖ ≤ B j := by
    intro y₀
    obtain ⟨G, hG, h⟩ := soloc_moments hlaw k e hs0 hx (‖y₀‖ + 1)
    refine ⟨fun j ↦ (d * s⁻¹) * (G j * G j), (hG.integrable_mul hG).const_mul _, ?_⟩
    filter_upwards [h] with j hj' y hy
    obtain ⟨hG0, hL, -, hj⟩ := hj'
    have hy' : ‖y‖ ≤ ‖y₀‖ + 1 := by
      rw [mem_ball_iff_norm] at hy
      have := norm_le_norm_add_norm_sub' y y₀
      linarith
    have h2 : ‖E.comp (ShellField.deriv j (s⁻¹ • y))‖ ≤ d * G j := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hG0) fun v ↦ ?_
      have hv : v = ∑ l, v l • basisVec l := by
        ext i; simp [basisVec, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ ↦ show ‖(E.comp (ShellField.deriv j (s⁻¹ • y)))
          (v l • basisVec l)‖ ≤ G j * ‖v‖ by
        rw [map_smul, norm_smul, mul_comm]
        exact mul_le_mul ((hj y hy').2.1 a b l) (norm_le_pi_norm v l) (norm_nonneg _) hG0).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    simp only [hD, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
    refine (mul_le_mul hL (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs0.le))
      (mul_nonneg (inv_nonneg.2 hs0.le) (norm_nonneg _)) hG0).trans_eq ?_
    ring
  have hDi : Integrable (D y) μ₀ := by
    obtain ⟨B, hBi, hB⟩ := key y
    refine hBi.mono' (hDm y) ?_
    filter_upwards [hB] with j hj
    exact hj y (mem_ball_self one_pos)
  refine ⟨?_, hDi, continuous_iff_continuousAt.2 fun y₀ ↦ ?_⟩
  · obtain ⟨B, hBi, hB⟩ := key y
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ₀)
      (F := fun y j ↦ j (s⁻¹ • y) a b * soloc_L k e s x j) (F' := D) (bound := B) (x₀ := y)
      (s := ball y 1) (ball_mem_nhds y one_pos)
      (Filter.Eventually.of_forall fun y ↦ (soloc_entry_aesm s y a b μ₀).mul hLm)
      ((soloc_integrable hlaw k e hs0 hx).1 y a b) (hDm y) hB hBi
      (Filter.Eventually.of_forall fun j z _ ↦
        (soloc_entry_hasFDerivAt s a b j z).mul_const (soloc_L k e s x j))
  · obtain ⟨B, hBi, hB⟩ := key y₀
    refine continuousAt_of_dominated (bound := B) (Filter.Eventually.of_forall hDm) ?_ hBi
      (Filter.Eventually.of_forall fun j ↦ (hDc j).continuousAt)
    filter_upwards [ball_mem_nhds y₀ one_pos] with y hy
    filter_upwards [hB] with j hj
    exact hj y hy

/-- The datum `𝖩_s e_b` is `C¹`, with `∇·(𝖩_s e_b) = E[∇·(J(·/s) e_b) L_(s)]`. -/
theorem soloc_J_datum (k e : Fin d) {s : ℝ} (hs0 : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (b : Fin d) :
    ContDiff ℝ 1 (fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) ∧
    ∀ y : Vec d, ∑ l, fderiv ℝ (fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) y (basisVec l) l =
      ∫ j, soloc_div s b j y * soloc_L k e s x j ∂μ₀ := by
  have e1 : ∀ l, (fun y ↦ (soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) l) =
      fun y ↦ soloc_J μ₀ k e s x y l b := by
    intro l
    funext y
    simp [Matrix.mulVec_single]
  have h := fun l y ↦ (soloc_J_hasFDerivAt hlaw k e hs0 hx l b y)
  have hC : ∀ l, ContDiff ℝ 1 fun y ↦ soloc_J μ₀ k e s x y l b := fun l ↦
    contDiff_one_iff_hasFDerivAt.2 ⟨_, (h l 0).2.2, fun y ↦ (h l y).1⟩
  refine ⟨contDiff_pi.2 fun l ↦ by rw [e1]; exact hC l, fun y ↦ ?_⟩
  have hd : ∀ l, DifferentiableAt ℝ (fun y ↦ (soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) l) y :=
    fun l ↦ by rw [e1]; exact (h l y).1.differentiableAt
  have hint : ∀ l, Integrable (fun j ↦ soloc_L k e s x j *
      (s⁻¹ * ShellField.deriv j (s⁻¹ • y) (basisVec l) l b)) μ₀ := by
    intro l
    obtain ⟨G, hG, hh⟩ := soloc_moments hlaw k e hs0 hx ‖y‖
    have hm : Continuous fun j : ShellField d ↦ ShellField.deriv j (s⁻¹ • y) (basisVec l) l b :=
      ((ShellField.continuous_eval_deriv (s⁻¹ • y)).clm_apply continuous_const).matrix_elem l b
    refine ((hG.integrable_mul hG).const_mul s⁻¹).mono'
      ((soloc_L_continuous k e s hx).mul (continuous_const.mul hm)).aestronglyMeasurable ?_
    filter_upwards [hh] with j hj'
    obtain ⟨hG0, hL, -, hj⟩ := hj'
    rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg hs0.le]
    refine (mul_le_mul hL (mul_le_mul_of_nonneg_left ((hj y le_rfl).2.1 l b l)
      (inv_nonneg.2 hs0.le)) (mul_nonneg (inv_nonneg.2 hs0.le) (abs_nonneg _)) hG0).trans_eq ?_
    simp only [Pi.mul_apply]
    ring
  have e2 : ∀ l, fderiv ℝ (fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1) y (basisVec l) l =
      ∫ j, soloc_L k e s x j * (s⁻¹ * ShellField.deriv j (s⁻¹ • y) (basisVec l) l b) ∂μ₀ := by
    intro l
    rw [fderiv_pi hd, ContinuousLinearMap.pi_apply, e1, (h l y).1.fderiv,
      ContinuousLinearMap.integral_apply (h l y).2.1]
    rfl
  simp only [e2]
  rw [← integral_finsetSum _ fun l _ ↦ hint l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun j ↦ ?_)
  simp only [soloc_div_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end IntermittentField
