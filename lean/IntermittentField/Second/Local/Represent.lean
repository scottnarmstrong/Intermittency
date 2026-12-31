module

public import IntermittentField.Second.Local.Profiles
public import IntermittentField.Second.Repr.Kernel

import IntermittentField.Second.Local.Newton
import IntermittentField.Second.Repr.Main
import IntermittentField.Second.Spectrum.Basic
import IntermittentField.Second.Spectrum.Smooth
import IntermittentField.Second.Green.Main
import IntermittentField.Frozen.shellResponseC1_eq
import AnomalousScaling.Exports.ShellPolish

/-! # The representation of the profiles in the cube (`sections/10-second.tex:101-107, 126`)

By Lemma 13.2(ii) for the mark and the stationarity of `J`,
`𝖩_s(y) = 𝖩^∞_s(y - x) + ∫ 𝖧(w) ∇·𝖪_s(y - w) dw` (`soloc_J_repr`). Moreover `𝖴^b_s = 𝓡(𝖩_s e_b)`:
`𝖴_s ∈ C¹(D̄)` vanishes on `∂D`, `-Δ𝖴_s = ∇·𝖩_s`, and `∂_a 𝖴^b_s = E[∂_a ψ^b_(s) L_(s)]`
(`soloc_profiles`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d] {M : ABKModel d} {μ₀ : Measure (ShellField d)}

omit [NeZero d] in
private theorem soloc_integrableOn_cube {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    IntegrableOn f (cube (0 : Vec d) 0) := by
  rw [soloc_cube]
  exact (hf.integrableOn_isCompact (isCompact_closedBall (0 : Vec d) (1 / 2))).mono_set
    ball_subset_closedBall

omit [NeZero d] in
/-- The expectation of the product of the mark's representation with a random variable
`X ∈ L²`: Fubini. -/
private theorem soloc_fubini (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (b : Fin d) (s : ℝ)
    {Φ : Vec d → ℝ} (hΦm : Measurable Φ) (hΦ : IntegrableOn Φ (cube (0 : Vec d) 0))
    {X : ShellField d → ℝ} (hXm : Measurable X) {G : ShellField d → ℝ} (hG : MemLp G 2 μ₀)
    (hb : ∀ᵐ j ∂μ₀, |X j| ≤ G j ∧ ∀ w ∈ cube (0 : Vec d) 0, |soloc_div s b j w| ≤ G j) :
    ∫ j, X j * (∫ w in cube (0 : Vec d) 0, Φ w * soloc_div s b j w) ∂μ₀ =
      ∫ w in cube (0 : Vec d) 0, Φ w * ∫ j, X j * soloc_div s b j w ∂μ₀ := by
  have : IsProbabilityMeasure μ₀ := by
    rw [← hlaw]; exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hI : Integrable (Function.uncurry fun (j : ShellField d) (w : Vec d) ↦
      X j * (Φ w * soloc_div s b j w)) (μ₀.prod (volume.restrict (cube (0 : Vec d) 0))) := by
    have h1 : Measurable fun q : ShellField d × Vec d ↦ soloc_div s b q.1 q.2 :=
      (soloc_div_continuous s b).measurable
    refine ((hG.integrable_mul hG).mul_prod hΦ.norm).mono'
      ((hXm.comp measurable_fst).mul ((hΦm.comp measurable_snd).mul h1)).aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂(μ₀.prod (volume.restrict (cube (0 : Vec d) 0))),
        |X q.1| ≤ G q.1 ∧ q.2 ∈ cube (0 : Vec d) 0 ∧
          ∀ w ∈ cube (0 : Vec d) 0, |soloc_div s b q.1 w| ≤ G q.1 := by
      have h2 : ∀ᵐ w ∂(volume.restrict (cube (0 : Vec d) 0)), w ∈ cube (0 : Vec d) 0 :=
        ae_restrict_mem (by rw [soloc_cube]; exact measurableSet_ball)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
        Measure.quasiMeasurePreserving_snd.ae h2] with q h3 h4
      exact ⟨h3.1, h4, h3.2⟩
    filter_upwards [hae] with q ⟨h1, h2, h3⟩
    have h4 := h3 q.2 h2
    have h5 : 0 ≤ G q.1 := (abs_nonneg _).trans h1
    simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, Pi.mul_apply]
    refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h5).trans_eq ?_
    ring
  simp only [← integral_const_mul]
  rw [integral_integral_swap hI]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  exact integral_congr_ae (Eventually.of_forall fun j ↦ by ring)

/-- `E[J_{ab}(y/s) ∇·(J(·/s) e)(w)] = ∇·𝖪_{ab,·e}((y - ·)/s)(w)`. -/
private theorem soloc_cov_div (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (k e : Fin d) {s : ℝ}
    (hs0 : 0 < s) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) (a b : Fin d) (y w : Vec d) :
    ∫ j, j (s⁻¹ • y) a b * soloc_div s e j w ∂μ₀ =
      ∑ l, fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l) := by
  have hX : AEStronglyMeasurable (fun j : ShellField d ↦ j (s⁻¹ • y) a b) μ₀ :=
    (ShellField.measurable_eval_entry _ a b).aestronglyMeasurable
  obtain ⟨G, hG, h⟩ := soloc_moments hlaw k e hs0 hx (‖y‖ + ‖w‖ + 1)
  have hGG : Integrable (fun j ↦ G j * G j) μ₀ := hG.integrable_mul hG
  set D : Fin d → Vec d → ShellField d → (Vec d →L[ℝ] ℝ) := fun l w' j ↦
    j (s⁻¹ • y) a b • (s⁻¹ • (Matrix.entryLinearMap ℝ ℝ l e).toContinuousLinearMap.comp
      (ShellField.deriv j (s⁻¹ • w'))) with hD
  have hDm : ∀ l w', AEStronglyMeasurable (D l w') μ₀ := by
    intro l w'
    have h1 : Continuous fun j : ShellField d ↦
        (Matrix.entryLinearMap ℝ ℝ l e).toContinuousLinearMap.comp
          (ShellField.deriv j (s⁻¹ • w')) :=
      continuous_const.clm_comp (ShellField.continuous_eval_deriv _)
    exact hX.smul (h1.const_smul (s⁻¹ : ℝ)).aestronglyMeasurable
  have hbound : ∀ l, ∀ᵐ j ∂μ₀, ∀ w' ∈ ball w 1, ‖D l w' j‖ ≤ (d * s⁻¹) * (G j * G j) := by
    intro l
    filter_upwards [h] with j hj1 w' hw'
    obtain ⟨hG0, -, -, hj⟩ := hj1
    have hw'' : ‖w'‖ ≤ ‖y‖ + ‖w‖ + 1 := by
      rw [mem_ball_iff_norm] at hw'
      have := norm_le_norm_add_norm_sub' w' w
      linarith [norm_nonneg y]
    have h1 := (hj y (by linarith [norm_nonneg w])).1 a b
    have h2 : ‖(Matrix.entryLinearMap ℝ ℝ l e).toContinuousLinearMap.comp
        (ShellField.deriv j (s⁻¹ • w'))‖ ≤ d * G j := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hG0) fun v ↦ ?_
      have hv : v = ∑ i, v i • basisVec i := by
        ext i; simp [basisVec, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ show
          ‖((Matrix.entryLinearMap ℝ ℝ l e).toContinuousLinearMap.comp
            (ShellField.deriv j (s⁻¹ • w'))) (v i • basisVec i)‖ ≤ G j * ‖v‖ by
        rw [map_smul, norm_smul, mul_comm]
        exact mul_le_mul ((hj w' hw'').2.1 l e i) (norm_le_pi_norm v i) (norm_nonneg _)
          hG0).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    simp only [hD, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
    rw [Real.norm_eq_abs]
    refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs0.le))
      (mul_nonneg (inv_nonneg.2 hs0.le) (norm_nonneg _)) hG0).trans_eq ?_
    ring
  have hDi : ∀ l, Integrable (D l w) μ₀ := by
    intro l
    refine (hGG.const_mul (d * s⁻¹)).mono' (hDm l w) ?_
    filter_upwards [hbound l] with j hj
    exact hj w (mem_ball_self one_pos)
  have hder : ∀ l, HasFDerivAt (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)))
      (∫ j, D l w j ∂μ₀) w := by
    intro l
    have hF : (fun w' ↦ ∫ j, j (s⁻¹ • y) a b * j (s⁻¹ • w') l e ∂μ₀) =
        fun w' ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w')) := by
      funext w'
      rw [sospec_cov_translate hlaw, smul_sub]
    rw [← hF]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ₀)
      (F := fun w' j ↦ j (s⁻¹ • y) a b * j (s⁻¹ • w') l e) (F' := D l)
      (bound := fun j ↦ (d * s⁻¹) * (G j * G j)) (x₀ := w) (s := ball w 1)
      (ball_mem_nhds w one_pos)
      (Eventually.of_forall fun w' ↦ hX.mul
        (ShellField.measurable_eval_entry _ l e).aestronglyMeasurable)
      (sospec_integrable_mul hlaw _ _ a b l e) (hDm l w) (hbound l) (hGG.const_mul _)
      (Eventually.of_forall fun j w' _ ↦ ?_)
    exact (soloc_entry_hasFDerivAt s l e j w').const_mul (j (s⁻¹ • y) a b)
  have happ : ∀ l, fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l) =
      ∫ j, j (s⁻¹ • y) a b * (s⁻¹ * ShellField.deriv j (s⁻¹ • w) (basisVec l) l e) ∂μ₀ := by
    intro l
    rw [(hder l).fderiv, ContinuousLinearMap.integral_apply (hDi l)]
    rfl
  have hint : ∀ l, Integrable (fun j ↦ j (s⁻¹ • y) a b *
      (s⁻¹ * ShellField.deriv j (s⁻¹ • w) (basisVec l) l e)) μ₀ := fun l ↦
    ((hDi l).apply_continuousLinearMap (basisVec l)).congr (Eventually.of_forall fun _ ↦ rfl)
  simp only [happ]
  rw [← integral_finsetSum _ fun l _ ↦ hint l]
  refine integral_congr_ae (Eventually.of_forall fun j ↦ ?_)
  simp only [soloc_div_eq, Finset.mul_sum]

/-- `𝖩_s(y) = 𝖩^∞_s(y - x) + ∫ 𝖧(w) ∇·𝖪_s(y - w) dw`, with `𝖧` the harmonic corrector of
Lemma 13.2(ii) at `x`. -/
theorem soloc_J_repr (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (hs : PointRangeDependence M)
    (hR : IsRotationInvariant M) (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) {H : Vec d → ℝ} (hHc : Continuous H)
    (hH0 : ∀ w ∉ cube (0 : Vec d) 0, H w = -sorepr_kernel k x w)
    (hHrep : ∀ F : Vec d → Vec d, ContDiffOn ℝ 1 F (closure (cube (0 : Vec d) 0)) →
      ∀ g : Vec d → ℝ, IsShellResponseC1 F g →
        fderiv ℝ g x (basisVec k) = ∫ w in cube (0 : Vec d) 0,
          (sorepr_kernel k x w + H w) * ∑ i, fderiv ℝ F w (basisVec i) i)
    (y : Vec d) (a b : Fin d) :
    soloc_J μ₀ k e s x y a b = soloc_Jinf μ₀ hd k e s (y - x) a b +
      ∫ w, H w * ∑ l, fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l) := by
  set g : Vec d → ℝ := fun w ↦
    ∑ l, fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l) with hg
  have hNli := sorepr_kernel_locallyIntegrable (by omega : 0 < d) k x
  have hNm : Measurable (sorepr_kernel k x) := by
    have h1 : Continuous fun w : Vec d ↦ (WithLp.toLp 2 (w - x) : EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)
    exact (EuclideanSpace.proj k).continuous.measurable.comp
      (SpontaneousStochasticity.Newton.newton_kernel_measurable.comp h1.measurable)
  have hHi : LocallyIntegrable H volume := hHc.locallyIntegrable
  have hΦ : IntegrableOn (fun w ↦ sorepr_kernel k x w + H w) (cube (0 : Vec d) 0) :=
    soloc_integrableOn_cube (hNli.add hHi)
  have h1 : soloc_J μ₀ k e s x y a b =
      ∫ w in cube (0 : Vec d) 0, (sorepr_kernel k x w + H w) * g w := by
    obtain ⟨G, hG, h⟩ := soloc_moments hlaw k e hs0 hx ‖y‖
    have hL : ∀ j : ShellField d, soloc_L k e s x j = ∫ w in cube (0 : Vec d) 0,
        (sorepr_kernel k x w + H w) * soloc_div s e j w := fun j ↦
      hHrep (soloc_datum s e j) ((soloc_datum_contDiff s e j).of_le one_le_two).contDiffOn _
        (soloc_psi s e j).1
    change ∫ j, j (s⁻¹ • y) a b * soloc_L k e s x j ∂μ₀ = _
    simp only [hL]
    rw [soloc_fubini hlaw e s (Φ := fun w ↦ sorepr_kernel k x w + H w)
      (hNm.add hHc.measurable) hΦ (ShellField.measurable_eval_entry _ a b) hG]
    · exact integral_congr_ae (Eventually.of_forall fun w ↦ by
        simp only [soloc_cov_div hlaw k e hs0 hx a b y w, hg])
    filter_upwards [h] with j hj1
    obtain ⟨_, _, hj, hj'⟩ := hj1
    exact ⟨(hj' y le_rfl).1 a b, fun w hw ↦ (hj e w hw).2.2⟩
  have hGs : ∀ l, HasCompactSupport fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) := fun l ↦
    (sospec_K_compactSupport hlaw hs a b l e).comp_homeomorph
      ((Homeomorph.subLeft y).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs0.ne')))
  have hGc : ∀ l, ContDiff ℝ 1 fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) := fun l ↦
    ((sospec_K_contDiff hlaw a b l e).of_le one_le_two).comp
      ((contDiff_const.sub contDiff_id).const_smul _)
  have hgc : Continuous g := continuous_finsetSum _ fun l _ ↦
    ((hGc l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs : HasCompactSupport g := by
    have h2 : HasCompactSupport (∑ l, fun w ↦
        fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l)) :=
      Finset.sum_induction _ HasCompactSupport (fun _ _ ↦ HasCompactSupport.add)
        HasCompactSupport.zero fun l _ ↦ (hGs l).fderiv_apply ℝ _
    have e1 : (∑ l, fun w ↦
        fderiv ℝ (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (basisVec l)) = g :=
      funext fun w ↦ by simp [hg]
    rwa [e1] at h2
  have hNg : Integrable fun w ↦ sorepr_kernel k x w * g w := by
    simpa only [smul_eq_mul, mul_comm] using
      hNli.integrable_smul_left_of_hasCompactSupport hgc hgs
  have hHg : Integrable fun w ↦ H w * g w :=
    (hHc.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
  have hN : ∫ w, sorepr_kernel k x w * g w = soloc_Jinf μ₀ hd k e s (y - x) a b := by
    rw [← soloc_newton hlaw hs hR hd k e hs0 x y a b]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have : ∀ l : Fin d, (basisVec l : Vec d) = Pi.single l 1 := fun l ↦ by
      funext i; simp [basisVec, Pi.single_apply]
    simp only [hg, this]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    rw [hH0 w hw, add_neg_cancel, zero_mul]]
  simp only [add_mul]
  rw [integral_add hNg hHg, hN]

/-- **The profiles in the cube.** `𝖴^b_s` is the `C¹(D̄)` representative of `𝓡(𝖩_s e_b)`: it vanishes
outside `D`, `-Δ𝖴_s = ∇·𝖩_s`, and `(𝖶_s)_{ab} = E[∂_a ψ^b_(s) L_(s)]` in `D`. -/
theorem soloc_profiles (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (k e : Fin d) {s : ℝ}
    (hs0 : 0 < s) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) (b : Fin d) :
    IsShellResponseC1 (fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1)
        (fun y ↦ soloc_U μ₀ k e s x y b) ∧
      (∀ y ∉ cube (0 : Vec d) 0, soloc_U μ₀ k e s x y b = 0) ∧
      ∀ y ∈ cube (0 : Vec d) 0, ∀ a : Fin d, soloc_W μ₀ k e s x y a b =
        ∫ j, soloc_L k e s x j *
          fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y (Pi.single a 1) ∂μ₀ := by
  set E : Vec d → Vec d := fun y ↦ soloc_J μ₀ k e s x y *ᵥ Pi.single b 1 with hE
  obtain ⟨hEc, hEdiv⟩ := soloc_J_datum hlaw k e hs0 hx b
  obtain ⟨G, hG, hG0⟩ := sogreen_c1 (F := E) hEc.contDiffOn
  set v : Vec d → ℝ := fun y ↦ soloc_U μ₀ k e s x y b with hv
  have hv0 : ∀ y ∉ cube (0 : Vec d) 0, v y = 0 := by
    intro y hy
    change ∫ j, shellResponseC1 (soloc_datum s b j) y * soloc_L k e s x j ∂μ₀ = 0
    simp only [(soloc_psi s b _).2 y hy, zero_mul, integral_zero]
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := soloc_cube
  have hDo : IsOpen (cube (0 : Vec d) 0) := hD ▸ isOpen_ball
  obtain ⟨Gm, hGm, hm⟩ := soloc_moments hlaw k e hs0 hx 0
  have hGG : Integrable (fun j ↦ Gm j * Gm j) μ₀ := hGm.integrable_mul hGm
  have hLm : AEStronglyMeasurable (soloc_L k e s x) μ₀ :=
    (soloc_L_continuous k e s hx).aestronglyMeasurable
  have hder : ∀ y ∈ cube (0 : Vec d) 0, HasFDerivAt v
      (∫ j, soloc_L k e s x j • fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y ∂μ₀) y := by
    intro y hy
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ₀)
      (F := fun y j ↦ shellResponseC1 (soloc_datum s b j) y * soloc_L k e s x j)
      (F' := fun y j ↦ soloc_L k e s x j • fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y)
      (bound := fun j ↦ Gm j * Gm j) (x₀ := y) (s := cube (0 : Vec d) 0) (hDo.mem_nhds hy)
      ?_ ((soloc_integrable hlaw k e hs0 hx).2 b y hy).1
      ((soloc_integrable hlaw k e hs0 hx).2 b y hy).2.aestronglyMeasurable ?_ hGG ?_
    · filter_upwards [hDo.mem_nhds hy] with z hz
      exact ((soloc_integrable hlaw k e hs0 hx).2 b z hz).1.aestronglyMeasurable
    · filter_upwards [hm] with j hj1 z hz
      obtain ⟨hG0', hL, hj, _⟩ := hj1
      rw [norm_smul]
      exact mul_le_mul hL (hj b z hz).2.1 (norm_nonneg _) hG0'
    · refine Eventually.of_forall fun j z hz ↦ ?_
      have h1 : DifferentiableAt ℝ (shellResponseC1 (soloc_datum s b j)) z :=
        ((soloc_psi s b j).1.1.differentiableOn one_ne_zero).differentiableAt
          (mem_of_superset (hDo.mem_nhds hz) subset_closure)
      exact h1.hasFDerivAt.mul_const (soloc_L k e s x j)
  have hpartial : ∀ y ∈ cube (0 : Vec d) 0, ∀ a : Fin d,
      ∫ j, soloc_L k e s x j *
        fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y (basisVec a) ∂μ₀ =
      fderiv ℝ G y (basisVec a) := by
    intro y hy a
    obtain ⟨H, ⟨L, hHL⟩, -, -, -, hrep⟩ := sorepr_formula a hy
    have hNli := sorepr_kernel_locallyIntegrable (Nat.pos_of_ne_zero (NeZero.ne d)) a y
    have hNm : Measurable (sorepr_kernel a y) := by
      have h1 : Continuous fun w : Vec d ↦ (WithLp.toLp 2 (w - y) : EuclideanSpace ℝ (Fin d)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)
      exact (EuclideanSpace.proj a).continuous.measurable.comp
        (SpontaneousStochasticity.Newton.newton_kernel_measurable.comp h1.measurable)
    have hΦ : IntegrableOn (fun w ↦ sorepr_kernel a y w + H w) (cube (0 : Vec d) 0) :=
      soloc_integrableOn_cube (hNli.add hHL.continuous.locallyIntegrable)
    have h1 : ∀ j : ShellField d, fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y (basisVec a) =
        ∫ w in cube (0 : Vec d) 0, (sorepr_kernel a y w + H w) * soloc_div s b j w := fun j ↦
      hrep (soloc_datum s b j) ((soloc_datum_contDiff s b j).of_le one_le_two).contDiffOn _
        (soloc_psi s b j).1
    simp only [h1]
    rw [soloc_fubini hlaw b s (Φ := fun w ↦ sorepr_kernel a y w + H w)
      (hNm.add hHL.continuous.measurable) hΦ (soloc_L_continuous k e s hx).measurable hGm,
      hrep E hEc.contDiffOn G hG]
    · refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only [hE, hEdiv, mul_comm (soloc_L k e s x _)]
    filter_upwards [hm] with j hj1
    obtain ⟨_, hL, hj, _⟩ := hj1
    exact ⟨hL, fun w hw ↦ (hj b w hw).2.2⟩
  have hGd : ∀ y ∈ cube (0 : Vec d) 0, DifferentiableAt ℝ G y := fun y hy ↦
    (hG.1.differentiableOn one_ne_zero).differentiableAt
      (mem_of_superset (hDo.mem_nhds hy) subset_closure)
  have hfd : ∀ y ∈ cube (0 : Vec d) 0, fderiv ℝ v y = fderiv ℝ G y := by
    intro y hy
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a ↦ LinearMap.ext_ring ?_)
    have hb : (Pi.single a 1 : Vec d) = basisVec a := by
      funext i; simp [basisVec, Pi.single_apply]
    change fderiv ℝ v y (Pi.single a 1) = fderiv ℝ G y (Pi.single a 1)
    rw [hb, (hder y hy).fderiv,
      ContinuousLinearMap.integral_apply ((soloc_integrable hlaw k e hs0 hx).2 b y hy).2,
      ← hpartial y hy a]
    rfl
  have hvG : v = G := by
    have hvc : ContinuousOn v (closure (cube (0 : Vec d) 0)) := by
      refine continuousOn_of_dominated (bound := fun j ↦ Gm j * Gm j) (fun z _ ↦ ?_) (fun z _ ↦ ?_)
        hGG ?_
      · by_cases hz : z ∈ cube (0 : Vec d) 0
        · exact ((soloc_integrable hlaw k e hs0 hx).2 b z hz).1.aestronglyMeasurable
        · simp only [(soloc_psi s b _).2 z hz, zero_mul]
          exact aestronglyMeasurable_const
      · filter_upwards [hm] with j hj1
        obtain ⟨hG0', hL, hj, _⟩ := hj1
        rw [norm_mul]
        refine mul_le_mul ?_ hL (norm_nonneg _) hG0'
        by_cases hz : z ∈ cube (0 : Vec d) 0
        · exact (hj b z hz).1
        · rw [(soloc_psi s b j).2 z hz, norm_zero]
          exact hG0'
      · exact Eventually.of_forall fun j ↦
          (soloc_psi s b j).1.1.continuousOn.mul continuousOn_const
    set i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    set z : Vec d := Pi.single i₀ (1 / 2) with hz
    have hzn : ‖z‖ = 1 / 2 := by rw [hz, Pi.norm_single]; norm_num
    have hzD : z ∉ cube (0 : Vec d) 0 := by
      rw [hD, mem_ball_zero_iff, hzn]
      exact lt_irrefl _
    have hzc : z ∈ closure (cube (0 : Vec d) 0) := by
      rw [hD, closure_ball _ (by norm_num), mem_closedBall_zero_iff, hzn]
    have h0D : (0 : Vec d) ∈ cube (0 : Vec d) 0 := by
      rw [hD]; exact mem_ball_self (by norm_num)
    have hconst : EqOn (fun y ↦ v y - G y) (fun _ ↦ v 0 - G 0) (cube (0 : Vec d) 0) := by
      intro y hy
      have h1 : ∀ y ∈ cube (0 : Vec d) 0, HasFDerivAt (fun y ↦ v y - G y)
          (0 : Vec d →L[ℝ] ℝ) y := by
        intro y hy
        have := (hder y hy).fun_sub (hGd y hy).hasFDerivAt
        rw [← (hder y hy).fderiv, hfd y hy, sub_self] at this
        exact this
      refine (show Convex ℝ (cube (0 : Vec d) 0) from hD ▸ convex_ball _ _)
        |>.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun y hy ↦ (h1 y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_) hy h0D
      rw [fderivWithin_of_isOpen hDo hy, (h1 y hy).fderiv]
    have hcl : EqOn (fun y ↦ v y - G y) (fun _ ↦ v 0 - G 0) (closure (cube (0 : Vec d) 0)) :=
      hconst.of_subset_closure (hvc.sub hG.1.continuousOn) continuousOn_const subset_closure
        Subset.rfl
    have hc0 : v 0 - G 0 = 0 := by
      have := hcl hzc
      simp only at this
      rw [← this, hv0 z hzD, hG0 z hzD, sub_zero]
    funext y
    by_cases hy : y ∈ cube (0 : Vec d) 0
    · have := hconst hy
      simp only [hc0] at this
      exact sub_eq_zero.1 this
    · rw [hv0 y hy, hG0 y hy]
  refine ⟨hvG ▸ hG, hv0, fun y hy a ↦ ?_⟩
  have hb : (Pi.single a 1 : Vec d) = basisVec a := by
    funext i; simp [basisVec, Pi.single_apply]
  change fderiv ℝ v y (Pi.single a 1) = _
  rw [hfd y hy, hb]
  exact (hpartial y hy a).symm

end IntermittentField
