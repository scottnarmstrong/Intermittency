module

public import QuenchedIntermittency.Ext.Flat.GaussianSupport
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import SpontaneousStochasticity.Gaussian.Field.ShellField

/-! # Projected Gaussian support for global C² remainders

A cutoff equal to one near the closed cube preserves the three restricted jets.
Normalized mollifiers approximate those jets in the sup norm, and the skew
projection preserves the error bounds.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise Convolution Pointwise Topology

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private theorem qiflat_exists_compact_with_restriction (h : ShellField d) :
    ∃ g : ShellField d, HasCompactSupport g.val.1 ∧ restrictShell g = restrictShell h := by
  let χ : ContDiffBump (0 : Vec d) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : Vec d → Mat d := fun x ↦ χ x • h x
  have hf : ContDiff ℝ 2 f := χ.contDiff.smul h.contDiff_two
  have hskew (x : Vec d) (i j : Fin d) : f x i j = -f x j i := by
    change χ x * h x i j = -(χ x * h x j i)
    rw [h.skew_entry x i j, mul_neg]
  let g := SpontaneousStochasticity.Gaussian.shellFieldOfContDiff f hf hskew
  have he (x : Metric.closedBall (0 : Vec d) (1 / 2)) : f =ᶠ[𝓝 x.val] (⇑h.val.1) := by
    have hx : x.val ∈ Metric.ball (0 : Vec d) 1 :=
      Metric.closedBall_subset_ball (by norm_num) x.property
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (congrArg (· • h y) (χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))).trans
      (one_smul ℝ (h y))
  have h₁ (x : Vec d) : fderiv ℝ (⇑h.val.1) x = h.deriv x := (h.hasFDerivAt x).fderiv
  have h₂ (x : Vec d) : fderiv ℝ (fderiv ℝ (⇑h.val.1)) x = h.secondDeriv x := by
    rw [funext h₁]
    exact (h.deriv_hasFDerivAt x).fderiv
  have hv : ⇑g.val.1 = f := funext fun x ↦
    SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_apply hf hskew x
  refine ⟨g, hv.symm ▸ χ.hasCompactSupport.smul_right, ?_⟩
  apply Subtype.ext
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_)
    (Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_))
  · exact congrArg (matEntries d) ((congrFun hv x.val).trans (he x).eq_of_nhds)
  · exact congrArg (derivEntries d)
      ((SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_deriv hf hskew x).trans
        ((he x).fderiv_eq.trans (h₁ x.val)))
  · exact congrArg (fun L l m ↦ derivEntries d (L (Pi.single m 1)) l)
      ((SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_secondDeriv hf hskew x).trans
        ((he x).fderiv.fderiv_eq.trans (h₂ x.val)))

private theorem qiflat_restriction_norm_sub_le {s g : ShellField d} {δ : ℝ} (hδ : 0 ≤ δ)
    (b₀ : ∀ x : Vec d, ‖s x - g x‖ ≤ δ)
    (b₁ : ∀ x : Vec d, ‖s.deriv x - g.deriv x‖ ≤ δ)
    (b₂ : ∀ x : Vec d, ‖s.secondDeriv x - g.secondDeriv x‖ ≤ δ) :
    ‖restrictShell s - restrictShell g‖ ≤ δ := by
  let J := restrictShellTriple s - restrictShellTriple g
  change max ‖J.1‖ (max ‖J.2.1‖ ‖J.2.2‖) ≤ δ
  have hb (l : Fin d) : ‖(Pi.single l 1 : Vec d)‖ ≤ 1 := by simp [Pi.norm_single]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (ContinuousMap.norm_le _ hδ).2 fun x ↦ b₀ x
  · refine (ContinuousMap.norm_le _ hδ).2 fun x ↦ (pi_norm_le_iff_of_nonneg hδ).2 fun l ↦ ?_
    change ‖(s.deriv x.val - g.deriv x.val) (Pi.single l 1)‖ ≤ δ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hb l) |>.trans (b₁ x))
  · refine (ContinuousMap.norm_le _ hδ).2 fun x ↦ (pi_norm_le_iff_of_nonneg hδ).2 fun l ↦
      (pi_norm_le_iff_of_nonneg hδ).2 fun m ↦ ?_
    change ‖(s.secondDeriv x.val - g.secondDeriv x.val) (Pi.single m 1) (Pi.single l 1)‖ ≤ δ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hb l)).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hb m)).trans (b₂ x))))

private theorem qiflat_norm_bump_integral_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [hE : CompleteSpace E]
    (χ : ContDiffBump (0 : Vec d)) {g : Vec d → E} (hg : Continuous g) {x : Vec d} {δ : ℝ}
    (h : ∀ y ∈ Metric.ball x χ.rOut, dist (g y) (g x) ≤ δ) :
    ‖(∫ y, χ.normed volume y • g (x - y)) - g x‖ ≤ δ :=
  (dist_eq_norm _ _).symm.trans_le
    (χ.dist_normed_convolution_le (μ := volume) hg.aestronglyMeasurable h)

private theorem qiflat_exists_smooth_compact_restriction_close (g : ShellField d)
    (hgc : HasCompactSupport g.val.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ShellField d, ContDiff ℝ (⊤ : ℕ∞) s.val.1 ∧ HasCompactSupport s.val.1 ∧
      ‖restrictShell s - restrictShell g‖ < ε := by
  let hMat : CompleteSpace (Mat d) := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  let hFirst : CompleteSpace (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.instCompleteSpace
  let hSecond : CompleteSpace (Vec d →L[ℝ] Vec d →L[ℝ] Mat d) :=
    @ContinuousLinearMap.instCompleteSpace ℝ ℝ _ _ (RingHom.id ℝ) (Vec d)
      (Vec d →L[ℝ] Mat d) _ _ _ _ _ inferInstance inferInstance inferInstance _ _
      (@IsBoundedSMul.continuousSMul ℝ (Vec d →L[ℝ] Mat d) _ _ _ _ _
        (ShellField.instIsBoundedSMulDerivCarrier d)) hFirst
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hg₁ : fderiv ℝ (⇑g.val.1) = g.deriv := funext fun x ↦ (g.hasFDerivAt x).fderiv
  have hg₂ : fderiv ℝ (⇑g.deriv) = g.secondDeriv := funext fun x ↦ (g.deriv_hasFDerivAt x).fderiv
  have hc₁ : HasCompactSupport g.deriv := hg₁ ▸ hgc.fderiv ℝ
  have hc₂ : HasCompactSupport g.secondDeriv := hg₂ ▸ hc₁.fderiv ℝ
  obtain ⟨r₀, hr₀, H₀⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous g.val.1.continuous) δ hδ
  obtain ⟨r₁, hr₁, H₁⟩ := Metric.uniformContinuous_iff.1
    (hc₁.uniformContinuous_of_continuous g.deriv.continuous) δ hδ
  obtain ⟨r₂, hr₂, H₂⟩ := Metric.uniformContinuous_iff.1
    (hc₂.uniformContinuous_of_continuous g.secondDeriv.continuous) δ hδ
  let r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  let χ : ContDiffBump (0 : Vec d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ := χ.normed (volume : Measure (Vec d))
  let F : Vec d → Mat d := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g.val.1
  have hρ : LocallyIntegrable ρ := χ.continuous_normed.locallyIntegrable
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    χ.hasCompactSupport_normed.contDiff_convolution_left _ χ.contDiff_normed
      g.val.1.continuous.locallyIntegrable
  have hFc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport_normed.isCompact.add hgc.isCompact)
      ((support_convolution_subset _).trans (add_subset_add subset_closure subset_closure))
  let tr : Mat d →L[ℝ] Mat d :=
    ⟨(Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap, continuous_id.matrix_transpose⟩
  let A : Mat d →L[ℝ] Mat d := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ - tr)
  let A₁ : (Vec d →L[ℝ] Mat d) →L[ℝ] (Vec d →L[ℝ] Mat d) := A.postcomp (Vec d)
  let A₂ (D : Vec d →L[ℝ] Vec d →L[ℝ] Mat d) := A₁.comp D
  have hA (M : Mat d) : ‖A M‖ ≤ ‖M‖ := by
    change ‖(2 : ℝ)⁻¹ • (M - M.transpose)‖ ≤ ‖M‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (‖M‖ + ‖M.transpose‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ‖M‖ := by rw [Matrix.norm_transpose]; ring
  have hA₁ (D : Vec d →L[ℝ] Mat d) : ‖A₁ D‖ ≤ ‖D‖ :=
    (A₁ D).opNorm_le_bound (norm_nonneg _) fun v ↦ (hA (D v)).trans (D.le_opNorm v)
  have hA₂ (D : Vec d →L[ℝ] Vec d →L[ℝ] Mat d) : ‖A₂ D‖ ≤ ‖D‖ :=
    (A₂ D).opNorm_le_bound (norm_nonneg _) fun v ↦ (hA₁ (D v)).trans (D.le_opNorm v)
  have hAg : (fun x ↦ A (g x)) = (⇑g.val.1) := by
    funext x
    ext i j
    change (2 : ℝ)⁻¹ * (g x i j - g x j i) = g x i j
    rw [g.skew_entry x j i]
    ring
  have chain {f : Vec d → Mat d} (hf : Differentiable ℝ f) :
      fderiv ℝ (fun x ↦ A (f x)) = fun x ↦ A₁ (fderiv ℝ f x) :=
    funext fun x ↦ (A.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  have chain₂ {f : Vec d → Vec d →L[ℝ] Mat d} (hf : Differentiable ℝ f) :
      fderiv ℝ (fun x ↦ A₁ (f x)) = fun x ↦ A₂ (fderiv ℝ f x) :=
    funext fun x ↦ (A₁.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  have hgd := g.contDiff_two.differentiable (by norm_num)
  have hgd₁ := (g.contDiff_two.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hAg₁ : (fun x ↦ A₁ (g.deriv x)) = ⇑g.deriv := by
    rw [← hg₁, ← chain hgd, hAg]
  have hAg₂ : (fun x ↦ A₂ (g.secondDeriv x)) = ⇑g.secondDeriv := by
    rw [← hg₂, ← chain₂ (hg₁ ▸ hgd₁), hAg₁]
  let G := fun x ↦ A (F x)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := A.contDiff.comp hF
  have hGskew (x : Vec d) (i j : Fin d) : G x i j = -G x j i := by
    change (2 : ℝ)⁻¹ * (F x i j - F x j i) = -((2 : ℝ)⁻¹ * (F x j i - F x i j))
    ring
  let s := SpontaneousStochasticity.Gaussian.shellFieldOfContDiff G (hG.of_le (by simp)) hGskew
  have e₁ : fderiv ℝ F = fun x ↦ ∫ y, ρ y • g.deriv (x - y) := by
    funext x
    rw [← hg₁]
    exact (hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ
      (g.contDiff_two.of_le (by norm_num)) x).fderiv
  have e₂ (x : Vec d) : fderiv ℝ (fderiv ℝ F) x = ∫ y, ρ y • g.secondDeriv (x - y) := by
    rw [e₁, ← hg₂]
    exact (hc₁.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ
      (hg₁ ▸ g.contDiff_two.fderiv_right (by norm_num)) x).fderiv
  have b₀ (x : Vec d) : ‖F x - g x‖ ≤ δ :=
    qiflat_norm_bump_integral_sub_le (hE := hMat) χ g.val.1.continuous fun y hy ↦
      (H₀ ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _))).le
  have b₁ (x : Vec d) : ‖fderiv ℝ F x - g.deriv x‖ ≤ δ := by
    rw [e₁]
    exact qiflat_norm_bump_integral_sub_le (hE := hFirst) χ g.deriv.continuous fun y hy ↦
      (H₁ ((Metric.mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  have b₂ (x : Vec d) : dist (fderiv ℝ (fderiv ℝ F) x) (g.secondDeriv x) ≤ δ := by
    rw [e₂ x]
    apply (dist_eq_norm _ _).trans_le
    exact qiflat_norm_bump_integral_sub_le (hE := hSecond) χ g.secondDeriv.continuous fun y hy ↦
      (H₂ ((Metric.mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hval : ⇑s.val.1 = G := funext fun x ↦
    SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_apply _ _ x
  have hG₁ : fderiv ℝ G = fun x ↦ A₁ (fderiv ℝ F x) := chain (hF.differentiable (by simp))
  have hG₂ : fderiv ℝ (fderiv ℝ G) = fun x ↦ A₂ (fderiv ℝ (fderiv ℝ F) x) :=
    hG₁ ▸ chain₂ ((hF.fderiv_right (m := 1) (by simp)).differentiable (by norm_num))
  refine ⟨s, hval.symm ▸ hG, hval.symm ▸ hFc.comp_left A.map_zero,
    lt_of_le_of_lt (qiflat_restriction_norm_sub_le hδ.le ?_ ?_ ?_) (half_lt_self hε)⟩
  · intro x
    rw [congrFun hval x]
    change ‖A (F x) - g x‖ ≤ δ
    rw [← congrFun hAg x, ← A.map_sub]
    exact (hA _).trans (b₀ x)
  · intro x
    rw [SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_deriv, hG₁, ← congrFun hAg₁ x,
      ← A₁.map_sub]
    exact (hA₁ _).trans (b₁ x)
  · intro x
    have hs := (SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_secondDeriv
      (hG.of_le (by simp)) hGskew x).trans (congrFun hG₂ x)
    rw [hs, ← congrFun hAg₂ x]
    have bound (D E : Vec d →L[ℝ] Vec d →L[ℝ] Mat d) :
        ‖A₂ D - A₂ E‖ ≤ dist D E :=
      (congrArg norm (ContinuousLinearMap.comp_sub A₁ D E).symm).trans_le
        ((hA₂ (D - E)).trans_eq (dist_eq_norm D E).symm)
    exact (bound _ _).trans (b₂ x)

/-- The support of the projected Gaussian top-shell law contains the restriction
class of every global C² skew field. -/
theorem qiflat_restrictShell_mem_projected_topShell_support
    (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG)
    (Mg : ABKModel d) (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    (hg : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    {L : ℕ} (hL : 0 < L) (h : ShellField d) :
    let π := (divergenceKernel d).mkQL
    π (restrictShell h) ∈ (Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))).support := by
  intro π
  obtain ⟨g, hgC, hgR⟩ := qiflat_exists_compact_with_restriction h
  rw [← hgR]
  let S := (Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))).support
  change π (restrictShell g) ∈ S
  have hc : IsClosed S := Measure.isClosed_support
  apply hc.closure_eq ▸ (Metric.mem_closure_iff (s := S)).2
  intro ε hε
  obtain ⟨s, hs, hsC, hclose⟩ := qiflat_exists_smooth_compact_restriction_close g hgC hε
  refine ⟨π (restrictShell s),
    (qiflat_projected_topShell_gaussian hd γ cG hcG Mg hMg hRg hg hL).2.2 s hs hsC, ?_⟩
  rw [dist_comm, dist_eq_norm, ← π.map_sub]
  exact (Submodule.Quotient.norm_mk_le (S := divergenceKernel d) _).trans_lt hclose

end QuenchedIntermittency.Flat
