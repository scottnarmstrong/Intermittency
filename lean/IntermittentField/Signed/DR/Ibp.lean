module

public import IntermittentField.Signed.DR.Abstract
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for the mollified flux

`sections/07-inviscid.tex:219-225`. If `T = (T_l)_l` is a divergence-free vector of bounded functionals on `H^s` test
functions in `O`, `χ` a cutoff and `u` continuous, then for small `ε`
`∫ χ S_ε T · ∇ S_ε u dx = -∑_l T_l (S_ε (S_ε u ∂_lχ))` (`sgdr_ibp`), where `S_ε T (x)_l = T_l (ρ_ε(x - ·))`. The proof
is Fubini (`sgmol_apply_sgmolS`), the Leibniz rule for `∂_l(χ S_ε u)`, `S_ε ∂_l = ∂_l S_ε` (`sgmol_grad_comm`) and
`∑_l T_l ∂_l f = 0` for `f = S_ε (χ S_ε u)`.
-/

public section

namespace IntermittentField

open MeasureTheory Metric Filter Topology SpontaneousStochasticity Homogenization

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `S_ε` is additive on continuous compactly supported functions. -/
theorem sgdr_sgmolS_add {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1) {ε : ℝ}
    (hε : 0 < ε) {f g : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : sgmolS ρ ε (f + g) = sgmolS ρ ε f + sgmolS ρ ε g := by
  have hneg : sgmolS ρ ε (-g) = -sgmolS ρ ε g := by
    funext x; simp [sgmolS, integral_neg]
  have := sgmolS_sub ρ hρ hsupp hε hf hfc hg.neg hgc.neg
  rw [sub_neg_eq_add, hneg, sub_neg_eq_add] at this
  exact this

/-- Integration by parts `∫ (∂_l F) φ = -∫ F ∂_lφ` for smooth functions, one of them compactly supported. -/
private theorem sgdr_weak {F φ : E → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport F) (l : Fin d) :
    ∫ y, fderiv ℝ F y (EuclideanSpace.single l 1) * φ y = -∫ y, F y * fderiv ℝ φ y (EuclideanSpace.single l 1) := by
  have h1 : Continuous fun y ↦ fderiv ℝ F y (EuclideanSpace.single l 1) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous fun y ↦ fderiv ℝ φ y (EuclideanSpace.single l 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E)) (f := F) (g := φ)
    (v := EuclideanSpace.single l 1)
    ((h1.mul hφ.continuous).integrable_of_hasCompactSupport ?_)
    ((hF.continuous.mul h2).integrable_of_hasCompactSupport hc.mul_right)
    ((hF.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ ↦ hF.differentiable (by simp) x) (fun x _ ↦ hφ.differentiable (by simp) x)
  · linarith
  · exact (hc.fderiv_apply ℝ _).mul_right

/-- **Integration by parts** (07:219-225): for `ε` with `B(x, ε) ⊆ O` on an open `W ⊇ tsupport χ`,
`∫ χ ∑_l T_l(ρ_ε(x - ·)) ∂_l S_ε u dx = -∑_l T_l (S_ε (S_ε u ∂_lχ))`, if `∑_l T_l ∂_l f = 0` on test functions. -/
theorem sgdr_ibp {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} {T : Fin d → (E → ℝ) → ℝ}
    (hT : ∀ l, SgmolBounded s O (T l))
    (hdiv : ∀ f ∈ SgmolTest O, ∑ l, T l (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) = 0)
    {ε : ℝ} (hε : 0 < ε) {W : Set E} (hW : IsOpen W) (hWO : ∀ x ∈ W, ball x ε ⊆ O)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W)
    {u : E → ℝ} (hu : Continuous u) :
    Integrable (fun x ↦ χ x * ∑ l, T l (fun y ↦ sgmolRho ρ ε (x - y)) *
      fderiv ℝ (sgmolS ρ ε u) x (EuclideanSpace.single l 1)) volume ∧
    ∫ x, χ x * ∑ l, T l (fun y ↦ sgmolRho ρ ε (x - y)) * fderiv ℝ (sgmolS ρ ε u) x (EuclideanSpace.single l 1) =
      -∑ l, T l (sgmolS ρ ε fun x ↦ sgmolS ρ ε u x * fderiv ℝ χ x (EuclideanSpace.single l 1)) := by
  set w := sgmolS ρ ε u with hwdef
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := sgmol_contDiff_sgmolS hρ hsupp hε hu.locallyIntegrable
  set dχ : Fin d → E → ℝ := fun l x ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) with hdχ
  set dw : Fin d → E → ℝ := fun l x ↦ fderiv ℝ w x (EuclideanSpace.single l 1) with hdw
  have hdχc l : Continuous (dχ l) := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdwc l : Continuous (dw l) := (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  set F : E → ℝ := fun x ↦ χ x * w x with hF
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F := hχ.mul hw
  have hFc : HasCompactSupport F := hχc.mul_right
  have hFt : tsupport F ⊆ tsupport χ := tsupport_mul_subset_left
  set h : Fin d → E → ℝ := fun l x ↦ χ x * dw l x with hh
  set g : Fin d → E → ℝ := fun l x ↦ w x * dχ l x with hg
  have hhc l : Continuous (h l) := hχ.continuous.mul (hdwc l)
  have hgc l : Continuous (g l) := hw.continuous.mul (hdχc l)
  have hhk l : HasCompactSupport (h l) := hχc.mul_right
  have hgk l : HasCompactSupport (g l) := (hχc.fderiv_apply ℝ _).mul_left
  have hht l : tsupport (h l) ⊆ tsupport χ := tsupport_mul_subset_left
  have hgt l : tsupport (g l) ⊆ tsupport χ :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ _)
  have hsum : ∀ l, h l + g l = fun x ↦ fderiv ℝ F x (EuclideanSpace.single l 1) := fun l ↦ by
    funext x
    simp only [Pi.add_apply, hF, hh, hg, hdw, hdχ]
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  -- Fubini
  have hfub l : ∫ x, T l (fun y ↦ sgmolRho ρ ε (x - y)) * h l x = T l (sgmolS ρ ε (h l)) :=
    (sgmol_apply_sgmolS hρ heven hsupp (hT l) hε (hhc l) (hhk l) fun x hx ↦ hWO x (hχW (hht l hx))).symm
  have hint l : Integrable (fun x ↦ T l (fun y ↦ sgmolRho ρ ε (x - y)) * h l x) volume := by
    have hV := (sgmol_contDiff_apply hρ heven hsupp (hT l) hε hW hWO).1.continuousOn
    have hK : IsCompact (tsupport χ) := hχc.isCompact
    have hc : ContinuousOn (fun x ↦ T l (fun y ↦ sgmolRho ρ ε (x - y)) * h l x) (tsupport χ) :=
      (hV.mono hχW).mul (hhc l).continuousOn
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport χ) ?_).1 (hc.integrableOn_compact hK)
    exact (Function.support_mul_subset_right _ _).trans ((subset_tsupport _).trans (hht l))
  have hfun : (fun x ↦ χ x * ∑ l, T l (fun y ↦ sgmolRho ρ ε (x - y)) * fderiv ℝ w x (EuclideanSpace.single l 1)) =
      fun x ↦ ∑ l, T l (fun y ↦ sgmolRho ρ ε (x - y)) * h l x := by
    funext x
    simp only [hh, hdw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hlhs : (∫ x, χ x * ∑ l, T l (fun y ↦ sgmolRho ρ ε (x - y)) * fderiv ℝ w x (EuclideanSpace.single l 1)) =
      ∑ l, T l (sgmolS ρ ε (h l)) := by
    rw [hfun, integral_finsetSum _ fun l _ ↦ hint l]
    exact Finset.sum_congr rfl fun l _ ↦ hfub l
  have hFO : sgmolS ρ ε F ∈ SgmolTest O :=
    sgmolS_mem hρ hsupp hε hFd.continuous hFc fun x hx ↦ hWO x (hχW (hFt hx))
  have hSh l : sgmolS ρ ε (h l) ∈ SgmolTest O :=
    sgmolS_mem hρ hsupp hε (hhc l) (hhk l) fun x hx ↦ hWO x (hχW (hht l hx))
  have hSg l : sgmolS ρ ε (g l) ∈ SgmolTest O :=
    sgmolS_mem hρ hsupp hε (hgc l) (hgk l) fun x hx ↦ hWO x (hχW (hgt l hx))
  have hadd l : T l (sgmolS ρ ε (h l)) + T l (sgmolS ρ ε (g l)) =
      T l (fun y ↦ fderiv ℝ (sgmolS ρ ε F) y (EuclideanSpace.single l 1)) := by
    have e : (fun y ↦ fderiv ℝ (sgmolS ρ ε F) y (EuclideanSpace.single l 1)) =
        (1 : ℝ) • sgmolS ρ ε (h l) + (1 : ℝ) • sgmolS ρ ε (g l) := by
      funext y
      have := (sgmol_grad_comm hρ hsupp hε (O := Set.univ) (u := F)
        (g := fun y ↦ fderiv ℝ F y (EuclideanSpace.single l 1)) hFd.continuous.locallyIntegrable
        (EuclideanSpace.single l 1) (fun φ hφ ↦ sgdr_weak hFd hφ.1 hFc l) (x := y) (Set.subset_univ _)).2
      rw [this, ← hsum l, sgdr_sgmolS_add hρ hsupp hε (hhc l) (hhk l) (hgc l) (hgk l)]
      simp
    rw [e]
    have := (hT l).1 _ (hSh l) _ (hSg l) 1 1
    simpa using this.symm
  have hz := hdiv _ hFO
  have : ∑ l, T l (sgmolS ρ ε (h l)) + ∑ l, T l (sgmolS ρ ε (g l)) = 0 := by
    rw [← Finset.sum_add_distrib, ← hz]
    exact Finset.sum_congr rfl fun l _ ↦ hadd l
  refine ⟨by rw [hfun]; exact integrable_finsetSum _ fun l _ ↦ hint l, ?_⟩
  rw [hlhs]
  linarith

end IntermittentField
