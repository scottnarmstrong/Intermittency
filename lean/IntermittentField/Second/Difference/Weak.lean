module

public import IntermittentField.Frozen.Defs.compositionPotential
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Second.Pathwise.Equation
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Interior.Regularity
import IntermittentField.Second.Dirichlet.Skew
import IntermittentField.Second.H10.Weak

/-! # The two weak identities behind (e.F.difference)

`sections/10-second.tex:88-89`. For `C²` matrix fields `J`, `K`, a vector `e` and a test function
`φ ∈ C_c^∞(D)`:

* `sdiff_flux`: for antisymmetric `J`, `∫_D J ∇v_K · ∇φ = -∫_D φ (∇·J) · ∇v_K`, with
  `v_K = shellResponseC1 (K e)`; by (e.second.skew) this is the weak equation of `z₀₁`;
* `sdiff_comp`: the weak form of `-Δz_c = b₁ · ∇v_{0,e} - 2 ∑ ∂_lψ₁^a ∂_l∂_a v_{0,e} + ψ₁ · ∇(b₀·e)`
  for `z_c = ψ₁ · ∇v_{0,e}`. All integrations by parts are against compactly supported functions
  of `D`, so only the interior `C²` regularity of the responses is used.
-/

public section

open MeasureTheory Homogenization Filter Topology Set
open AnomalousScaling Matrix
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} {J J₀ J₁ K : Vec d → Mat d}

/-- The column divergence `b = ∇·J` (`sopathDiv`) of a `C²` field is `C¹`. -/
theorem sdiff_div_contDiff (hJ : ContDiff ℝ 2 J) (a : Fin d) :
    ContDiff ℝ 1 (fun x ↦ sopathDiv J x a) :=
  ContDiff.sum fun l _ ↦ sodir_contDiff_pd (n := 1) (sodir_entry_contDiff hJ l a) l

/-- `∇·b = 0` for an antisymmetric `C²` field. -/
theorem sdiff_div_div (hJ : ContDiff ℝ 2 J) (hs : ∀ x, (J x).transpose = -J x)
    (x : Vec d) : ∑ a, fderiv ℝ (fun y ↦ sopathDiv J y a) x (Pi.single a 1) = 0 := by
  let P : Fin d → Fin d → ℝ := fun a l ↦ sodirPd (sodirPd (fun y ↦ J y l a) l) a x
  have h1 : ∑ a, fderiv ℝ (fun y ↦ sopathDiv J y a) x (Pi.single a 1) = ∑ a, ∑ l, P a l := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold sopathDiv
    rw [fderiv_fun_sum fun l _ ↦ (sodir_contDiff_pd (n := 1)
      (sodir_entry_contDiff hJ l a) l).differentiable one_ne_zero x,
      _root_.sum_apply]
  have h2 (a l : Fin d) : P a l = -P l a := by
    have h : (fun y ↦ J y l a) = -fun y ↦ J y a l := by
      funext y
      simpa using congrFun₂ (hs y) a l
    have h' : sodirPd (fun y ↦ J y l a) l = -sodirPd (fun y ↦ J y a l) l := by
      funext y
      simp only [sodirPd, h, fderiv_neg, Pi.neg_apply, _root_.neg_apply]
    change sodirPd (sodirPd (fun y ↦ J y l a) l) a x = -sodirPd (sodirPd (fun y ↦ J y a l) a) l x
    rw [← sodir_pd_pd_symm (sodir_entry_contDiff hJ a l) l a, h']
    simp only [sodirPd, fderiv_neg, _root_.neg_apply]
  have h3 : ∑ a, ∑ l, P a l = -∑ a, ∑ l, P a l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ h2 l a
  rw [h1]
  linarith

/-- Integration by parts for `f ∈ C¹(D)` against `g ∈ C_c¹(D)`. -/
private theorem sdiff_ibp {f g : Vec d → ℝ} (hf : ContDiffOn ℝ 1 f (cube (0 : Vec d) 0))
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ cube (0 : Vec d) 0)
    (v : Vec d) : ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x := by
  have hD := (cube_isDomain (0 : Vec d) 0).1
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (srh10_integrable_mul hD ((hf.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
      continuousOn_const) hg.continuous hgc hgs)
    (srh10_integrable_mul hD hf.continuousOn
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hgc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hgs))
    (srh10_integrable_mul hD hf.continuousOn hg.continuous hgc hgs)
    (fun x hx ↦ (hf.contDiffAt (hD.mem_nhds (hgs hx))).differentiableAt one_ne_zero)
    (fun x _ ↦ hg.differentiable one_ne_zero x)

variable [NeZero d]

/-- The weak equation of `z₀₁` before projection: `∫_D J ∇v · ∇φ = -∫_D φ (∇·J) · ∇v` for the
response `v` of `K e`. -/
theorem sdiff_flux (hJ : ContDiff ℝ 2 J) (hs : ∀ x, (J x).transpose = -J x)
    (hK : ContDiff ℝ 2 K) (e : Vec d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ cube (0 : Vec d) 0) :
    ∫ x in cube (0 : Vec d) 0, vecDot (J x *ᵥ shellResponseGrad (fun y ↦ K y *ᵥ e) x)
        (fun l ↦ fderiv ℝ φ x (Pi.single l 1)) =
      -∫ x in cube (0 : Vec d) 0, φ x * vecDot (sopathDiv J x)
        (fun a ↦ fderiv ℝ (shellResponseC1 fun y ↦ K y *ᵥ e) x (Pi.single a 1)) := by
  have hD := (cube_isDomain (0 : Vec d) 0).1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set v := shellResponseC1 fun y ↦ K y *ᵥ e with hv
  have hv1 : ContDiffOn ℝ 1 v (cube (0 : Vec d) 0) :=
    (srone_spec hK e).1.mono subset_closure
  obtain ⟨u, hu, hu'⟩ := sodir_h10 (fun y ↦ K y *ᵥ e)
  have huv : u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] v :=
    hu.trans (srone_spec hK e).2.1.symm
  have hpair := sodir_skew_pairing hJ hs u (H10Function.ofContDiff hD hφ hφc hφD)
  have hL : ∫ x in cube (0 : Vec d) 0, vecDot (J x *ᵥ shellResponseGrad (fun y ↦ K y *ᵥ e) x)
        (fun l ↦ fderiv ℝ φ x (Pi.single l 1)) =
      ∫ x in cube (0 : Vec d) 0, ∑ a, sopathDiv J x a * (v x * fderiv ℝ φ x (Pi.single a 1)) := by
    refine Eq.trans (integral_congr_ae ?_) (hpair.trans (integral_congr_ae ?_))
    · filter_upwards [hu'] with x hx
      rw [← hx]
      rfl
    · filter_upwards [huv] with x hx
      rw [hx]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change v x * sopathDiv J x a * fderiv ℝ φ x (Pi.single a 1) = _
      ring
  rw [hL]
  have hχ : ContDiff ℝ 1 (fun x ↦ v x * φ x) := (contMDiff_of_tsupport fun x hx ↦
    ((hv1.contDiffAt (hD.mem_nhds (hφD (tsupport_mul_subset_right hx)))).mul
      hφ1.contDiffAt).contMDiffAt).contDiff
  have hχc : HasCompactSupport (fun x ↦ v x * φ x) := hφc.mul_left
  have hχs : tsupport (fun x ↦ v x * φ x) ⊆ cube (0 : Vec d) 0 :=
    (tsupport_mul_subset_right (f := v) (g := φ)).trans hφD
  have hb (a : Fin d) : ContinuousOn (fun x ↦ sopathDiv J x a) (cube (0 : Vec d) 0) :=
    (sdiff_div_contDiff hJ a).continuous.continuousOn
  have hdv (a : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ v x (Pi.single a 1))
      (cube (0 : Vec d) 0) :=
    (hv1.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  have hI1 (a : Fin d) : Integrable
      (fun x ↦ sopathDiv J x a * (v x * fderiv ℝ φ x (Pi.single a 1))) := by
    have h := srh10_integrable_mul hD (u := fun x ↦ sopathDiv J x a * v x)
      (v := fun x ↦ fderiv ℝ φ x (Pi.single a 1)) ((hb a).mul hv1.continuousOn)
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hφD)
    exact h.congr (.of_forall fun x ↦ mul_assoc _ _ _)
  have hI2 (a : Fin d) : Integrable
      (fun x ↦ φ x * (sopathDiv J x a * fderiv ℝ v x (Pi.single a 1))) := by
    have h := srh10_integrable_mul hD
      (u := fun x ↦ sopathDiv J x a * fderiv ℝ v x (Pi.single a 1)) (v := φ)
      ((hb a).mul (hdv a)) hφ1.continuous hφc hφD
    exact h.congr (.of_forall fun x ↦ mul_comm _ _)
  -- the product rule for `v φ`, valid everywhere
  have hprod (a : Fin d) (x : Vec d) :
      sopathDiv J x a * fderiv ℝ (fun y ↦ v y * φ y) x (Pi.single a 1) =
        sopathDiv J x a * (v x * fderiv ℝ φ x (Pi.single a 1)) +
          φ x * (sopathDiv J x a * fderiv ℝ v x (Pi.single a 1)) := by
    by_cases hx : x ∈ tsupport φ
    · rw [fderiv_fun_mul ((hv1.contDiffAt (hD.mem_nhds (hφD hx))).differentiableAt one_ne_zero)
        (hφ1.differentiable one_ne_zero x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_mul_subset_right h)]
      simp
  have hzero : ∑ a, ∫ x, sopathDiv J x a * fderiv ℝ (fun y ↦ v y * φ y) x (Pi.single a 1) = 0 := by
    simp only [fun a ↦ sdiff_ibp (sdiff_div_contDiff hJ a).contDiffOn hχ hχc hχs (Pi.single a 1)]
    rw [Finset.sum_neg_distrib, neg_eq_zero,
      ← integral_finsetSum (f := fun a x ↦ fderiv ℝ (fun y ↦ sopathDiv J y a) x (Pi.single a 1) *
        (v x * φ x)) Finset.univ fun a _ ↦ srh10_integrable_mul hD
        (((sdiff_div_contDiff hJ a).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn hχ.continuous hχc hχs]
    simp only [← Finset.sum_mul, sdiff_div_div hJ hs, zero_mul, integral_zero]
  simp only [hprod] at hzero
  simp only [integral_add (hI1 _) (hI2 _), Finset.sum_add_distrib] at hzero
  rw [← integral_finsetSum _ fun a _ ↦ hI1 a, ← integral_finsetSum _ fun a _ ↦ hI2 a] at hzero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφD h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφD h), zero_mul]]
  simp only [vecDot, Finset.mul_sum]
  linarith

/-- One component of `sdiff_comp`: the weak form of `-Δ(p ∂_a w)`, where `-Δp = ∇·(J₁ e_a)` and
`-Δw = ∇·(J₀ e)`. -/
private theorem sdiff_comp_one (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d)
    (a : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ cube (0 : Vec d) 0) :
    let p := shellResponseC1 fun y ↦ J₁ y *ᵥ Pi.single a 1
    let w := shellResponseC1 fun y ↦ J₀ y *ᵥ e
    let q : Vec d → ℝ := fun x ↦ fderiv ℝ w x (Pi.single a 1)
    ∫ x, ∑ l, fderiv ℝ (fun y ↦ p y * q y) x (Pi.single l 1) * fderiv ℝ φ x (Pi.single l 1) =
      ∫ x, φ x * (sopathDiv J₁ x a * q x -
        2 * (∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1)) +
        p x * fderiv ℝ (fun y ↦ sopathDiv J₀ y ⬝ᵥ e) x (Pi.single a 1)) := by
  intro p w q
  have hD := (cube_isDomain (0 : Vec d) 0).1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hp : ContDiffOn ℝ 2 p (cube (0 : Vec d) 0) := srint_contDiffOn hJ₁ _
  have hp1 : ContDiffOn ℝ 1 p (cube (0 : Vec d) 0) := hp.of_le one_le_two
  have hw : ContDiffOn ℝ 2 w (cube (0 : Vec d) 0) := srint_contDiffOn hJ₀ _
  have hdw (l : Fin d) : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ w x (Pi.single l 1))
      (cube (0 : Vec d) 0) :=
    (hw.fderiv_of_isOpen hD (m := 1) le_rfl).clm_apply contDiffOn_const
  have hq : ContDiffOn ℝ 1 q (cube (0 : Vec d) 0) := hdw a
  set f : Vec d → ℝ := fun x ↦ sopathDiv J₀ x ⬝ᵥ e with hfdef
  have hf : ContDiff ℝ 1 f :=
    ContDiff.sum fun i _ ↦ (sdiff_div_contDiff hJ₀ i).mul contDiff_const
  -- the divergences of `J₀ e` and of `J₁ e_a`
  have hfdiv (x : Vec d) : ∑ l, fderiv ℝ (fun y ↦ (J₀ y *ᵥ e) l) x (Pi.single l 1) = f x := by
    have h (l : Fin d) : fderiv ℝ (fun y ↦ (J₀ y *ᵥ e) l) x (Pi.single l 1) =
        ∑ i, fderiv ℝ (fun y ↦ J₀ y l i) x (Pi.single l 1) * e i := by
      have hd (i : Fin d) : DifferentiableAt ℝ (fun y ↦ J₀ y l i) x :=
        (sodir_entry_contDiff hJ₀ l i).differentiable two_ne_zero x
      simp only [mulVec, dotProduct]
      rw [fderiv_fun_sum fun i _ ↦ (hd i).mul_const _, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_mul_const (hd i), _root_.smul_apply, smul_eq_mul, mul_comm]
    simp only [h, hfdef, dotProduct, sopathDiv, Finset.sum_mul]
    exact Finset.sum_comm
  have hb1 (x : Vec d) : ∑ l, fderiv ℝ (fun y ↦ (J₁ y *ᵥ Pi.single a 1) l) x (Pi.single l 1) =
      sopathDiv J₁ x a := by
    simp only [mulVec_single_one, col_apply]
    rfl
  -- the test functions `q φ` and `p φ`
  have hχ₁ : ContDiff ℝ 1 (fun x ↦ q x * φ x) := (contMDiff_of_tsupport fun x hx ↦
    ((hq.contDiffAt (hD.mem_nhds (hφD (tsupport_mul_subset_right hx)))).mul
      hφ1.contDiffAt).contMDiffAt).contDiff
  have hχ₂ : ContDiff ℝ 2 (fun x ↦ p x * φ x) := (contMDiff_of_tsupport fun x hx ↦
    ((hp.contDiffAt (hD.mem_nhds (hφD (tsupport_mul_subset_right hx)))).mul
      hφ2.contDiffAt).contMDiffAt).contDiff
  have hχ₁c : HasCompactSupport (fun x ↦ q x * φ x) := hφc.mul_left
  have hχ₂c : HasCompactSupport (fun x ↦ p x * φ x) := hφc.mul_left
  have hχ₁s : tsupport (fun x ↦ q x * φ x) ⊆ cube (0 : Vec d) 0 :=
    (tsupport_mul_subset_right (f := q) (g := φ)).trans hφD
  have hχ₂s : tsupport (fun x ↦ p x * φ x) ⊆ cube (0 : Vec d) 0 :=
    (tsupport_mul_subset_right (f := p) (g := φ)).trans hφD
  have hA : ∫ x, ∑ l, fderiv ℝ p x (Pi.single l 1) *
        fderiv ℝ (fun y ↦ q y * φ y) x (Pi.single l 1) =
      ∫ x, sopathDiv J₁ x a * (q x * φ x) := by
    refine (srint_weak hJ₁ (Pi.single a 1) hχ₁ hχ₁c hχ₁s).trans (integral_congr_ae
      (.of_forall fun x ↦ ?_))
    simp only [hb1]
  -- the equation of `∂_a w`
  set χ : Vec d → ℝ := fun x ↦ p x * φ x with hχ
  set ζ : Vec d → ℝ := fun x ↦ fderiv ℝ χ x (Pi.single a 1) with hζ
  have hζ1 : ContDiff ℝ 1 ζ :=
    (hχ₂.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hζc : HasCompactSupport ζ := hχ₂c.fderiv_apply (𝕜 := ℝ) _
  have hζs : tsupport ζ ⊆ cube (0 : Vec d) 0 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hχ₂s
  have hdχ (l : Fin d) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ χ x (Pi.single l 1)) :=
    (hχ₂.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hdχc (l : Fin d) : HasCompactSupport (fun x ↦ fderiv ℝ χ x (Pi.single l 1)) :=
    hχ₂c.fderiv_apply (𝕜 := ℝ) _
  have hdχs (l : Fin d) :
      tsupport (fun x ↦ fderiv ℝ χ x (Pi.single l 1)) ⊆ cube (0 : Vec d) 0 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hχ₂s
  have hdq (l : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ q x (Pi.single l 1))
      (cube (0 : Vec d) 0) :=
    (hq.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  have hdp (l : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ p x (Pi.single l 1))
      (cube (0 : Vec d) 0) :=
    (hp1.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  have hl (l : Fin d) : ∫ x, fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1) =
      -∫ x, fderiv ℝ w x (Pi.single l 1) * fderiv ℝ ζ x (Pi.single l 1) := by
    have hsw : ∫ x, fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1) =
        ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ w y (Pi.single l 1)) x (Pi.single a 1) *
          fderiv ℝ χ x (Pi.single l 1) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ cube (0 : Vec d) 0
      · have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hD.mem_nhds hx)
        have hdd : DifferentiableAt ℝ (fderiv ℝ w) x :=
          (hwx.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        have h (b c : Fin d) : fderiv ℝ (fun y ↦ fderiv ℝ w y (Pi.single b 1)) x (Pi.single c 1) =
            fderiv ℝ (fderiv ℝ w) x (Pi.single c 1) (Pi.single b 1) := by
          rw [fderiv_clm_apply hdd (differentiableAt_const _)]
          simp
        change fderiv ℝ (fun y ↦ fderiv ℝ w y (Pi.single a 1)) x (Pi.single l 1) *
            fderiv ℝ χ x (Pi.single l 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ w y (Pi.single l 1)) x (Pi.single a 1) *
            fderiv ℝ χ x (Pi.single l 1)
        rw [h a l, h l a, (hwx.isSymmSndFDerivAt (by simp)).eq]
      · simp only [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hχ₂s h), _root_.zero_apply, mul_zero]
    have hss (x : Vec d) :
        fderiv ℝ (fun y ↦ fderiv ℝ χ y (Pi.single l 1)) x (Pi.single a 1) =
          fderiv ℝ ζ x (Pi.single l 1) :=
      sodir_pd_pd_symm hχ₂ l a x
    have h := sdiff_ibp (hdw l) (hdχ l) (hdχc l) (hdχs l) (Pi.single a 1)
    simp only [hss] at h
    rw [hsw, h, neg_neg]
  have hI (l : Fin d) : Integrable
      (fun x ↦ fderiv ℝ w x (Pi.single l 1) * fderiv ℝ ζ x (Pi.single l 1)) :=
    srh10_integrable_mul hD (hdw l).continuousOn
      ((hζ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hζc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hζs)
  have hJq (l : Fin d) : Integrable
      (fun x ↦ fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1)) :=
    srh10_integrable_mul hD (hdq l) (hdχ l).continuous (hdχc l) (hdχs l)
  have hB : ∫ x, ∑ l, fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1) =
      ∫ x, fderiv ℝ f x (Pi.single a 1) * χ x := by
    rw [integral_finsetSum _ fun l _ ↦ hJq l]
    simp only [hl]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun l _ ↦ hI l,
      srint_weak hJ₀ e hζ1 hζc hζs]
    simp only [hfdiv]
    rw [sdiff_ibp hf.contDiffOn (hχ₂.of_le one_le_two) hχ₂c hχ₂s, neg_neg]
  -- the product rule
  have hpt (x : Vec d) :
      ∑ l, fderiv ℝ (fun y ↦ p y * q y) x (Pi.single l 1) * fderiv ℝ φ x (Pi.single l 1) =
        (∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ (fun y ↦ q y * φ y) x (Pi.single l 1)) +
          (∑ l, fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1)) -
          2 * (φ x * ∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1)) := by
    by_cases hx : x ∈ tsupport φ
    · have hpx : DifferentiableAt ℝ p x :=
        (hp1.contDiffAt (hD.mem_nhds (hφD hx))).differentiableAt one_ne_zero
      have hqx : DifferentiableAt ℝ q x :=
        (hq.contDiffAt (hD.mem_nhds (hφD hx))).differentiableAt one_ne_zero
      have hφx : DifferentiableAt ℝ φ x := hφ1.differentiable one_ne_zero x
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hχ, fderiv_fun_mul hpx hqx, fderiv_fun_mul hqx hφx, fderiv_fun_mul hpx hφx]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · have h1 : fderiv ℝ (fun y ↦ q y * φ y) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_mul_subset_right h)
      have h2 : fderiv ℝ χ x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_mul_subset_right h)
      simp only [h1, h2, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx,
        _root_.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  have hIA : Integrable (fun x ↦ ∑ l, fderiv ℝ p x (Pi.single l 1) *
      fderiv ℝ (fun y ↦ q y * φ y) x (Pi.single l 1)) :=
    integrable_finsetSum _ fun l _ ↦ srh10_integrable_mul hD (hdp l)
      ((hχ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hχ₁c.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hχ₁s)
  have hIB : Integrable (fun x ↦ ∑ l, fderiv ℝ q x (Pi.single l 1) *
      fderiv ℝ χ x (Pi.single l 1)) :=
    integrable_finsetSum _ fun l _ ↦ hJq l
  have hIC : Integrable (fun x ↦
      φ x * ∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1)) := by
    have h := srh10_integrable_mul hD
      (u := fun x ↦ ∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1)) (v := φ)
      (continuousOn_finsetSum _ fun l _ ↦ (hdp l).mul (hdq l)) hφ1.continuous hφc hφD
    exact h.congr (.of_forall fun x ↦ mul_comm _ _)
  have hI1 : Integrable (fun x ↦ sopathDiv J₁ x a * (q x * φ x)) :=
    srh10_integrable_mul hD (sdiff_div_contDiff hJ₁ a).continuous.continuousOn hχ₁.continuous
      hχ₁c hχ₁s
  have hI2 : Integrable (fun x ↦ fderiv ℝ f x (Pi.single a 1) * χ x) :=
    srh10_integrable_mul hD
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      hχ₂.continuous hχ₂c hχ₂s
  have hR : ∫ x, φ x * (sopathDiv J₁ x a * q x -
        2 * (∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1)) +
        p x * fderiv ℝ f x (Pi.single a 1)) =
      (∫ x, sopathDiv J₁ x a * (q x * φ x)) + (∫ x, fderiv ℝ f x (Pi.single a 1) * χ x) -
        2 * ∫ x, φ x * ∑ l, fderiv ℝ p x (Pi.single l 1) * fderiv ℝ q x (Pi.single l 1) := by
    have hS : Integrable (fun x ↦ sopathDiv J₁ x a * (q x * φ x) +
        fderiv ℝ f x (Pi.single a 1) * χ x) := hI1.add hI2
    rw [← integral_const_mul, ← integral_add hI1 hI2, ← integral_sub hS (hIC.const_mul 2)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hχ]
    ring
  have hS : Integrable (fun x ↦ (∑ l, fderiv ℝ p x (Pi.single l 1) *
        fderiv ℝ (fun y ↦ q y * φ y) x (Pi.single l 1)) +
      ∑ l, fderiv ℝ q x (Pi.single l 1) * fderiv ℝ χ x (Pi.single l 1)) := hIA.add hIB
  rw [hR, ← hA, ← hB, ← integral_const_mul, ← integral_add hIA hIB,
    ← integral_sub hS (hIC.const_mul 2)]
  exact integral_congr_ae (.of_forall hpt)

/-- The weak form of `-Δz_c = b₁ · ∇v_{0,e} - 2 ∑ ∂_lψ₁^a ∂_l∂_a v_{0,e} + ψ₁ · ∇(b₀·e)` for
`z_c = ψ₁ · ∇v_{0,e}`. -/
theorem sdiff_comp (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ cube (0 : Vec d) 0) :
    ∫ x in cube (0 : Vec d) 0,
        vecDot (fun l ↦ fderiv ℝ (compositionPotential J₀ J₁ e) x (Pi.single l 1))
          (fun l ↦ fderiv ℝ φ x (Pi.single l 1)) =
      ∫ x in cube (0 : Vec d) 0, φ x *
        (sopathDiv J₁ x ⬝ᵥ (fun a ↦ fderiv ℝ (shellResponseC1 fun y ↦ J₀ y *ᵥ e) x
            (Pi.single a 1)) -
          2 * (∑ a, ∑ l, fderiv ℝ (fun y ↦ shellPotential J₁ y a) x (Pi.single l 1) *
            fderiv ℝ (fun y ↦ fderiv ℝ (shellResponseC1 fun z ↦ J₀ z *ᵥ e) y (Pi.single a 1)) x
              (Pi.single l 1)) +
          shellPotential J₁ x ⬝ᵥ
            (fun l ↦ fderiv ℝ (fun y ↦ sopathDiv J₀ y ⬝ᵥ e) x (Pi.single l 1))) := by
  have hD := (cube_isDomain (0 : Vec d) 0).1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set w := shellResponseC1 fun y ↦ J₀ y *ᵥ e with hwdef
  set p : Fin d → Vec d → ℝ := fun a ↦ shellResponseC1 fun y ↦ J₁ y *ᵥ Pi.single a 1 with hpdef
  set q : Fin d → Vec d → ℝ := fun a x ↦ fderiv ℝ w x (Pi.single a 1) with hqdef
  set f : Vec d → ℝ := fun x ↦ sopathDiv J₀ x ⬝ᵥ e with hfdef
  have hf : ContDiff ℝ 1 f :=
    ContDiff.sum fun i _ ↦ (sdiff_div_contDiff hJ₀ i).mul contDiff_const
  have hp (a : Fin d) : ContDiffOn ℝ 1 (p a) (cube (0 : Vec d) 0) :=
    (srint_contDiffOn hJ₁ _).of_le one_le_two
  have hq (a : Fin d) : ContDiffOn ℝ 1 (q a) (cube (0 : Vec d) 0) :=
    ((srint_contDiffOn hJ₀ e).fderiv_of_isOpen hD (m := 1) le_rfl).clm_apply contDiffOn_const
  have hpq (a : Fin d) : ContDiffOn ℝ 1 (fun y ↦ p a y * q a y) (cube (0 : Vec d) 0) :=
    (hp a).mul (hq a)
  have hzc : compositionPotential J₀ J₁ e = fun y ↦ ∑ a, p a y * q a y := rfl
  have hint (a : Fin d) : Integrable (fun x ↦ ∑ l,
      fderiv ℝ (fun y ↦ p a y * q a y) x (Pi.single l 1) * fderiv ℝ φ x (Pi.single l 1)) :=
    integrable_finsetSum _ fun l _ ↦ srh10_integrable_mul hD
      (((hpq a).continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const)
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hφD)
  have hint' (a : Fin d) : Integrable (fun x ↦ φ x * (sopathDiv J₁ x a * q a x -
      2 * (∑ l, fderiv ℝ (p a) x (Pi.single l 1) * fderiv ℝ (q a) x (Pi.single l 1)) +
      p a x * fderiv ℝ f x (Pi.single a 1))) := by
    have hdp (l : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ (p a) x (Pi.single l 1))
        (cube (0 : Vec d) 0) :=
      ((hp a).continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
    have hdq (l : Fin d) : ContinuousOn (fun x ↦ fderiv ℝ (q a) x (Pi.single l 1))
        (cube (0 : Vec d) 0) :=
      ((hq a).continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
    have hu : ContinuousOn (fun x ↦ sopathDiv J₁ x a * q a x -
        2 * (∑ l, fderiv ℝ (p a) x (Pi.single l 1) * fderiv ℝ (q a) x (Pi.single l 1)) +
        p a x * fderiv ℝ f x (Pi.single a 1)) (cube (0 : Vec d) 0) :=
      (((sdiff_div_contDiff hJ₁ a).continuous.continuousOn.mul (hq a).continuousOn).sub
        (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦ (hdp l).mul (hdq l)))).add
        ((hp a).continuousOn.mul
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
    exact (srh10_integrable_mul hD (v := φ) hu hφ1.continuous hφc hφD).congr
      (.of_forall fun x ↦ mul_comm _ _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [vecDot, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφD h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφD h), zero_mul]]
  have hL (x : Vec d) :
      vecDot (fun l ↦ fderiv ℝ (compositionPotential J₀ J₁ e) x (Pi.single l 1))
          (fun l ↦ fderiv ℝ φ x (Pi.single l 1)) =
        ∑ a, ∑ l, fderiv ℝ (fun y ↦ p a y * q a y) x (Pi.single l 1) *
          fderiv ℝ φ x (Pi.single l 1) := by
    by_cases hx : x ∈ tsupport φ
    · have hd (a : Fin d) : DifferentiableAt ℝ (fun y ↦ p a y * q a y) x :=
        ((hpq a).contDiffAt (hD.mem_nhds (hφD hx))).differentiableAt one_ne_zero
      rw [Finset.sum_comm, hzc]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change fderiv ℝ (fun y ↦ ∑ a, p a y * q a y) x (Pi.single l 1) * _ = _
      rw [fderiv_fun_sum fun a _ ↦ hd a, _root_.sum_apply, Finset.sum_mul]
    · simp only [vecDot, fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply, mul_zero,
        Finset.sum_const_zero]
  have hR (x : Vec d) : φ x *
        (sopathDiv J₁ x ⬝ᵥ (fun a ↦ q a x) -
          2 * (∑ a, ∑ l, fderiv ℝ (p a) x (Pi.single l 1) * fderiv ℝ (q a) x (Pi.single l 1)) +
          (fun a ↦ p a x) ⬝ᵥ (fun l ↦ fderiv ℝ f x (Pi.single l 1))) =
      ∑ a, φ x * (sopathDiv J₁ x a * q a x -
        2 * (∑ l, fderiv ℝ (p a) x (Pi.single l 1) * fderiv ℝ (q a) x (Pi.single l 1)) +
        p a x * fderiv ℝ f x (Pi.single a 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  simp only [hL]
  refine Eq.trans ?_ (integral_congr_ae (.of_forall fun x ↦ (hR x).symm))
  rw [integral_finsetSum _ fun a _ ↦ hint a, integral_finsetSum _ fun a _ ↦ hint' a]
  exact Finset.sum_congr rfl fun a _ ↦ sdiff_comp_one hJ₀ hJ₁ e a hφ hφc hφD

end

end IntermittentField
