module

public import IntermittentField.Frozen.Defs.shellPotential
public import IntermittentField.Frozen.Defs.shellResponseGrad
import IntermittentField.Frozen.shellResponseC1_eq
import IntermittentField.Frozen.isShellResponseC1_shellResponseC1
import IntermittentField.Second.Green.Main
import IntermittentField.Second.Green.Weak
import IntermittentField.Second.Frac.Energy
import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Second.H10.Weak

/-! # The `C¹(D̄)` representative of the shell data

`sections/01-statements.tex:412-414` and `10-second.tex:59-72, 88-89`. For a `C²` matrix field `J`
and a vector `e` the solution `v ∈ H¹₀(D)` of `−Δv = ∇·(J e)` has a representative
`shellResponseC1 (J e)` in `C¹(D̄)`. This file gives its API: existence (`srone_spec`), vanishing on
`∂D` and off `D` (`srone_zero_off`, `srone_frontier`), the gradient (`srone_grad_ae`), linearity in
the data (`srone_lin`), the components of `ψ` (`srone_dot`) and the bound of Lemma 13.2(i)
(`srone_bound`).
-/

public section

open MeasureTheory Homogenization Filter Topology Set
open AnomalousScaling Matrix
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d] {J J' : Vec d → Mat d}

omit [NeZero d] in
/-- The datum `x ↦ J x *ᵥ e` of a `C²` matrix field is `C²`. -/
private theorem srone_datum_contDiff (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ContDiff ℝ 2 (fun x ↦ J x *ᵥ e) :=
  contDiff_pi.2 fun i ↦ show ContDiff ℝ 2 fun x ↦ ∑ j, J x i j * e j from
    ContDiff.sum fun j _ ↦ (contDiff_pi.1 (contDiff_pi.1 hJ i) j).mul contDiff_const

omit [NeZero d] in
private theorem srone_datum_contDiffOn (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ContDiffOn ℝ 1 (fun x ↦ J x *ᵥ e) (closure (cube (0 : Vec d) 0)) :=
  ((srone_datum_contDiff hJ e).of_le one_le_two).contDiffOn

/-- `shellResponseC1 (J e)` is the `C¹(D̄)` representative of the solution of `−Δv = ∇·(J e)`. -/
theorem srone_spec (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    IsShellResponseC1 (fun x ↦ J x *ᵥ e) (shellResponseC1 fun x ↦ J x *ᵥ e) :=
  isShellResponseC1_shellResponseC1
    ((sogreen_c1 (srone_datum_contDiffOn hJ e)).imp fun _ h ↦ h.1)

/-- `v_{e} = shellResponseC1 (J e)` vanishes outside the open cube `D`. -/
theorem srone_zero_off (hJ : ContDiff ℝ 2 J) (e : Vec d) {x : Vec d} (hx : x ∉ cube (0 : Vec d) 0) :
    shellResponseC1 (fun y ↦ J y *ᵥ e) x = 0 := by
  obtain ⟨g, hg, h0⟩ := sogreen_c1 (srone_datum_contDiffOn hJ e)
  rw [shellResponseC1_eq hg]
  exact h0 x hx

/-- `v_{e} = shellResponseC1 (J e)` vanishes on `∂D`. -/
theorem srone_frontier (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ∀ x ∈ frontier (cube (0 : Vec d) 0), shellResponseC1 (fun y ↦ J y *ᵥ e) x = 0 := by
  intro x hx
  rw [(cube_isDomain (0 : Vec d) 0).1.frontier_eq] at hx
  exact srone_zero_off hJ e hx.2

/-- The classical gradient of `v_e` in `D` is a.e. the weak gradient `shellResponseGrad (J e)`. -/
theorem srone_grad_ae (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      (fun l ↦ fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x (Pi.single l 1)) =
        shellResponseGrad (fun y ↦ J y *ᵥ e) x := by
  have hD := (cube_isDomain (0 : Vec d) 0).1
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  have hs : IsShellResponseC1 (fun y ↦ J y *ᵥ e) g := srone_spec hJ e
  have hgD : ContDiffOn ℝ 1 g (cube (0 : Vec d) 0) := hs.1.mono subset_closure
  obtain ⟨u, hu, hu'⟩ := sodir_h10 (fun y ↦ J y *ᵥ e)
  have hae : u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] g := hu.trans hs.2.1.symm
  have h (l : Fin d) : (fun x ↦ u.grad x l) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ fderiv ℝ g x (basisVec l) := by
    refine HasWeakPartialDerivOn.ae_eq hD
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((u.gradMemL2 l).locallyIntegrable one_le_two))
      (((hgD.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
        continuousOn_const).locallyIntegrableOn hD.measurableSet) ?_
      (srh10_hasWeakPartialDerivOn hD hgD l)
    intro φ hφ hc hsub
    rw [← u.hasWeakGradient l φ hφ hc hsub]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  filter_upwards [ae_all_iff.2 h, hu'] with x hx hx'
  rw [← hx']
  exact funext fun l ↦ (hx l).symm

/-- Linearity of `v` in the data: `v(J e + c J′ e′) = v(J e) + c v(J′ e′)`. -/
theorem srone_lin (hJ : ContDiff ℝ 2 J) (hJ' : ContDiff ℝ 2 J') (e e' : Vec d) (c : ℝ) :
    shellResponseC1 (fun x ↦ J x *ᵥ e + c • (J' x *ᵥ e')) =
      shellResponseC1 (fun x ↦ J x *ᵥ e) + c • shellResponseC1 (fun x ↦ J' x *ᵥ e') := by
  have h1 := srone_spec hJ e
  have h2 := srone_spec hJ' e'
  have m1 := sodir_memLp_of_continuous (srone_datum_contDiff hJ e).continuous
  have m2 := sodir_memLp_of_continuous (srone_datum_contDiff hJ' e').continuous
  refine shellResponseC1_eq ⟨h1.1.add (h2.1.const_smul c), ?_, fun x hx ↦ ?_⟩
  · have hadd : sodirR (fun x ↦ J x *ᵥ e + c • (J' x *ᵥ e'))
        =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦
          sodirR (fun y ↦ J y *ᵥ e) x + sodirR (fun y ↦ c • (J' y *ᵥ e')) x :=
      sodirR_add m1 (m2.const_smul c)
    filter_upwards [h1.2.1, h2.2.1, hadd, sodirR_smul c m2] with x hx1 hx2 hx hxc
    change _ = sodirR (fun y ↦ J y *ᵥ e + c • (J' y *ᵥ e')) x
    rw [hx, hxc, Pi.add_apply, Pi.smul_apply, hx1, hx2]
    rfl
  · rw [Pi.add_apply, Pi.smul_apply, h1.2.2 x hx, h2.2.2 x hx, smul_zero, add_zero]

/-- The components of the vector potential: `ψ(x) · e = v_e(x)`. -/
theorem srone_dot (hJ : ContDiff ℝ 2 J) (e x : Vec d) :
    shellPotential J x ⬝ᵥ e = shellResponseC1 (fun y ↦ J y *ᵥ e) x := by
  have hadd (a b : Vec d) : shellResponseC1 (fun y ↦ J y *ᵥ (a + b)) x =
      shellResponseC1 (fun y ↦ J y *ᵥ a) x + shellResponseC1 (fun y ↦ J y *ᵥ b) x := by
    have h := congrFun (srone_lin hJ hJ a b 1) x
    simpa only [one_smul, ← mulVec_add, Pi.add_apply] using h
  have hsmul (c : ℝ) (a : Vec d) : shellResponseC1 (fun y ↦ J y *ᵥ (c • a)) x =
      c * shellResponseC1 (fun y ↦ J y *ᵥ a) x := by
    have h := congrFun (srone_lin hJ hJ a a (c - 1)) x
    have hc (y : Vec d) : J y *ᵥ a + (c - 1) • (J y *ᵥ a) = J y *ᵥ (c • a) := by
      rw [mulVec_smul, sub_smul, one_smul, add_sub_cancel]
    simp only [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring
  let L : Vec d →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ shellResponseC1 (fun y ↦ J y *ᵥ a) x
      map_add' := hadd
      map_smul' := hsmul }
  change _ = L e
  conv_rhs => rw [← Finset.univ_sum_single e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : Pi.single a (e a) = e a • (Pi.single a 1 : Vec d) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Lemma 13.2(i), the sup bound:** `|v_e| + ‖∇v_e‖ ≤ C ‖∇·(J e)‖_∞` in `D`, with `C` depending
only on `d`. -/
theorem srone_bound (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ (J : Vec d → Mat d), ContDiff ℝ 2 J → ∀ (e : Vec d) (B : ℝ),
      (∀ x ∈ closure (cube (0 : Vec d) 0),
        |∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1)| ≤ B) →
      ∀ x ∈ cube (0 : Vec d) 0, |shellResponseC1 (fun y ↦ J y *ᵥ e) x| +
        ‖fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x‖ ≤ C * B := by
  obtain ⟨C, hC0, hC⟩ := sogreen_bound d
  refine ⟨2 * C + 1, by positivity, fun J hJ e B hB x hx ↦ ?_⟩
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  have hs : IsShellResponseC1 (fun y ↦ J y *ᵥ e) g := srone_spec hJ e
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (subset_closure hx))
  have hdiv : ∀ y ∈ cube (0 : Vec d) 0,
      |∑ i, fderiv ℝ (fun z ↦ J z *ᵥ e) y (basisVec i) i| ≤ B := fun y hy ↦ by
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
      (hB y (subset_closure hy))
    have hF := ((srone_datum_contDiff hJ e).differentiable two_ne_zero y).hasFDerivAt
    rw [(hasFDerivAt_pi'.1 hF i).fderiv]
    rfl
  have hgrad := (hC _ (srone_datum_contDiffOn hJ e) B hdiv g hs).1
  have hval : |g x| ≤ C * B := by
    -- compare with the point of the face `x_{i₀} = 1/2` below `x`
    let i₀ : Fin d := ⟨0, Nat.pos_of_neZero d⟩
    let y : Vec d := Function.update x i₀ (1 / 2)
    have hxi := sofrac_mem_cube.1 hx
    have hyD : y ∉ cube (0 : Vec d) 0 := fun h ↦ by
      simpa [y] using sofrac_mem_cube.1 h i₀
    have hyc : y ∈ closure (cube (0 : Vec d) 0) := by
      rw [sofrac_cube_eq, sgweak_closure]
      intro i _
      rcases eq_or_ne i i₀ with rfl | hi
      · norm_num [y]
      · simp only [y, Function.update_of_ne hi]
        exact abs_le.1 (hxi i).le
    have hconv : Convex ℝ (cube (0 : Vec d) 0) := by
      rw [sofrac_cube_eq]
      exact convex_pi fun _ _ ↦ convex_Ioo _ _
    have hlip : ∀ z ∈ cube (0 : Vec d) 0, ‖g z - g x‖ ≤ C * B * ‖z - x‖ := fun z hz ↦
      hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ ((hs.1.mono subset_closure).contDiffAt
          ((cube_isDomain (0 : Vec d) 0).1.mem_nhds hw)).differentiableAt one_ne_zero)
        hgrad hx hz
    have hly : ‖g y - g x‖ ≤ C * B * ‖y - x‖ :=
      le_on_closure hlip (hs.1.continuousOn.sub continuousOn_const).norm
        (Continuous.continuousOn (by fun_prop)) hyc
    have hyx : ‖y - x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      rcases eq_or_ne i i₀ with rfl | hi
      · have := abs_lt.1 (hxi i₀)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        simp only [y, Function.update_self]
        constructor <;> linarith
      · simp [y, Function.update_of_ne hi]
    rw [show g y = 0 from srone_zero_off hJ e hyD, zero_sub, norm_neg, Real.norm_eq_abs] at hly
    exact hly.trans (mul_le_of_le_one_right (mul_nonneg hC0 hB0) hyx)
  linarith [hgrad x hx]

end

end IntermittentField
