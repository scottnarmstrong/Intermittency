module

public import IntermittentField.Second.Difference.Weak
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Interior.Regularity
import IntermittentField.Second.Dirichlet.Linear

/-! # Bounds and square integrability behind (e.F.difference)

`sections/10-second.tex:89`: `ψ_i` and `∇ψ_i` are bounded, `ψ_i` vanishes on `∂D` and
`∇²ψ_i ∈ L²(D)`; hence the right side of (e.F.difference) is in `L²(D)`, and `z_c = ψ₁ · ∇v_{0,e}`
has square integrable gradient and `|z_c| ≤ C dist(·, ∂D)`.
-/

public section

open MeasureTheory Homogenization Filter Topology Set Metric
open AnomalousScaling Matrix
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d] {J J₀ J₁ : Vec d → Mat d}

/-- The response `v` of `J e` and its gradient are bounded in `D`, and `|v| ≤ C dist(·, Dᶜ)`. -/
private theorem sdiff_bound (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ cube (0 : Vec d) 0,
      |shellResponseC1 (fun y ↦ J y *ᵥ e) x| ≤ C ∧
      ‖fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x‖ ≤ C ∧
      |shellResponseC1 (fun y ↦ J y *ᵥ e) x| ≤ C * infDist x (cube (0 : Vec d) 0)ᶜ := by
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  have hF : ContDiff ℝ 2 (fun x ↦ J x *ᵥ e) := by
    let L : Mat d →ₗ[ℝ] Vec d := (Matrix.mulVecBilin ℝ ℝ).flip e
    exact (LinearMap.toContinuousLinearMap L).contDiff.comp hJ
  have hcont : Continuous fun x ↦ ∑ l, fderiv ℝ (fun y ↦ (J y *ᵥ e) l) x (Pi.single l 1) :=
    continuous_finsetSum _ fun l _ ↦
      ((contDiff_pi.1 hF l).continuous_fderiv two_ne_zero).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure
    |>.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨C₀, hC₀, h⟩ := srone_bound d
  have hv := h J hJ e (max B 0) fun x hx ↦ (hB x hx).trans (le_max_left _ _)
  set g := shellResponseC1 fun y ↦ J y *ᵥ e with hg
  have hs : IsShellResponseC1 (fun y ↦ J y *ᵥ e) g := srone_spec hJ e
  have hC : 0 ≤ C₀ * max B 0 := mul_nonneg hC₀.le (le_max_right _ _)
  refine ⟨C₀ * max B 0, hC, fun x hx ↦ ?_⟩
  have h1 : |g x| ≤ C₀ * max B 0 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hv x hx)
  have h2 : ‖fderiv ℝ g x‖ ≤ C₀ * max B 0 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hv x hx)
  refine ⟨h1, h2, ?_⟩
  have hne : (cube (0 : Vec d) 0)ᶜ.Nonempty := by
    refine nonempty_compl.2 fun h ↦ ?_
    have := (cube_isDomain (0 : Vec d) 0).2.1
    rw [h] at this
    exact NormedSpace.unbounded_univ ℝ (Vec d) this
  obtain ⟨y, hy, hxy⟩ := hDo.isClosed_compl.exists_infDist_eq_dist hne x
  have hδ : 0 < dist x y := dist_pos.2 fun h ↦ hy (h ▸ hx)
  have hball : ball x (dist x y) ⊆ cube (0 : Vec d) 0 := fun z hz ↦ by
    by_contra hzD
    have := infDist_le_dist_of_mem (x := x) (show z ∈ (cube (0 : Vec d) 0)ᶜ from hzD)
    rw [hxy, dist_comm x z] at this
    exact (mem_ball.1 hz).not_ge this
  have hyc : y ∈ closure (ball x (dist x y)) := by
    rw [closure_ball x hδ.ne', mem_closedBall, dist_comm]
  have hlip : ∀ z ∈ ball x (dist x y), ‖g z - g x‖ ≤ C₀ * max B 0 * ‖z - x‖ := fun z hz ↦
    (convex_ball x (dist x y)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hs.1.mono subset_closure).contDiffAt
        (hDo.mem_nhds (hball hw))).differentiableAt one_ne_zero)
      (fun w hw ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hv w (hball hw)))
      (mem_ball_self hδ) hz
  have hly : ‖g y - g x‖ ≤ C₀ * max B 0 * ‖y - x‖ :=
    le_on_closure hlip ((hs.1.continuousOn.mono (closure_mono hball)).sub continuousOn_const).norm
      (Continuous.continuousOn (by fun_prop)) hyc
  rwa [show g y = 0 from srone_zero_off hJ e hy, zero_sub, norm_neg, Real.norm_eq_abs,
    ← dist_eq_norm, dist_comm, ← hxy] at hly

omit [NeZero d] in
/-- A measurable function bounded in `D` is in `L^∞(D)`. -/
private theorem sdiff_memLp_top {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (cube (0 : Vec d) 0))) {C : ℝ}
    (hC : ∀ x ∈ cube (0 : Vec d) 0, |h x| ≤ C) :
    MemLp h ⊤ (volume.restrict (cube (0 : Vec d) 0)) :=
  memLp_top_of_bound hh C
    ((ae_restrict_iff' (cube_isDomain (0 : Vec d) 0).1.measurableSet).2 (.of_forall hC))

omit [NeZero d] in
/-- A partial derivative is bounded by the norm of the derivative. -/
private theorem sdiff_abs_le {g : Vec d → ℝ} {x : Vec d} {C : ℝ} (h : ‖fderiv ℝ g x‖ ≤ C)
    (l : Fin d) : |fderiv ℝ g x (Pi.single l 1)| ≤ C := by
  refine ((fderiv ℝ g x).le_opNorm _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact h

/-- The term `b₀ · ∇v_{1,e}` of (e.F.difference) is in `L²(D)`. -/
theorem sdiff_memLp_flux (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d) :
    MemLp (fun x ↦ sopathDiv J₀ x ⬝ᵥ
        (fun a ↦ fderiv ℝ (shellResponseC1 fun y ↦ J₁ y *ᵥ e) x (Pi.single a 1))) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
  change MemLp (fun x ↦ ∑ a, sopathDiv J₀ x a *
    fderiv ℝ (shellResponseC1 fun y ↦ J₁ y *ᵥ e) x (Pi.single a 1)) 2 _
  refine memLp_finsetSum _ fun a _ ↦ ?_
  obtain ⟨C, -, hC⟩ := sdiff_bound hJ₁ e
  exact (sopath_div_memLp_top hJ₀ a).fun_mul (sodir_memLp
    (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
    fun x hx ↦ sdiff_abs_le (hC x hx).2.1 a)

/-- The right side `f` of (e.F.difference) is in `L²(D)`. -/
theorem sdiff_memLp_source (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d) :
    MemLp (fun x ↦
      2 * ∑ a, ∑ l, fderiv ℝ (fun y ↦ shellPotential J₁ y a) x (Pi.single l 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (shellResponseC1 fun z ↦ J₀ z *ᵥ e) y (Pi.single a 1)) x
            (Pi.single l 1) -
        shellPotential J₁ x ⬝ᵥ
          (fun l ↦ fderiv ℝ (fun y ↦ sopathDiv J₀ y ⬝ᵥ e) x (Pi.single l 1)) +
        sopathDiv J₀ x ⬝ᵥ
          (fun a ↦ fderiv ℝ (shellResponseC1 fun y ↦ J₁ y *ᵥ e) x (Pi.single a 1))) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
  have hf : ContDiff ℝ 1 fun y ↦ sopathDiv J₀ y ⬝ᵥ e :=
    ContDiff.sum fun i _ ↦ (sdiff_div_contDiff hJ₀ i).mul contDiff_const
  have h1 : MemLp (fun x ↦
      ∑ a, ∑ l, fderiv ℝ (fun y ↦ shellPotential J₁ y a) x (Pi.single l 1) *
        fderiv ℝ (fun y ↦ fderiv ℝ (shellResponseC1 fun z ↦ J₀ z *ᵥ e) y (Pi.single a 1)) x
          (Pi.single l 1)) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
    refine memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun l _ ↦ ?_
    obtain ⟨C, -, hC⟩ := sdiff_bound hJ₁ (Pi.single a 1)
    exact (sdiff_memLp_top (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
      fun x hx ↦ sdiff_abs_le (hC x hx).2.1 l).fun_mul (srint_hessian_memLp hJ₀ e a l)
  have h2 : MemLp (fun x ↦ ∑ l, shellPotential J₁ x l *
      fderiv ℝ (fun y ↦ sopathDiv J₀ y ⬝ᵥ e) x (Pi.single l 1)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
    refine memLp_finsetSum _ fun l _ ↦ ?_
    obtain ⟨C, -, hC⟩ := sdiff_bound hJ₁ (Pi.single l 1)
    exact (sdiff_memLp_top
      (((srone_spec hJ₁ (Pi.single l 1)).1.continuousOn.mono subset_closure).aestronglyMeasurable
        (cube_isDomain (0 : Vec d) 0).1.measurableSet) fun x hx ↦ (hC x hx).1).fun_mul
      (sodir_memLp_of_continuous
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  exact ((h1.const_mul 2).sub h2).add (sdiff_memLp_flux hJ₀ hJ₁ e)

/-- `z_c = ψ₁ · ∇v_{0,e}` is `C¹` in `D`, has gradient in `L²(D)`, and `|z_c| ≤ C dist(·, Dᶜ)`. -/
theorem sdiff_zc (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁) (e : Vec d) :
    ContDiffOn ℝ 1 (compositionPotential J₀ J₁ e) (cube (0 : Vec d) 0) ∧
      (∀ l, MemLp (fun x ↦ fderiv ℝ (compositionPotential J₀ J₁ e) x (Pi.single l 1)) 2
        (volume.restrict (cube (0 : Vec d) 0))) ∧
      ∃ C : ℝ, ∀ x ∈ cube (0 : Vec d) 0,
        |compositionPotential J₀ J₁ e x| ≤ C * infDist x (cube (0 : Vec d) 0)ᶜ := by
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  set w := shellResponseC1 fun y ↦ J₀ y *ᵥ e with hwdef
  set p : Fin d → Vec d → ℝ := fun a ↦ shellResponseC1 fun y ↦ J₁ y *ᵥ Pi.single a 1 with hpdef
  set q : Fin d → Vec d → ℝ := fun a x ↦ fderiv ℝ w x (Pi.single a 1) with hqdef
  have hp (a : Fin d) : ContDiffOn ℝ 1 (p a) (cube (0 : Vec d) 0) :=
    (srint_contDiffOn hJ₁ _).of_le one_le_two
  have hq (a : Fin d) : ContDiffOn ℝ 1 (q a) (cube (0 : Vec d) 0) :=
    ((srint_contDiffOn hJ₀ e).fderiv_of_isOpen hDo (m := 1) le_rfl).clm_apply contDiffOn_const
  have hzc : compositionPotential J₀ J₁ e = fun y ↦ ∑ a, p a y * q a y := rfl
  choose Cp hCp0 hCp using fun a : Fin d ↦ sdiff_bound hJ₁ (Pi.single a 1)
  obtain ⟨Cw, hCw0, hCw⟩ := sdiff_bound hJ₀ e
  have hqb (a : Fin d) (x) (hx : x ∈ cube (0 : Vec d) 0) : |q a x| ≤ Cw :=
    sdiff_abs_le (hCw x hx).2.1 a
  have hmeas {h : Vec d → ℝ} (hh : ContDiffOn ℝ 1 h (cube (0 : Vec d) 0)) :
      AEStronglyMeasurable h (volume.restrict (cube (0 : Vec d) 0)) :=
    hh.continuousOn.aestronglyMeasurable hDo.measurableSet
  refine ⟨hzc ▸ ContDiffOn.sum fun a _ ↦ (hp a).mul (hq a), fun l ↦ ?_,
    ∑ a, Cp a * Cw, fun x hx ↦ ?_⟩
  · have h : MemLp (fun x ↦ ∑ a, (p a x * fderiv ℝ (q a) x (Pi.single l 1) +
        q a x * fderiv ℝ (p a) x (Pi.single l 1))) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      memLp_finsetSum _ fun a _ ↦
        ((sdiff_memLp_top (hmeas (hp a)) fun x hx ↦ (hCp a x hx).1).fun_mul
          (srint_hessian_memLp hJ₀ e a l)).add
        ((sdiff_memLp_top (hmeas (hq a)) (hqb a)).fun_mul (sodir_memLp
          (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
          fun x hx ↦ sdiff_abs_le (hCp a x hx).2.1 l))
    refine h.ae_eq ?_
    filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
    have hpx (a : Fin d) : DifferentiableAt ℝ (p a) x :=
      ((hp a).contDiffAt (hDo.mem_nhds hx)).differentiableAt one_ne_zero
    have hqx (a : Fin d) : DifferentiableAt ℝ (q a) x :=
      ((hq a).contDiffAt (hDo.mem_nhds hx)).differentiableAt one_ne_zero
    have hpqx (a : Fin d) : DifferentiableAt ℝ (fun y ↦ p a y * q a y) x := (hpx a).mul (hqx a)
    rw [hzc, fderiv_fun_sum fun a _ ↦ hpqx a, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fderiv_fun_mul (hpx a) (hqx a)]
    rfl
  · rw [hzc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul (hCp a x hx).2.2 (hqb a x hx) (abs_nonneg _)
      (mul_nonneg (hCp0 a) infDist_nonneg)

end

end IntermittentField
