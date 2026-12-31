module

public import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Fresh.Inner.ScaleLaw
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.LocalStability.Exact.Adjoint
import IntermittentField.Inviscid.PreA.Affine

/-! # The finite-cutoff solution with affine boundary values

Use *The intermittent field*'s maximum principle at scale zero, then the cutoff rescaling and
elliptic dilation to obtain the value bound at the top scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal Pointwise

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- An (H^1) representative of the affine Dirichlet solution, its gradient,
and the maximum principle at the physical scale of the cube. -/
theorem ae_bounded_affineCellSolution (M : ABKModel d) (m : ℤ) (ξ : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure,
      let a := coeffField M.nu m ω
      let U := cube (0 : Vec d) m
      ∃ u : H1Function U, IsDivFormWeakSolutionOn a U u 0 ∧
        u.grad =ᵐ[volume.restrict U]
          solutionGrad U (cube_isDomain 0 m) a
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 ∧
        ∀ᵐ x ∂volume.restrict U, |u.toFun x| ≤ (3 : ℝ) ^ m *
          ((1 / 2) * Real.sqrt (d : ℝ) * vecNorm ξ) := by
  obtain ⟨T, _, hT⟩ := cutoff_rescaling M m M.nu
  filter_upwards [hT] with ω hω
  intro a U
  let V := cube (0 : Vec d) 0
  let r : ℝ := (3 : ℝ) ^ m
  let c : ℝ := (3 : ℝ) ^ (-(M.gamma * m))
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let ν : {v : ℝ // 0 < v} := ⟨M.nu * c, mul_pos M.nu_pos hc⟩
  let b := coeffField ν.val 0 (T ω)
  let hU := cube_isDomain (0 : Vec d) m
  let hV := cube_isDomain (0 : Vec d) 0
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  have hb := coeffField_isUniformlyElliptic ν.2 0 (T ω) hV.2.1
  have hdomU := LocalStability.isOpenBoundedConvexDomain_cube (0 : Vec d) m
  have hdomV := LocalStability.isOpenBoundedConvexDomain_cube (0 : Vec d) 0
  obtain ⟨u, _, hu, hgrad, heq⟩ := Weighted.exists_h1_of_isWeakSolution hdomU
    ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
  have heq' : IsDivFormWeakSolutionOn a U u 0 := by
    intro φ
    refine (heq φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx, Pi.zero_apply]
  refine ⟨u, heq', hgrad, ?_⟩
  have hUV : U = r • V := by
    simpa only [zero_add] using zero_cube_dilation (d := d) 0 m
  have hdil := solutionFun_dilation_ae hr hUV hdomV hdomU hV hU ha hb hω ξ
  obtain ⟨hLip, hL⟩ := IntermittentField.ivpre_maxPrinciple ν (T ω) ξ
  let f : Vec d → Vec d := fun x ↦ r • x
  have hf : MeasurableEmbedding f :=
    (Homeomorph.smulOfNeZero r hr.ne' : Homeomorph (Vec d) (Vec d)).toMeasurableEquiv.measurableEmbedding
  have hscale : (volume.restrict V).map f =
      ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict U := by
    rw [hUV]
    exact map_smul_volume_restrict hr V
  have hconst : ENNReal.ofReal ((r ^ d)⁻¹) ≠ 0 := by positivity
  suffices h : ∀ᵐ x ∂(volume.restrict V).map f,
      |u.toFun x| ≤ r * ((1 / 2) * Real.sqrt (d : ℝ) * vecNorm ξ) by
    rwa [hscale, Measure.ae_ennreal_smul_measure_iff hconst] at h
  apply hf.ae_map_iff.2
  have huv : u.toFun =ᵐ[(volume.restrict V).map f] TwoLevel.solutionFun U hU a ha ξ 0 := by
    rw [hscale]
    exact hu.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [hdil, ae_le_lpNorm_exponent_top hLip, hf.ae_map_iff.1 huv]
    with x hx hnorm hu'
  rw [Real.norm_eq_abs, hx, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)] at hnorm
  rw [hu']
  exact (inv_mul_le_iff₀ hr).1 (hnorm.trans hL)

end QuenchedIntermittency
