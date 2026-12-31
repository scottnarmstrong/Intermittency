module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.TwoLevel.StartupB.Equation
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.VectorPairing
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.MaximumPrinciple
import Homogenization.Sobolev.Truncation.MatchedTrace

/-! # Maximum principle for the affine comparison fields -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem startup_ae_le_of_trace [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    {u v : H1Function U} (hsol : IsDivFormWeakSolutionOn a U u 0)
    (hmatch : MemH10 U fun x ↦ u x - v x) {B : ℝ} (hv : ∀ x ∈ U, v x ≤ B) :
    ∀ᵐ x ∂volume.restrict U, u x ≤ B := by
  obtain ⟨φ, hφ⟩ := memH10_max_sub_matched hU u v hmatch B
  obtain ⟨v₀, hv₀, hgv₀⟩ := exists_h1_max_sub_const hU u B
  have hfun : φ.toH1Function.toFun =ᵐ[volume.restrict U] v₀.toFun := by
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    rw [hφ, hv₀]
    simp only [max_eq_right (sub_nonpos.2 (hv x hx)), sub_zero]
  have hgrad := (Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isOpen hfun).trans hgv₀
  let t := φ
  obtain ⟨lam, hlam, hell⟩ := ha.2
  let G := t.toH1Function.grad
  have hsq : Integrable (fun x ↦ vecNormSq (G x)) (volume.restrict U) :=
    integrableOn_vecDot_of_memVectorL2 t.toH1Function.grad_memVectorL2 t.toH1Function.grad_memVectorL2
  have hAG := DirichletMap.memVectorL2_coeff_mul ha t.toH1Function.grad_memVectorL2
  have hint := integrableOn_vecDot_of_memVectorL2 t.toH1Function.grad_memVectorL2 hAG
  have hE : (∫ x in U, vecDot (G x) (matVecMul (a x) (G x))) = 0 := by
    calc
      _ = ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (G x) := by
        apply integral_congr_ae
        filter_upwards [hgrad] with x hx
        change G x = _ at hx
        rw [hx, vecDot_comm]
        by_cases hx' : x ∈ {y | B < u y}
        · simp only [Set.indicator_of_mem hx']
        · simp [Set.indicator_of_notMem hx', vecDot, matVecMul]
      _ = 0 := by simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hsol t
  have h0 : (∫ x in U, vecNormSq (G x)) = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hlam)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    rw [← integral_const_mul, ← hE]
    exact integral_mono_ae (hsq.const_mul lam) hint (hell.mono fun x hx ↦ hx (G x))
  have hgzero : G =ᵐ[volume.restrict U] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _) hsq).1 h0]
      with x hx
    exact dotProduct_self_eq_zero.1 hx
  have hG0 : t.toH1Function.gradToVectorL2 = 0 := by
    refine Lp.ext ?_
    filter_upwards [t.toH1Function.coeFn_gradToVectorL2, hgzero,
      Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x h₁ h₂ h₃
    rw [h₁, h₃]
    exact h₂
  have hφ0 := H10Function.toScalarL2_eq_zero_of_gradToVectorL2_eq_zero_of_exists_poincare_constant
    (H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU) t hG0
  filter_upwards [t.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict U), hfun]
    with x h₁ h₂ h₃
  change _ = φ.toH1Function.toFun x at h₁
  rw [hφ0, h₂, h₃, hv₀] at h₁
  exact sub_nonpos.1 ((le_max_left _ _).trans h₁.symm.le)

/-- The affine harmonic solution is bounded pointwise on the cube by a deterministic
constant times the norm of its slope. -/
theorem startup_harmonic_uniform_bound (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let B := (d : ℝ) * (‖z‖ + (3 : ℝ) ^ m / 2)
    ∀ x ∈ cube z m, |shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x| ≤ B * ‖ξ‖ := by
  have := neZero_of_model M
  intro B
  let U := cube z m
  have hU : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (cube z m)
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.isBoundedDomain.isBounded
  obtain ⟨u, hu, _, hsol, htrace⟩ := startup_h1_cube M z m ω ξ
  let ell := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ
  have hℓ (x : Vec d) : ell x = vecDot ξ x :=
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hside (x : Vec d) (hx : x ∈ U) : |ell x| ≤ B * ‖ξ‖ := by
    have hdist : ‖x - z‖ ≤ (3 : ℝ) ^ m / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i ↦ by
        have h := (Prelim.mem_cube_iff_coord.1 hx i).le
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        linarith only [h]
    have hnorm : ‖x‖ ≤ ‖z‖ + (3 : ℝ) ^ m / 2 := calc
      _ = ‖z + (x - z)‖ := by rw [add_comm z, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hdist _)
    rw [hℓ]
    calc
      _ ≤ (d : ℝ) * (‖ξ‖ * ‖x‖) := Algsuperdiff.Section5.Support.abs_vecDot_le_dim_mul ξ x
      _ ≤ (d : ℝ) * (‖ξ‖ * (‖z‖ + (3 : ℝ) ^ m / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ξ)) (Nat.cast_nonneg d)
      _ = _ := by dsimp only [B]; ring
  have ht : MemH10 U (fun x ↦ u x - ell x) := by simpa only [hℓ] using htrace
  have hup := startup_ae_le_of_trace hU ha hsol ht fun x hx ↦ (le_abs_self _).trans (hside x hx)
  have hsol' : IsDivFormWeakSolutionOn a U (-u) 0 := fun t ↦ by
    have h := hsol t
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h ⊢
    rw [H1Function.neg_grad]
    simp only [matVecMul_neg, vecDot_neg_left, integral_neg]
    exact neg_eq_zero.mpr h
  have ht' : MemH10 U (fun x ↦ (-u) x - (-ell) x) := by
    obtain ⟨v, hv⟩ := ht
    refine ⟨-v, funext fun x ↦ ?_⟩
    rw [show (-v).toH1Function = -v.toH1Function from rfl, H1Function.neg_toFun, hv,
      H1Function.neg_toFun, H1Function.neg_toFun]
    ring
  have hlo := startup_ae_le_of_trace hU ha hsol' ht' fun x hx ↦ by
    rw [H1Function.neg_toFun]
    exact (neg_le_abs _).trans (hside x hx)
  obtain ⟨hcont, hrep⟩ := harmonicCubeFun_continuousRepresentative M z m ω ξ
  have hAE : ∀ᵐ x ∂volume.restrict U, |shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x| ≤ B * ‖ξ‖ := by
    filter_upwards [hup, hlo, hrep.trans hu.symm] with x h₁ h₂ hx
    rw [H1Function.neg_toFun] at h₂
    rw [hx, abs_le]
    exact ⟨neg_le_of_neg_le h₂, h₁⟩
  intro x hx
  by_contra! h
  have hopen : IsOpen {y ∈ U | B * ‖ξ‖ < |shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) y|} :=
    hcont.abs.isOpen_inter_preimage hU.isOpen isOpen_Ioi
  have hpos := hopen.measure_pos volume ⟨x, hx, h⟩
  have hnull := measure_mono_null (show {y ∈ U | B * ‖ξ‖ <
      |shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) y|} ⊆
        {y | ¬ |shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) y| ≤ B * ‖ξ‖}
      from fun _ hy ↦ not_le_of_gt hy.2) (ae_iff.1 hAE)
  rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.2 (Set.sep_subset _ _)] at hnull
  exact hpos.ne' hnull

end AZCondensed.TwoLevel
