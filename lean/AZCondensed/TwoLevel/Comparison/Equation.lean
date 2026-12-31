module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Dirichlet.SkewDivergence
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.VectorFieldAndApex.WeakEquationHelpers

/-! # The equation of the difference of the two Dirichlet solutions. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal NNReal Pointwise

namespace AZCondensed.TwoLevel

noncomputable section

variable {d : ℕ}

private theorem convexCube (z : Vec d) (m : ℤ) : IsOpenBoundedConvexDomain (cube z m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Model.cube_isDomain z m).1
  · exact (Model.cube_isDomain z m).2.1.isBoundedDomain
  · rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _

private theorem solution_rep [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ u : H1Function U,
      u.toFun =ᵐ[volume.restrict U] solutionFun U ⟨hU.1, hU.isBoundedDomain.isBounded⟩ a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict U] solutionGrad U ⟨hU.1, hU.isBoundedDomain.isBounded⟩ a ha ξ 0 ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (euclideanGradient φ x)) = 0 := by
  let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.1, hU.isBoundedDomain.isBounded⟩
  let w := solutionZeroTrace U hD a ha ξ 0
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨v, hv, hg⟩ := ZeroTraceSobolev.exists_h10Function hU w
  let u := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ + v.toH1Function
  have hgrad : v.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) := by
    rw [← hg]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']; rfl
  have hu : u.grad =ᵐ[volume.restrict U] solutionGrad U hD a ha ξ 0 := by
    filter_upwards [hgrad] with x hx
    simp only [u, H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad,
      solutionGrad, ← hx, w]
  refine ⟨u, ?_, hu, ?_⟩
  · filter_upwards [v.toH1Function.coeFn_toScalarL2] with x hx
    rw [solutionFun, ← hv, hx, H1Function.add_toFun]
    change (H1Function.affineOnIsSobolevRegularDomain _ ξ).toFun x + v.toFun x = _
    rw [H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  · intro φ hφ hφc hφU
    let t := H10Function.ofContDiff hU.1 hφ hφc hφU
    have ht : (euclideanGradient φ) =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 t.toH1Function.gradToHilbertVectorL2,
        t.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
      rw [hx, hx']; rfl
    have hw := (eq_solution_iff U hD a ha ξ 0 w).1 rfl (ZeroTraceSobolev.ofH10Function t)
    have he : (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (euclideanGradient φ x)) =
        ∫ x in U, vecDot (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) x) := by
      apply integral_congr_ae
      filter_upwards [hu, ht] with x hx hy
      rw [hx, hy]; rfl
    rw [he, hw]
    have hz : (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) x)) = 0 := by
      rw [← integral_zero (α := Vec d) (μ := volume.restrict U) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict U)] with x hx
      rw [hx, Pi.zero_apply, vecDot_zero_left]
    rw [hz, neg_zero]

private theorem cutoff_diff_smooth_skew (ν : ℝ) (m L : ℤ) (hL : L ≤ m) (ω : ℤ → ShellField d) :
    let K := fun x ↦ coeffField ν m ω x - coeffField ν L ω x
    (∀ i j, ContDiff ℝ 1 fun x ↦ K x i j) ∧ (∀ x, matTranspose (K x) = -K x) := by
  classical
  intro K
  by_cases h : Cutoff.LowerTailGood ω
  · have he (x : Vec d) : K x = Cutoff.finiteShellIncrement ω L m x := by
      simp only [K, coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply]
      rw [add_sub_add_left_eq_sub, Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement _ hL]
    refine ⟨?_, fun x ↦ he x ▸ ?_⟩
    · intro i j
      simp_rw [he, Cutoff.finiteShellIncrement_apply_entry]
      exact ContDiff.sum fun k _ ↦ Provider.BadEvents.contDiff_one_entry (ω k) i j
    · exact Cutoff.finiteShellIncrement_skew ω L m x
  · have he : K = 0 := by
      funext x
      simp [K, coeffField, h]
    rw [he]
    exact ⟨fun _ _ ↦ contDiff_const, fun _ ↦ by simp [matTranspose]⟩

/-- Proposition 7.3 (difference equation). The parent-child difference has the asserted weak
equation, with its forcing written equivalently as the skew flux of the parent gradient or the
centred drift. -/
theorem twoLevel_difference_equation (M : ABKModel d) (m L : ℤ) (hL : L ≤ m)
    (z : Vec d) (hS : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let S := cube z L
    let u := harmonicCubeFun M 0 m ω ξ
    let Gu := harmonicCubeGrad M 0 m ω ξ
    let Gv := harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
    let K := fun x ↦ coeffField M.nu m ω x - coeffField M.nu L ω x
    let gb := fun x ↦ (u x - volumeAverage S u) • skewFieldDiv K x
    ∃ W : H1Function S, W.toFun =ᵐ[volume.restrict S] twoLevelDifference M m L z ω ξ ∧
      W.grad =ᵐ[volume.restrict S] (Gu - Gv) ∧
      MemVectorL2 S gb ∧ IsDivFormWeakSolutionOn (coeffField M.nu L ω) S W gb ∧
    ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ x in S, vecDot (matVecMul (coeffField M.nu L ω x) (Gu x - Gv x)) (euclideanGradient φ x)) =
        -(∫ x in S, vecDot (matVecMul (K x) (Gu x)) (euclideanGradient φ x)) ∧
      (∫ x in S, vecDot (matVecMul (K x) (Gu x)) (euclideanGradient φ x)) =
        ∫ x in S, vecDot (gb x) (euclideanGradient φ x) := by
  intro S u Gu Gv K gb
  let := neZero_of_model M
  let hD := convexCube (0 : Vec d) m
  let hC := convexCube z L
  let a := fun x ↦ coeffField M.nu m ω x
  let b := fun x ↦ coeffField M.nu L ω x
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hD.isBoundedDomain.isBounded
  have hb := coeffField_isUniformlyElliptic M.nu_pos L ω hC.isBoundedDomain.isBounded
  obtain ⟨U, hU, hGu, hweakU⟩ := solution_rep hD a ha ξ
  obtain ⟨V, hV, hGv, hweakV⟩ := solution_rep hC b hb (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  let U' := U.restrict hC.1 hS
  have hGu' : U'.grad =ᵐ[volume.restrict S] Gu := ae_mono (Measure.restrict_mono_set _ hS) hGu
  have hu' : U'.toFun =ᵐ[volume.restrict S] u := ae_mono (Measure.restrict_mono_set _ hS) hU
  have ha' : IsUniformlyElliptic S a := coeffField_isUniformlyElliptic M.nu_pos m ω hC.isBoundedDomain.isBounded
  obtain ⟨hK, hsK⟩ := cutoff_diff_smooth_skew M.nu m L hL ω
  have htests (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
      (hφS : tsupport φ ⊆ S) :
      (∫ x in S, vecDot (matVecMul (b x) (Gu x - Gv x)) (euclideanGradient φ x)) =
        -(∫ x in S, vecDot (matVecMul (K x) (Gu x)) (euclideanGradient φ x)) ∧
      (∫ x in S, vecDot (matVecMul (K x) (Gu x)) (euclideanGradient φ x)) =
        ∫ x in S, vecDot (gb x) (euclideanGradient φ x) := by
    let t := H10Function.ofContDiff hC.1 hφ hφc hφS
    have hφgrad : MemVectorL2 S (euclideanGradient φ) := t.toH1Function.grad_memVectorL2
    have hA : (∫ x in S, vecDot (matVecMul (a x) (U'.grad x)) (euclideanGradient φ x)) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx ↦ ?_),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube (0 : Vec d) m) (fun x hx ↦ ?_)]
      · exact hweakU φ hφ hφc (hφS.trans hS)
      · have hzero : euclideanGradient φ x = 0 := by
          ext i; simp [euclideanGradient, euclideanCoordDeriv, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hS (hφS h)))]
        rw [hzero, vecDot_zero_right]
      · have hzero : euclideanGradient φ x = 0 := by
          ext i; simp [euclideanGradient, euclideanCoordDeriv, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hφS h))]
        rw [hzero, vecDot_zero_right]
    have hB := hweakV φ hφ hφc hφS
    have hIntA := integrableOn_vecDot_of_memVectorL2 (DirichletMap.memVectorL2_coeff_mul ha' U'.grad_memVectorL2) hφgrad
    have hIntB := integrableOn_vecDot_of_memVectorL2 (DirichletMap.memVectorL2_coeff_mul hb U'.grad_memVectorL2) hφgrad
    have hIntV := integrableOn_vecDot_of_memVectorL2 (DirichletMap.memVectorL2_coeff_mul hb V.grad_memVectorL2) hφgrad
    have hflux : (∫ x in S, vecDot (matVecMul (K x) (U'.grad x)) (euclideanGradient φ x)) =
        -(∫ x in S, vecDot (matVecMul (b x) (U'.grad x)) (euclideanGradient φ x)) := by
      change (∫ x in S, vecDot (matVecMul (a x - b x) (U'.grad x)) (euclideanGradient φ x)) = _
      have he (x : Vec d) : matVecMul (a x - b x) (U'.grad x) =
          matVecMul (a x) (U'.grad x) - matVecMul (b x) (U'.grad x) :=
        Matrix.sub_mulVec _ _ _
      simp_rw [he]
      have he' (x : Vec d) : vecDot (matVecMul (a x) (U'.grad x) - matVecMul (b x) (U'.grad x))
          (euclideanGradient φ x) = vecDot (matVecMul (a x) (U'.grad x)) (euclideanGradient φ x) -
            vecDot (matVecMul (b x) (U'.grad x)) (euclideanGradient φ x) := by
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      simp_rw [he']
      rw [integral_sub hIntA hIntB, hA, zero_sub]
    constructor
    · have he : (∫ x in S, vecDot (matVecMul (b x) (Gu x - Gv x)) (euclideanGradient φ x)) =
          ∫ x in S, vecDot (matVecMul (b x) (U'.grad x - V.grad x)) (euclideanGradient φ x) := by
        apply integral_congr_ae
        filter_upwards [hGu', hGv] with x hx hy
        change V.grad x = Gv x at hy
        rw [hx, hy]
      have hf : (∫ x in S, vecDot (matVecMul (K x) (Gu x)) (euclideanGradient φ x)) =
          ∫ x in S, vecDot (matVecMul (K x) (U'.grad x)) (euclideanGradient φ x) := by
        apply integral_congr_ae
        filter_upwards [hGu'] with x hx
        rw [hx]
      change _ = -_
      rw [he, hf, hflux]
      have he' (x : Vec d) : vecDot (matVecMul (b x) (U'.grad x - V.grad x)) (euclideanGradient φ x) =
          vecDot (matVecMul (b x) (U'.grad x)) (euclideanGradient φ x) -
            vecDot (matVecMul (b x) (V.grad x)) (euclideanGradient φ x) := by
        rw [show matVecMul (b x) (U'.grad x - V.grad x) =
          matVecMul (b x) (U'.grad x) - matVecMul (b x) (V.grad x) from Matrix.mulVec_sub _ _ _]
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      simp_rw [he']
      rw [integral_sub hIntB hIntV, hB, sub_zero, neg_neg]
    · obtain ⟨hK, hsK⟩ := cutoff_diff_smooth_skew M.nu m L hL ω
      have hLip : ∀ i j, ∃ l : ℝ≥0, LipschitzOnWith l (fun x ↦ K x i j) S := by
        intro i j
        obtain ⟨C, hbound⟩ := hC.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
          ((hK i j).continuous_fderiv (by simp)).continuousOn
        refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
        apply hC.convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ ↦ (hK i j).differentiable (by simp) x)
        intro x hx
        exact (hbound x (subset_closure hx)).trans (le_max_left _ _)
      have hsk := Prelim.skew_divergence hC (Model.cube_isDomain z L).2.2 K hLip
        (fun x _ ↦ hsK x) U' (volumeAverage S u) φ hφ hφc hφS
      have hd : (fun x j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)) = skewFieldDiv K := by
        funext x j
        rw [skewFieldDiv_apply]
        apply Finset.sum_congr rfl
        intro i _
        exact ((hK i j).differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [hd] at hsk
      calc
        _ = ∫ x in S, vecDot (euclideanGradient φ x) (matVecMul (K x) (U'.grad x)) := by
          apply integral_congr_ae
          filter_upwards [hGu'] with x hx
          rw [hx, vecDot_comm]
        _ = ∫ x in S, (U' x - volumeAverage S u) * vecDot (skewFieldDiv K x) (euclideanGradient φ x) :=
          hsk.1.trans hsk.2
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hu'] with x hx
          rw [show U' x = u x from hx, show gb x = _ from rfl, vecDot_smul_left]
  let W := U' - V
  have hWg : W.grad =ᵐ[volume.restrict S] Gu - Gv := by
    filter_upwards [hGu', hGv] with x hx hy
    change V.grad x = Gv x at hy
    rw [H1Function.sub_grad]
    change U'.grad x - V.grad x = Gu x - Gv x
    rw [hx, hy]
  have hW : W.toFun =ᵐ[volume.restrict S] twoLevelDifference M m L z ω ξ := by
    filter_upwards [hu', hV] with x hx hy
    change V.toFun x = harmonicCubeFun M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) x at hy
    rw [H1Function.sub_toFun]
    change U'.toFun x - V.toFun x = _
    rw [hx, hy]
    rfl
  let : IsFiniteMeasure (volumeMeasureOn S) := hC.isFiniteMeasure_restrict_volume
  have hgb : MemVectorL2 S gb := by
    apply (memLp_pi_iff).2
    intro i
    have hf := (MemLp.ae_eq hu' U'.memL2).sub (memLp_const (volumeAverage S u))
    have hc := continuous_skewFieldDiv_apply hK i
    obtain ⟨C, hbound⟩ := hC.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hc.continuousOn
    have hg : MemLp (fun x ↦ skewFieldDiv K x i) ⊤ (volume.restrict S) :=
      MemLp.of_bound hc.aestronglyMeasurable C
        (ae_restrict_of_forall_mem hC.isOpen.measurableSet fun x hx ↦ hbound x (subset_closure hx))
    exact hf.fun_mul (r := 2) hg
  refine ⟨W, hW, hWg, hgb, ?_, htests⟩
  have hflux : MemVectorL2 S (fun x ↦ matVecMul (b x) (W.grad x)) :=
    DirichletMap.memVectorL2_coeff_mul hb W.grad_memVectorL2
  have hflux_g : MemVectorL2 S (fun x ↦ matVecMul (b x) (W.grad x) + gb x) := hflux.add hgb
  have hsplit {ψ : Vec d → Vec d} (hψ : MemVectorL2 S ψ) :
      (∫ x in S, vecDot (matVecMul (b x) (W.grad x) + gb x) (ψ x)) =
      (∫ x in S, vecDot (matVecMul (b x) (W.grad x)) (ψ x)) +
        ∫ x in S, vecDot (gb x) (ψ x) := by
    simp_rw [vecDot_add_left]
    exact integral_add (integrableOn_vecDot_of_memVectorL2 hflux hψ)
      (integrableOn_vecDot_of_memVectorL2 hgb hψ)
  have hf : MemScalarL2 S (0 : Vec d → ℝ) := MemLp.zero
  have hweak := h10WeakEquationOn_of_contDiff_tests hC.isOpen hflux_g hf
  intro φ
  have hzero := hweak (fun ψ hψ hψc hψS ↦ by
    have hψg : MemVectorL2 S (euclideanGradient ψ) :=
      (H10Function.ofContDiff hC.isOpen hψ hψc hψS).toH1Function.grad_memVectorL2
    rw [hsplit hψg]
    have he : (∫ x in S, vecDot (matVecMul (b x) (W.grad x)) (euclideanGradient ψ x)) =
        ∫ x in S, vecDot (matVecMul (b x) (Gu x - Gv x)) (euclideanGradient ψ x) :=
      integral_congr_ae (hWg.mono fun x hx ↦
        congrArg (fun y ↦ vecDot (matVecMul (b x) y) (euclideanGradient ψ x)) hx)
    obtain ⟨h₁, h₂⟩ := htests ψ hψ hψc hψS
    rw [he, h₁, h₂, neg_add_cancel]
    simp only [Pi.zero_apply, zero_mul, integral_zero]) φ
  rw [hsplit φ.toH1Function.grad_memVectorL2] at hzero
  simp only [Pi.zero_apply, zero_mul, integral_zero] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end
end AZCondensed.TwoLevel
