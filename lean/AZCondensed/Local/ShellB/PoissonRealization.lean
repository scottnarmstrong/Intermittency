module

public import AZCondensed.Local.ShellB.Correction
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
import Algsuperdiff.Section5.Support.SolutionScaling

/-! The Poisson corrections realized as weak Sobolev solutions. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ} {S : Set (Vec d)}

/-- The fresh comparison has an H¹₀ representative on the surrounding cube. -/
theorem exists_shellComparisonRemainder_h10 {d : ℕ} (M : ABKModel d)
    (z : Vec d) (m L : ℤ) (ω : ℤ → ShellField d) (η ξ : Vec d) :
    ∃ w : H10Function (cube z m),
      w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        shellComparisonRemainder M z m (m - L).toNat ω η ξ := by
  let : NeZero d := neZero_of_model M
  let W := cube z m
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let u := solutionZeroTrace W hW (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) η 0
  let v := freshSolutionZeroTrace M z m (m - L).toNat ω ξ
  obtain ⟨w, hw, -⟩ := Model.exists_h10Function_of_isOpen hW.1 (u - v)
  have heq : shellComparisonRemainder M z m (m - L).toNat ω η ξ =
      fun x ↦ ZeroTraceSobolev.toL2 u x - ZeroTraceSobolev.toL2 v x :=
    shellComparisonRemainder_eq_sub_corrections M z m (m - L).toNat ω η ξ
  refine ⟨w, ?_⟩
  rw [map_sub] at hw
  rw [heq]
  exact ((H1Function.coeFn_toScalarL2 w.toH1Function).symm.trans
    ((congrArg (fun f : ScalarL2 W ↦ (f : Vec d → ℝ)) hw).eventuallyEq)).trans (Lp.coeFn_sub _ _)

/-- A function represented by a zero-trace datum has zero trace. -/
theorem hasZeroTraceDifferenceOn_zero_of_representative {d : ℕ} {S W : Set (Vec d)}
    (hSW : S = W) (u : H1Function S) (v : H10Function W)
    (hu : u.toFun = v.toH1Function.toFun) (hg : u.grad = v.toH1Function.grad) :
    HasZeroTraceDifferenceOn S u 0 := by
  subst S
  refine ⟨v, ?_, ?_⟩
  · intro y
    change u.toFun y = 0 + v.toH1Function.toFun y
    rw [hu, zero_add]
  · intro y
    change u.grad y = 0 + v.toH1Function.grad y
    rw [hg, zero_add]

private theorem shellB_grad_ofH10 (v : H10Function S) :
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v))
      =ᵐ[volume.restrict S] v.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
  rw [hx, hx']
  rfl

/-- An H¹ realization of the Dirichlet solution, with both designated representatives and the weak
equation on the domain. -/
theorem exists_h1_solution_realization [NeZero d] (hS : IsOpen S ∧ Bornology.IsBounded S)
    (a : CoeffField d) (ha : IsUniformlyElliptic S a) (η : Vec d) (F : VectorL2 S) :
    ∃ U : H1Function S, U.toFun =ᵐ[volume.restrict S] solutionFun S hS a ha η F ∧
      U.grad =ᵐ[volume.restrict S] solutionGrad S hS a ha η F ∧
      IsDivFormWeakSolutionOn a S U F := by
  let z := solutionZeroTrace S hS a ha η F
  obtain ⟨v, hval, hgrad⟩ := Model.exists_h10Function_of_isOpen hS.1 z
  let U := Model.dirichletAffine hS η + v.toH1Function
  have hv : v.toH1Function.toFun =ᵐ[volume.restrict S] ZeroTraceSobolev.toL2 z := by
    rw [← hval]
    exact v.toH1Function.coeFn_toScalarL2.symm
  have hg : v.grad =ᵐ[volume.restrict S]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    rw [← hgrad, ← ZeroTraceSobolev.gradient_ofH10Function]
    exact (shellB_grad_ofH10 v).symm
  have hu : U.grad =ᵐ[volume.restrict S] solutionGrad S hS a ha η F := by
    filter_upwards [hg] with x hx
    change η + v.grad x = η + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x
    rw [hx]
  refine ⟨U, ?_, hu, ?_⟩
  · filter_upwards [hv] with x hx
    have hAff : Model.dirichletAffine hS η x = vecDot η x := by simp [Model.dirichletAffine, vecDot]
    change Model.dirichletAffine hS η x + v.toH1Function.toFun x = _
    rw [hAff, hx]
    rfl
  · intro ψ
    have H := (eq_solution_iff S hS a ha η F z).1 rfl (ZeroTraceSobolev.ofH10Function ψ)
    have hψ := shellB_grad_ofH10 ψ
    have hl : (∫ x in S, vecDot (matVecMul (a x) (U.grad x)) (ψ.grad x)) =
        ∫ x in S, vecDot (matVecMul (a x) (solutionGrad S hS a ha η F x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function ψ)) x) :=
      integral_congr_ae (by filter_upwards [hu, hψ] with x hx hy; rw [hx, hy])
    rw [hl]
    refine H.trans ?_
    congr 1
    exact integral_congr_ae (by filter_upwards [hψ] with x hx; rw [hx])

private theorem shellB_poisson_realization [NeZero d] (hS : IsOpen S ∧ Bornology.IsBounded S)
    (F : VectorL2 S) :
    ∃ v : H10Function S,
      v.grad =ᵐ[volume.restrict S]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (shellComparisonPoisson hS F)) ∧
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) S v.toH1Function (fun x ↦ -F x) := by
  let z := shellComparisonPoisson hS F
  obtain ⟨v, -, hgrad⟩ := Model.exists_h10Function_of_isOpen hS.1 z
  have hv : v.grad =ᵐ[volume.restrict S]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    rw [← hgrad, ← ZeroTraceSobolev.gradient_ofH10Function]
    exact (shellB_grad_ofH10 v).symm
  refine ⟨v, hv, fun ψ ↦ ?_⟩
  have H := (shellComparisonPoisson_eq_iff hS F z).1 rfl (ZeroTraceSobolev.ofH10Function ψ)
  have hψ := shellB_grad_ofH10 ψ
  have hl : (∫ x in S, vecDot (matVecMul (1 : Mat d) (v.grad x)) (ψ.grad x)) =
      ∫ x in S, vecDot (matVecMul (1 : Mat d)
        (0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function ψ)) x) :=
    integral_congr_ae (by filter_upwards [hv, hψ] with x hx hy; rw [hx, hy, zero_add])
  rw [hl, H]
  congr 1
  apply integral_congr_ae
  filter_upwards [hψ, Lp.coeFn_neg F] with x hx hf
  rw [hx, hf, Pi.neg_apply]

/-- The two corrections realize the paper's Poisson equations with the normalized coarse flux and
the fresh product as their respective forcings. -/
theorem fresh_poisson_realizations (M : ABKModel d) (z x : Vec d) (m i L : ℤ)
    (hx : x ∈ cube z (m - 2)) (ω : ℤ → ShellField d) (η : Vec d) :
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let a : CoeffField d := fun y ↦ coeffField M.nu m ω y
    let σ := sigmaBar M L
    let K := ShellField.sum (Finset.Ioc L m) ω
    let ηgrad := harmonicCubeGrad M z m ω η
    let r := freshComparisonHarmonicDefect M z x m i hx ω η
    let φ := freshComparisonCorrection M z x m i L hx ω η
    ∃ (U : H1Function Q) (F : VectorL2 Q) (v w : H10Function Q),
      U.toFun =ᵐ[volume.restrict Q] harmonicCubeFun M z m ω η ∧
      U.grad =ᵐ[volume.restrict Q] ηgrad ∧
      IsDivFormWeakSolutionOn a Q U 0 ∧
      (F : Vec d → Vec d) =ᵐ[volume.restrict Q] (fun y ↦ matVecMul (1 - σ⁻¹ • a y) (U.grad y)) ∧
      v.grad =ᵐ[volume.restrict Q] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) ∧
      w.grad =ᵐ[volume.restrict Q] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) ∧
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) Q v.toH1Function (fun y ↦ -F y) ∧
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) Q w.toH1Function
        (fun y ↦ -matVecMul (K y) (v.grad y)) := by
  intro q Q a σ K ηgrad r φ
  let : NeZero d := neZero_of_model M
  let W := cube z m
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain q.1 q.2).1, (Model.cube_isDomain q.1 q.2).2.1⟩
  have hQW := freshComparisonWindow_subset z x m i hx
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hW.2
  obtain ⟨U₀, hval, hgrad, hU₀⟩ := exists_h1_solution_realization hW a ha η 0
  let U := U₀.restrict hQ.1 hQW
  have hU : IsDivFormWeakSolutionOn a Q U 0 := by
    have H := isDivFormWeakSolutionOn_restrict hQ.1 hQW hU₀
    exact (isDivFormWeakSolutionOn_congr_ae
      ((Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict W)).filter_mono
        (ae_mono (Measure.restrict_mono_set _ hQW)))).1 H
  have hUa : U.grad =ᵐ[volume.restrict Q] ηgrad :=
    hgrad.filter_mono (ae_mono (Measure.restrict_mono_set _ hQW))
  have hUg : MemVectorL2 Q ηgrad := (memVectorL2_harmonicCubeGrad M z m ω η).mono_measure
    (Measure.restrict_mono_set _ hQW)
  obtain ⟨v, hv, hvEq⟩ := shellB_poisson_realization hQ (hUg.toLp ηgrad)
  let Dr := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r)
  have hKDr : MemVectorL2 Q (fun y ↦ matVecMul (K y) (Dr y)) :=
    memVectorL2_shell_mul hQ.2 K (Lp.memLp Dr)
  obtain ⟨w, hw, hwEq⟩ := shellB_poisson_realization hQ (hKDr.toLp _)
  have hv' : v.grad =ᵐ[volume.restrict Q] Dr := hv
  have hfa : MemVectorL2 Q (fun y ↦ matVecMul (a y) (U.grad y)) :=
    DirichletMap.memVectorL2_coeff_mul (coeffField_isUniformlyElliptic M.nu_pos m ω hQ.2) U.grad_memVectorL2
  let F₀ := fun y ↦ matVecMul (1 - σ⁻¹ • a y) (U.grad y)
  have hF : MemVectorL2 Q F₀ := by
    convert U.grad_memVectorL2.sub (hfa.const_smul σ⁻¹) using 1
    funext y
    simp only [F₀, sub_matVecMul, smul_matVecMul, Pi.sub_apply, Pi.smul_apply]
    rw [show matVecMul (1 : Mat d) (U.grad y) = U.grad y from Matrix.one_mulVec _]
  let F := hF.toLp F₀
  refine ⟨U, F, v, w, hval.filter_mono (ae_mono (Measure.restrict_mono_set _ hQW)),
    hUa, hU, hF.coeFn_toLp, hv', hw, ?_, ?_⟩
  · intro ψ
    have h₀ := hU ψ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h₀
    have he := integral_vecDot_sub_left_split U.grad_memVectorL2 (hfa.const_smul σ⁻¹)
      (H := F₀) (fun y ↦ by
        change F₀ y = U.grad y - σ⁻¹ • matVecMul (a y) (U.grad y)
        simp only [F₀, sub_matVecMul, smul_matVecMul]
        rw [show matVecMul (1 : Mat d) (U.grad y) = U.grad y from Matrix.one_mulVec _]) ψ
    simp only [Pi.smul_apply, vecDot_smul_left, integral_const_mul, h₀, mul_zero, sub_zero] at he
    have hvl := hvEq ψ
    have hN : ∫ y in Q, vecDot (-(hUg.toLp ηgrad) y) (ψ.grad y) =
        -(∫ y in Q, vecDot (U.grad y) (ψ.grad y)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hUg.coeFn_toLp, hUa] with y hy hy'
      rw [hy, ← hy', vecDot_neg_left]
    have hF' : ∫ y in Q, vecDot (-F y) (ψ.grad y) = -(∫ y in Q, vecDot (F₀ y) (ψ.grad y)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with y hy
      rw [hy, vecDot_neg_left]
    rw [hvl, hN, hF', he]
  · apply (isDivFormWeakSolutionOn_congr_ae ?_).1 hwEq
    filter_upwards [hKDr.coeFn_toLp, hv'] with y hy hy'
    rw [hy, hy']

end AZCondensed.Local
