module

public import AZCondensed.Local.ShellB.Correction
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Local.ShellB.PoissonRealization
import AZCondensed.Prelim.AffineFit.Residual
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Model.Series.Dirichlet
import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
import Homogenization.Sobolev.WeakDerivatives
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The two comparison equations for the realized forces. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ} {S : Set (Vec d)}

private theorem shellB_grad_congr (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    {u v : H1Function S} (h : u.toFun =ᵐ[volume.restrict S] v.toFun) :
    u.grad =ᵐ[volume.restrict S] v.grad := by
  have H (i : Fin d) : HasWeakPartialDerivOn S i u.toFun (fun y ↦ v.grad y i) := by
    intro φ hφ hc hs
    rw [integral_congr_ae (h.mono fun y hy ↦ by rw [hy])]
    exact v.hasWeakGradient i φ hφ hc hs
  have hcoord (i : Fin d) : ∀ᵐ y ∂volume.restrict S, u.grad y i = v.grad y i :=
    HasWeakPartialDerivOn.ae_eq hS
      (IntegrableOn.locallyIntegrableOn ((u.gradMemL2 i).integrable (by norm_num)))
      (IntegrableOn.locallyIntegrableOn ((v.gradMemL2 i).integrable (by norm_num)))
      (u.hasWeakGradient i) (H i)
  filter_upwards [ae_all_iff.2 hcoord] with y hy
  exact funext hy

/-- Weak equations for the coarse coefficient, the corrected force, and the
scalar comparison, with the solution representatives. -/
theorem freshComparison_equations (M : ABKModel d) (z x : Vec d) (m i L : ℤ)
    (hLi : L < i) (him : i ≤ m) (hx : x ∈ cube z (m - 2)) (hsub : cube x i ⊆ cube z m)
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) (η ξ : Vec d)
    (u w : H1Function (cube x i))
    (hu : u.toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M z m ω η)
    (hw : w.toFun =ᵐ[volume.restrict (cube x i)]
      shellComparisonRemainder M z m (m - L).toNat ω η ξ) :
    let S := cube x i
    let K := ShellField.sum (Finset.Ioc L m) ω
    let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
    let g := freshComparisonForcing M z x m i L hx ω η
    IsDivFormWeakSolutionOn a S u (fun y ↦ matVecMul (K y) (u.grad y)) ∧
    IsDivFormWeakSolutionOn a S u g ∧
    IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) S (u - w)
      (fun y ↦ matVecMul (K y) ξ) := by
  intro S K a g
  let : NeZero d := neZero_of_model M
  let W := cube z m
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have hS : IsOpen S ∧ Bornology.IsBounded S :=
    ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.2.measure_lt_top.ne
  have hSQ : S ⊆ Q := by
    dsimp [Q, q, freshComparisonWindow]
    split_ifs
    · exact (Prelim.cube_subset_cube_iff (by omega) x x).2 (by
        rw [sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact hsub
  have hQ : IsOpen Q := (Model.cube_isDomain q.1 q.2).1
  have hK (y : Vec d) : coeffField M.nu m ω y = a y + K y := by
    have H : K y = coeffField M.nu m ω y - coeffField M.nu L ω y := by
      simp only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, add_sub_add_left_eq_sub]
      rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement _ (hLi.le.trans him),
        Cutoff.finiteShellIncrement_apply, ShellField.sum_apply]
      rfl
    change coeffField M.nu m ω y = coeffField M.nu L ω y + K y
    rw [H]
    abel
  obtain ⟨U, _, v, φ, hVal, hGrad, hU, -, hv, hφ, -, hφeq⟩ :=
    fresh_poisson_realizations M z x m i L hx ω η
  let U' := U.restrict hS.1 hSQ
  have hValS : U'.toFun =ᵐ[volume.restrict S] harmonicCubeFun M z m ω η :=
    hVal.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ))
  have hdu := shellB_grad_congr hS.1 (hu.trans hValS.symm)
  have hdu' : u.grad =ᵐ[volume.restrict S] harmonicCubeGrad M z m ω η :=
    hdu.trans (hGrad.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ)))
  have hzero := isDivFormWeakSolutionOn_restrict hS.1 hSQ hU
  have hcoarse : IsDivFormWeakSolutionOn a S u (fun y ↦ matVecMul (K y) (u.grad y)) := by
    intro ψ
    have H := hzero ψ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at H
    have hl : (∫ y in S, vecDot (matVecMul (coeffField M.nu m ω y) (u.grad y)) (ψ.grad y)) = 0 := by
      exact (integral_congr_ae (hdu.mono fun y hy ↦ by rw [hy])).trans H
    rw [integral_vecDot_add_left_split
      (DirichletMap.memVectorL2_coeff_mul (coeffField_isUniformlyElliptic M.nu_pos L ω hS.2)
        u.grad_memVectorL2)
      (memVectorL2_shell_mul hS.2 K u.grad_memVectorL2)
      (fun y ↦ by rw [hK y, add_matVecMul]) ψ] at hl
    linarith only [hl]
  refine ⟨hcoarse, ?_, ?_⟩
  · intro ψ
    have hPhi := (isDivFormWeakSolutionOn_restrict hS.1 hSQ hφeq) ψ
    let R := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (freshComparisonHarmonicDefect M z x m i hx ω η))
    let P := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (freshComparisonCorrection M z x m i L hx ω η))
    have hr : v.grad =ᵐ[volume.restrict S] R :=
      hv.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ))
    have hp : φ.grad =ᵐ[volume.restrict S] P :=
      hφ.filter_mono (ae_mono (Measure.restrict_mono_set _ hSQ))
    have he : (∫ y in S, vecDot (P y) (ψ.grad y)) = ∫ y in S, vecDot (matVecMul (K y) (R y)) (ψ.grad y) := by
      have hl : (∫ y in S, vecDot (φ.grad y) (ψ.grad y)) = ∫ y in S, vecDot (P y) (ψ.grad y) :=
        integral_congr_ae (hp.mono fun y hy ↦ congrArg (fun f ↦ vecDot f (ψ.grad y)) hy)
      have hh : (∫ y in S, vecDot (matVecMul (K y) (v.grad y)) (ψ.grad y)) =
          ∫ y in S, vecDot (matVecMul (K y) (R y)) (ψ.grad y) :=
        integral_congr_ae (hr.mono fun y hy ↦ congrArg (fun f ↦ vecDot (matVecMul (K y) f) (ψ.grad y)) hy)
      have h : (∫ y in S, vecDot (matVecMul (1 : Mat d) (φ.grad y)) (ψ.grad y)) =
          -(∫ y in S, vecDot (-matVecMul (K y) (v.grad y)) (ψ.grad y)) := hPhi
      simp only [vecDot_neg_left, integral_neg, neg_neg] at h
      have hunit (y : Vec d) : matVecMul (1 : Mat d) (φ.grad y) = φ.grad y := Matrix.one_mulVec _
      simp only [hunit] at h
      exact hl.symm.trans (h.trans hh)
    have hR : MemVectorL2 S (fun y ↦ R y) :=
      (Lp.memLp R).mono_measure (Measure.restrict_mono_set _ hSQ)
    have hP : MemVectorL2 S (fun y ↦ P y) :=
      (Lp.memLp P).mono_measure (Measure.restrict_mono_set _ hSQ)
    have hG : MemVectorL2 S (harmonicCubeGrad M z m ω η) := u.grad_memVectorL2.ae_eq hdu'
    rw [integral_vecDot_add_left_split (memVectorL2_shell_mul hS.2 K (hG.sub hR)) hP
      (H := g) (fun _ ↦ rfl) ψ,
      integral_vecDot_sub_left_split (memVectorL2_shell_mul hS.2 K hG) (memVectorL2_shell_mul hS.2 K hR)
        (H := fun y ↦ matVecMul (K y) ((harmonicCubeGrad M z m ω η - fun y ↦ R y) y))
        (fun _ ↦ Matrix.mulVec_sub _ _ _) ψ, he, sub_add_cancel]
    refine (hcoarse ψ).trans (congrArg Neg.neg ?_)
    exact integral_congr_ae (hdu'.mono fun y hy ↦
      congrArg (fun v ↦ vecDot (matVecMul (K y) v) (ψ.grad y)) hy)
  · let σ := sigmaBar M L
    let F₀ := fun y ↦ matVecMul (K y) ξ
    let hF := memVectorL2_freshSlopeForce z m L m ω ξ
    let F := hF.toLp F₀
    let aσ : CoeffField d := fun _ ↦ σ • (1 : Mat d)
    let haσ := Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 W
    obtain ⟨v₀, hv₀, -, hv₀Eq⟩ := exists_h1_solution_realization hW aσ haσ ξ F
    have hfun : solutionFun W hW aσ haσ ξ F = freshSolutionFun M z m (m - L).toNat ω ξ := by
      have hcast : m - (↑(m - L).toNat : ℤ) = L := by omega
      unfold freshSolutionFun freshSolutionZeroTrace solutionFun
      simp only [hcast]
      rfl
    let v₀' := v₀.restrict hS.1 hsub
    let e := Model.dirichletAffine hS (η - ξ)
    have hV : (u - w).toFun =ᵐ[volume.restrict S] (v₀' + e).toFun := by
      filter_upwards [hu, hw, (hv₀.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)))] with y hy hy' hy''
      have hAff : e y = vecDot (η - ξ) y := by simp [e, Model.dirichletAffine, vecDot]
      simp only [H1Function.sub_toFun, H1Function.add_toFun]
      change u.toFun y - w.toFun y = v₀.toFun y + e y
      rw [hy, hy', hy'', hfun, hAff, shellComparisonRemainder]
      ring
    have hDV := shellB_grad_congr hS.1 hV
    intro ψ
    have H := (isDivFormWeakSolutionOn_restrict hS.1 hsub hv₀Eq) ψ
    have hL : (∫ y in S, vecDot (matVecMul (aσ y) ((u - w).grad y)) (ψ.grad y)) =
        ∫ y in S, vecDot (matVecMul (aσ y) ((v₀' + e).grad y)) (ψ.grad y) :=
      integral_congr_ae (hDV.mono fun y hy ↦
        congrArg (fun v ↦ vecDot (matVecMul (aσ y) v) (ψ.grad y)) hy)
    rw [hL]
    have he : (∫ y in S, vecDot (matVecMul (aσ y) ((v₀' + e).grad y)) (ψ.grad y)) =
        ∫ y in S, vecDot (matVecMul (aσ y) (v₀'.grad y)) (ψ.grad y) := by
      rw [integral_vecDot_add_left_split
        (DirichletMap.memVectorL2_coeff_mul (Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 S)
          v₀'.grad_memVectorL2) (memVectorL2_const (U := S) (σ • (η - ξ)))
        (H := fun y ↦ matVecMul (aσ y) ((v₀' + e).grad y))
        (fun y ↦ by
          change matVecMul (aσ y) (v₀'.grad y + (η - ξ)) =
            matVecMul (aσ y) (v₀'.grad y) + σ • (η - ξ)
          rw [matVecMul_add, show matVecMul (aσ y) (η - ξ) = σ • (η - ξ) from by
            rw [show aσ y = σ • (1 : Mat d) from rfl, smul_matVecMul,
              show matVecMul (1 : Mat d) (η - ξ) = η - ξ from Matrix.one_mulVec _]]) ψ,
        integral_vecDot_const_zeroTraceGrad_eq_zero ψ (σ • (η - ξ)), add_zero]
      rfl
    rw [he, H]
    congr 1
    exact integral_congr_ae ((hF.coeFn_toLp.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))).mono
      fun y hy ↦ congrArg (fun v ↦ vecDot v (ψ.grad y)) hy)

end AZCondensed.Local
