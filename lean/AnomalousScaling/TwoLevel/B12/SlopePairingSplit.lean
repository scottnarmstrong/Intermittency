module

public import AnomalousScaling.TwoLevel.B12.UpperBandGradient
public import AnomalousScaling.TwoLevel.B12.MatrixTerms
public import AnomalousScaling.TwoLevel.B12.DipoleDifference
import AnomalousScaling.TwoLevel.B12.Pairings
import AnomalousScaling.TwoLevel.B12.Duality
import Homogenization.Sobolev.H1.Algebra.H10Function
import AnomalousScaling.TwoLevel.B12.MatrixDecomposition

/-!
# The three moment terms of the linear slope

Rewrite the lower pairings against the dipole difference with the fresh
slope, and against the parent dipole with the centred upper gradient.
These are the last two terms of AZ 09:491–498.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem twoLevel_spatial_pairing_split {b y : Vec d} {m L : ℤ}
    (hWU : cube y L ⊆ cube b m) (φ : H10Function (cube b m)) (φ₁ : H10Function (cube y L))
    (j : ShellField d) (v t : Vec d) {F : Vec d → Vec d} (hF : MemVectorL2 (cube b m) F) :
    let U := cube b m
    let W := cube y L
    let w := φ - h10ExtendToSuperset φ₁ (cube_isDomain y L).1.measurableSet hWU
    ((∫ x in U, vecDot (φ.toH1Function.grad x) (matVecMul (j x) (v + F x))) -
        ∫ x in W, vecDot (φ₁.toH1Function.grad x) (matVecMul (j x) (v + t))) =
      (∫ x in U, vecDot (w.toH1Function.grad x) (matVecMul (j x) (v + t))) +
        ∫ x in U, vecDot (φ.toH1Function.grad x) (matVecMul (j x) (F x - t)) := by
  intro U W w
  let hWm := (cube_isDomain y L).1.measurableSet
  let extφ₁ := h10ExtendToSuperset φ₁ hWm hWU
  have hg (x : Vec d) : w.toH1Function.grad x =
      φ.toH1Function.grad x - W.indicator φ₁.toH1Function.grad x := by
    change (φ.toH1Function - extφ₁.toH1Function).grad x = _
    rw [H1Function.sub_grad]
    rfl
  let p (x : Vec d) (u : Vec d) := vecDot (φ.toH1Function.grad x) (matVecMul (j x) u)
  have hi {f : Vec d → Vec d} (hf : MemVectorL2 U f) : IntegrableOn (fun x ↦ p x (f x)) U :=
    integrableOn_vecDot_of_memVectorL2 φ.toH1Function.grad_memVectorL2
      (memLp_twoLevel_shell_mulVec j hf)
  have h₁ : (∫ x in U, p x (v + F x)) =
      (∫ x in U, p x (v + t)) + ∫ x in U, p x (F x - t) := by
    have hdiff : IntegrableOn (fun x ↦ p x (F x - t)) U :=
      hi (hF.sub (memLp_two_const_cube b m t))
    rw [← integral_add (hi (memLp_two_const_cube b m (v + t))) hdiff]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change vecDot (φ.toH1Function.grad x) (matVecMul (j x) (v + F x)) =
      vecDot (φ.toH1Function.grad x) (matVecMul (j x) (v + t)) +
        vecDot (φ.toH1Function.grad x) (matVecMul (j x) (F x - t))
    rw [← vecDot_add_right, ← show matVecMul (j x) ((v + t) + (F x - t)) =
      matVecMul (j x) (v + t) + matVecMul (j x) (F x - t) from Matrix.mulVec_add ..]
    congr 2
    abel
  have h₂ : (∫ x in W, vecDot (φ₁.toH1Function.grad x) (matVecMul (j x) (v + t))) =
      ∫ x in U, vecDot (extφ₁.toH1Function.grad x) (matVecMul (j x) (v + t)) := by
    have he (x : Vec d) : vecDot (extφ₁.toH1Function.grad x) (matVecMul (j x) (v + t)) =
        W.indicator (fun x ↦ vecDot (φ₁.toH1Function.grad x) (matVecMul (j x) (v + t))) x := by
      change vecDot (W.indicator φ₁.toH1Function.grad x) _ = _
      by_cases hx : x ∈ W
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hh := integral_congr_ae (μ := volume.restrict U) (.of_forall he)
    rw [setIntegral_indicator hWm, Set.inter_eq_self_of_subset_right hWU] at hh
    exact hh.symm
  rw [h₁, h₂]
  have hi₀ := hi (memLp_two_const_cube b m (v + t))
  have hi₁ := integrableOn_vecDot_of_memVectorL2 extφ₁.toH1Function.grad_memVectorL2
    (memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m (v + t)))
  have heq : (∫ x in U, vecDot (w.toH1Function.grad x) (matVecMul (j x) (v + t))) =
      (∫ x in U, p x (v + t)) - ∫ x in U, vecDot (extφ₁.toH1Function.grad x) (matVecMul (j x) (v + t)) := by
    rw [← integral_sub hi₀ hi₁]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    change vecDot (w.toH1Function.grad x) (matVecMul (j x) (v + t)) =
      p x (v + t) - vecDot (extφ₁.toH1Function.grad x) (matVecMul (j x) (v + t))
    rw [hg]
    change vecDot (φ.toH1Function.grad x - extφ₁.toH1Function.grad x) _ = _
    simp only [p, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  ring

/-- The entrywise split corresponding to the three estimates in AZ Step 2. -/
theorem twoLinearSlope_entry_ae_eq_three_pairings (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ) (hc : c ≤ L)
    (i : pairIndex d n L' L m) (r s : Fin d) :
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let z := latticePt n i.1.2
    let U := cube b m
    let W := cube y L
    let V := cube z L'
    let I := cube y (L - 2)
    let hWU : W ⊆ U :=
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    let D (a : Fin d) (x : Vec d) := 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot (basisVec a) (x - z)
    ∀ (φ : Fin d → H10Function U) (φ₁ : H10Function W),
      (∀ a (v : H10Function U), ∫ x in U, vecDot ((φ a).toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, D a x * v x) →
      (∀ v : H10Function W, ∫ x in W, vecDot (φ₁.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, D r x * v x) →
      let w := φ r - h10ExtendToSuperset φ₁ (cube_isDomain y L).1.measurableSet hWU
      let F (ω : ℤ → ShellField d) (x : Vec d) := matVecMul (upperBandGradient M b L m ω x) (basisVec s)
      let T (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat I (upperBandGradient M b L m ω)) (basisVec s)
      ∀ᵐ ω ∂M.P.toMeasure, twoLinearSlope M hs c i ω r s =
        (∑ k ∈ Finset.Ioc L m, upperShellTheta (sigmaBar M L) (cube_isDomain b m) I
          (fun a ↦ (φ a).toH1Function.grad) (ω k) r s) -
        (sigmaBar M c)⁻¹ * ((∑ k ∈ Finset.Ioc c L, ∫ x in U,
          vecDot (w.toH1Function.grad x) (matVecMul (ω k x) (basisVec s + T ω))) +
          ∑ k ∈ Finset.Ioc c L, ∫ x in U,
            vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x) (F ω x - T ω))) := by
  intro b y z U W V I hWU D φ φ₁ hφ hφ₁ w F T
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hIU : I ⊆ U :=
    (subcube_subset_cube (x := 0) (k := L) (by omega) hs.2.2 (by simpa using i.2.1)).2.1
  let ξ := basisVec s
  filter_upwards [vecDot_twoLinearSlope_ae_eq_shell_pairings M hs c hc i ξ (basisVec r)
      (φ r) φ₁ (hφ r) hφ₁,
    twoPsi_gradient_ae_eq_upperBandGradient M n L m hs.2.2 ξ,
    blockFresh_ae_eq_upperBandAverage M hs i] with ω hp hF hT
  have hf : MemVectorL2 U (F ω) := (Lp.memLp _).ae_eq hF
  simp only [vecDot_basisVec_left, Finset.sum_apply] at hp
  have hentry (A : Mat d) : matVecMul A ξ r = A r s := congrFun (Matrix.mulVec_single_one A s) r
  rw [hentry] at hp
  have hTi : matVecMul (1 + blockFresh M hs i ω) ξ = ξ + T ω := by
    rw [add_matVecMul, show matVecMul (1 : Mat d) ξ = ξ from Matrix.one_mulVec ξ, hT]
  have hψ := upperShellTheta_entry_fit_sub_average (hVW.trans hWU) I hIU φ hφ
    (Annealed.sigmaBar M L).2
  have hF' (k : ℤ) :
      ∫ x in U, vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x)
        (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (twoPsi M n L m ω ξ)) x)) =
      ∫ x in U, vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x) (ξ + F ω x)) :=
    integral_congr_ae (hF.mono fun x hx ↦ congrArg (fun v ↦
      vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x) (ξ + v))) hx)
  let a : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
  let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
  let ψ (j : ShellField d) := solutionZeroTrace U (cube_isDomain b m) a ha 0
    ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m ξ)).toLp _)
  let fit (u : ZeroTraceSobolev U) := affineSlope V (cube_isDomain z L')
    (((Lp.memLp u.toL2).mono_measure (Measure.restrict_mono (hVW.trans hWU) le_rfl)).toLp u.toL2)
  let avg (u : ZeroTraceSobolev U) :=
    volumeAverageVec I (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u))
  change twoLinearSlope M hs c i ω r s =
    (∑ k ∈ Finset.Ioc L m, (fit (ψ (ω k)) - avg (ψ (ω k))) r) -
    (sigmaBar M c)⁻¹ *
      ((∑ k ∈ Finset.Ioc c L, ∫ x in U, vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x)
        (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (twoPsi M n L m ω ξ)) x))) -
        ∑ k ∈ Finset.Ioc c L, ∫ x in W, vecDot (φ₁.toH1Function.grad x)
          (matVecMul (ω k x) (matVecMul (1 + blockFresh M hs i ω) ξ))) at hp
  have hFit : (∑ k ∈ Finset.Ioc L m, (fit (ψ (ω k)) - avg (ψ (ω k))) r) =
      ∑ k ∈ Finset.Ioc L m, upperShellTheta (sigmaBar M L) (cube_isDomain b m) I
        (fun a ↦ (φ a).toH1Function.grad) (ω k) r s :=
    Finset.sum_congr rfl fun k _ ↦ hψ (ω k) r s
  rw [hFit, hTi] at hp
  simp_rw [hF'] at hp
  rw [hp]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ twoLevel_spatial_pairing_split hWU (φ r) φ₁ (ω k) ξ (T ω) hf

end AnomalousScaling.TwoLevel
