module

public import SpontaneousStochasticity.Energygood.SignedDerivative
public import SpontaneousStochasticity.Perturb.DivergenceBound
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.CoarseObservables.Annealed
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity

/-! # Pointwise divergence bounds for the oriented normalized upper block -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Interfaces Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.ErrorComparison
open scoped Matrix.Norms.Elementwise

private theorem energygood_derivative_gauge_terms {d : ℕ} (f : ShellField d)
    (Q : TriadicCube d) {η : ℝ} (h : Blocks.blockDerivativeSize Q.scale (cubeBasePoint Q) f ≤ η) :
    (∀ x ∈ openCubeSet Q, ShellField.matrixDerivativeNorm (f.deriv x) ≤ η / (3 : ℝ) ^ Q.scale) ∧
    ∀ x ∈ openCubeSet Q, ShellField.matrixSecondDerivativeNorm (f.secondDeriv x) ≤
      η / ((3 : ℝ) ^ Q.scale) ^ 2 := by
  let r := (3 : ℝ) ^ Q.scale
  have hr : 0 < r := by dsimp [r]; positivity
  let U := openCubeSet Q
  let D := fun x => ShellField.matrixDerivativeNorm (f.deriv x)
  let H := fun x => ShellField.matrixSecondDerivativeNorm (f.secondDeriv x)
  have hc := CoarseObservables.cutoff_isCompact_closure_openCubeSet Q
  have hd : BddAbove (Set.range fun x : U => D x) := by
    refine (hc.bddAbove_image (ShellField.matrixDerivativeNorm_continuous.comp f.deriv.continuous).continuousOn).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, subset_closure x.2, rfl⟩
  have hh : BddAbove (Set.range fun x : U => H x) := by
    refine (hc.bddAbove_image (ShellField.matrixSecondDerivativeNorm_continuous.comp f.secondDeriv.continuous).continuousOn).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, subset_closure x.2, rfl⟩
  have hD : fderiv ℝ f = f.deriv := funext fun x => (f.hasFDerivAt x).fderiv
  have hH : fderiv ℝ f.deriv = f.secondDeriv := funext fun x => (f.deriv_hasFDerivAt x).fderiv
  have hHD : fderiv ℝ (fderiv ℝ f) = f.secondDeriv := by rw [hD]; exact hH
  have he₁ := congrArg (fun F : Vec d → ShellField.MatrixDerivative d =>
     ⨆ x : openCubeSet Q, ShellField.matrixDerivativeNorm (F x.1)) hD
  have he₂ := congrArg (fun F : Vec d → ShellField.MatrixSecondDerivative d =>
     ⨆ x : openCubeSet Q, ShellField.matrixSecondDerivativeNorm (F x.1)) hHD
  have he : Blocks.blockDerivativeSize Q.scale (cubeBasePoint Q) f =
      (3 : ℝ) ^ Q.scale * (⨆ x : U, D x) +
        (3 : ℝ) ^ (2 * Q.scale) * (⨆ x : U, H x) := by
    rw [Blocks.blockDerivativeSize, ← Composite.composite_openCubeSet_eq]
    exact congrArg₂ (· + ·) (congrArg ((3 : ℝ) ^ Q.scale * ·) he₁)
      (congrArg ((3 : ℝ) ^ (2 * Q.scale) * ·) he₂)
  rw [he, two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← pow_two] at h
  change r * (⨆ x : U, D x) + r ^ 2 * (⨆ x : U, H x) ≤ η at h
  have h₁ : 0 ≤ ⨆ x : U, D x := Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _
  have h₂ : 0 ≤ ⨆ x : U, H x := Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _
  constructor
  · intro x hx
    apply (le_div_iff₀ hr).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_ciSup hd (⟨x, hx⟩ : U)) hr.le).trans
      ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) h₂)).trans h)
  · intro x hx
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_ciSup hh (⟨x, hx⟩ : U)) (sq_nonneg r)).trans
      ((le_add_of_nonneg_left (mul_nonneg hr.le h₁)).trans h)

private theorem energygood_divergence_eq {d : ℕ} (f : Vec d → Mat d) :
    Blocksetup.blockColumnDivergence f = matFieldDiv f := by
  rfl

/-- The two scaled derivative bounds give the value and Lipschitz bounds for
the column divergence on each of the four concentric cubes. -/
theorem block_load_divergence_bounds {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 k : ℤ) (hk : k ≤ m + 3)
    (ω : ShellSequence d) (adjoint : Bool) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : Blocks.upperBlockDerivativeSize P hP ν m h h0 ω ≤ η) :
    let Q := originCube d k
    let r : ℝ := (3 : ℝ) ^ k
    let B := Blocksetup.blockColumnDivergence
      (fun x => Compare.comparisonOrient adjoint (Blocks.normalizedUpperBlock P hP ν m h h0 ω x))
    Continuous B ∧
    (∀ x ∈ openCubeSet Q, ‖HilbertVec.ofVec (B x)‖ ≤ (d : ℝ) ^ 2 * η / r) ∧
    ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
      ‖HilbertVec.ofVec (B x - B y)‖ ≤ (d : ℝ) ^ 5 * η / r ^ 2 * euclideanDist x y := by
  intro Q r B
  let g := ShellField.scale (effectiveDiffusivity P hP m ν : ℝ)⁻¹
    (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω (m + h0) (m + h))
  let f := if adjoint then g.negate else g
  have hEq : (fun x => Compare.comparisonOrient adjoint (Blocks.normalizedUpperBlock P hP ν m h h0 ω x))
      = (f : Vec d → Mat d) := by
    rw [Blocks.normalizedUpperBlock_eq_shellField]
    funext x
    cases adjoint
    · rfl
    · exact (g.skew x).trans (ShellField.negate_apply g x).symm
  have hB : B = matFieldDiv f := by
    dsimp only [B]
    rw [hEq, energygood_divergence_eq]
  have htop : Blocks.blockDerivativeSize (m + 3) 0 f ≤ η := by
    rw [Blocks.upperBlockDerivativeSize, Blocks.normalizedUpperBlock_eq_shellField] at hsmall
    cases adjoint
    · exact hsmall
    · change Blocks.blockDerivativeSize (m + 3) 0 (g.negate : Vec d → Mat d) ≤ η
      have H := Composite.composite_blockDerivativeSize_negate (originCube d (m + 3)) g
      rw [energygood_origin_basePoint] at H
      exact H.le.trans hsmall
  let R := originCube d (m + 3)
  let j := (m + 3 - k).toNat
  have hscale : R.scale - (j : ℤ) = k := by dsimp [R, j, originCube]; omega
  have hdesc : Q ∈ descendantsAtScale R (R.scale - (j : ℤ)) := by
    rw [hscale]
    exact originCube_mem_descendantsAtScale hk
  have hloc : Blocks.blockDerivativeSize Q.scale (cubeBasePoint Q) f ≤ η := by
    have H := Composite.composite_blockDerivativeSize_descendant R Q j hdesc f
    have hbound : (3 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (show -(j : ℤ) ≤ 0 by omega)
    exact H.trans ((mul_le_mul_of_nonneg_left
      (show Blocks.blockDerivativeSize R.scale (cubeBasePoint R) f ≤ η by
        rw [show cubeBasePoint R = 0 from energygood_origin_basePoint _]
        exact htop) (by positivity)).trans
      (mul_le_of_le_one_left hη hbound))
  obtain ⟨hD, hH⟩ := energygood_derivative_gauge_terms f Q hloc
  let U := openCubeSet Q
  have hU := isOpen_openCubeSet Q
  have hfd : ContDiff ℝ 1 f := f.contDiff_two.of_le (by norm_num)
  have hfderiv (x : Vec d) (hx : x ∈ U) :
      fderivWithin ℝ f (closure U) x = f.deriv x := by
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hx) subset_closure)]
    exact (f.hasFDerivAt x).fderiv
  obtain ⟨hS, hDiff⟩ := Perturb.perturb_matFieldDiv_bounds hU hfd.contDiffOn
  rw [hB]
  refine ⟨continuous_pi fun i => continuous_matFieldDiv_apply (contDiff_one_shellField_entry f) i, ?_, ?_⟩
  · intro x hx
    have H := hS x hx
    rw [hfderiv x hx] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hD x hx) (sq_nonneg _)).trans_eq (mul_div_assoc _ _ _).symm)
  · intro x hx y hy
    have H := hDiff x hx y hy
    rw [hfderiv x hx, hfderiv y hy] at H
    change ‖(HilbertVec.ofVecL d) (matFieldDiv f x) - (HilbertVec.ofVecL d) (matFieldDiv f y)‖ ≤ _ at H
    change ‖(HilbertVec.ofVecL d) (matFieldDiv f x - matFieldDiv f y)‖ ≤ _
    rw [map_sub]
    refine H.trans ?_
    have h₂ (z : Vec d) (hz : z ∈ U) : ‖f.secondDeriv z‖ ≤ (d : ℝ) * (η / r ^ 2) :=
      (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
        (mul_le_mul_of_nonneg_left (hH z hz) (Nat.cast_nonneg _))
    have hv := (convex_openCubeSet Q).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f.deriv) (f' := f.secondDeriv)
      (fun z _ => (f.deriv_hasFDerivAt z).hasFDerivWithinAt) h₂ hy hx
    have he : ‖x - y‖ ≤ euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_le_norm_ofVec _
    calc
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ‖f.deriv x - f.deriv y‖) :=
        mul_le_mul_of_nonneg_left (ShellField.matrixDerivativeNorm_le_sq_mul_norm _) (sq_nonneg _)
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((d : ℝ) * (η / r ^ 2) * euclideanDist x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hv.trans (mul_le_mul_of_nonneg_left he (by positivity))) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring

end SpontaneousStochasticity.Energygood
