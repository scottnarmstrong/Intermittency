module

public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Frozen.gradMatrix_ae_eq_iff
import IntermittentField.Inviscid.Scaling.Average
import IntermittentField.Second.Compare.Scale
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The four sign fields in the coordinates of `D` (`sections/10-second.tex:13-17`)

For `b₀ b₁ : Bool` (`true` = the shell is negated, `s = -1`) let `a_m^{b₀b₁}` be `coeffField ν m` of the
flipped shells, `A_{b₀b₁}(x) = σ⁻¹ a_m^{b₀b₁}(3^m x)` and `u_{b₀b₁} = ℓ_e + z_{b₀b₁}`, the solution on `D` of
`-∇·A∇u = 0`, `z ∈ H¹₀(D)`. `sopath_fields`: `B_{b₀b₁} e = e + ∇z_{b₀b₁}` in `D` (a.e., after
`x ↦ 3^m x`), and `z` solves the weak equation of `A_{b₀b₁}`. The gradient is the dilation of the
gradient at scale `m` (AZ `inner_solutionGrad_dilation`, with the constant `c = σ⁻¹`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Fresh
open scoped Pointwise
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form

variable {d : ℕ}

/-- `A_{b₀b₁}(x) = σ⁻¹ a_m^{b₀b₁}(3^m x)`: the field of the flipped shells in the coordinates of `D`
(`sections/10-second.tex:13-14`, (e.second.fields)). -/
@[expose] noncomputable def sopathCoeff (ν σ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (b₀ b₁ : Bool)
    (ω : ℤ → ShellField d) : CoeffField d :=
  fun x ↦ σ⁻¹ • (coeffField ν m (flipShells m k₀ k₁ b₀ b₁ ω) : CoeffField d) ((3 : ℝ) ^ m • x)

/-- `A_{b₀b₁}` is uniformly elliptic on `D`. -/
theorem sopath_isUniformlyElliptic [NeZero d] {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℤ)
    (k₀ k₁ : ℕ) (b₀ b₁ : Bool) (ω : ℤ → ShellField d) :
    IsUniformlyElliptic (cube (0 : Vec d) 0) (sopathCoeff ν σ m k₀ k₁ b₀ b₁ ω) :=
  socomp_isUniformlyElliptic_scale
    (coeffField_isUniformlyElliptic hν m _ (cube_isDomain 0 m).2.1) hσ

/-- `A_{b₀b₁}` has symmetric part `(ν/σ) I`. -/
theorem sopath_symmPart (ν σ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (b₀ b₁ : Bool) (ω : ℤ → ShellField d)
    (x : Vec d) :
    symmPart (sopathCoeff ν σ m k₀ k₁ b₀ b₁ ω x) = (ν / σ) • (1 : Mat d) := by
  have h := AnomalousScaling.FirstOrder.osa_symmPart_coeffField ν m (flipShells m k₀ k₁ b₀ b₁ ω) ((3 : ℝ) ^ m • x)
  ext i j
  have := congrFun (congrFun h i) j
  simp only [symmPart, sopathCoeff, Matrix.smul_apply, smul_eq_mul] at this ⊢
  linear_combination σ⁻¹ * this

/-- **The four sign fields (`sopath_fields`).** For every realization `ω`, `σ > 0`, `ν > 0`, there is
`z ∈ H¹₀(D)` with `B_{b₀b₁} e = e + ∇z` a.e. in `D` (where `B = gradMatrix hν m (flipShells …)` is
evaluated at `3^m y`), and `z` solves `∫_D A_{b₀b₁}(e + ∇z)·∇φ = 0` for all `φ ∈ H¹₀(D)`: so
`u = ℓ_e + z` solves `-∇·A_{b₀b₁}∇u = 0` in `D`. -/
theorem sopath_fields [NeZero d] {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (m : ℤ) (k₀ k₁ : ℕ)
    (b₀ b₁ : Bool) (ω : ℤ → ShellField d) (e : Vec d) :
    ∃ z : H10Function (cube (0 : Vec d) 0),
      (∀ᵐ y ∂volume.restrict (cube (0 : Vec d) 0),
        matVecMul (gradMatrix hν m (flipShells m k₀ k₁ b₀ b₁ ω) ((3 : ℝ) ^ m • y)) e = e + z.grad y) ∧
      ∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0,
          vecDot (matVecMul (sopathCoeff ν σ m k₀ k₁ b₀ b₁ ω y) (e + z.grad y)) (φ.grad y) = 0 := by
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hV : cube (0 : Vec d) m = (3 : ℝ) ^ m • cube (0 : Vec d) 0 := by
    simpa only [zero_add] using zero_cube_dilation (d := d) 0 m
  have ha := sopath_isUniformlyElliptic hν hσ m k₀ k₁ b₀ b₁ ω
  let w := solutionZeroTrace (cube (0 : Vec d) 0) (cube_isDomain 0 0)
    (sopathCoeff ν σ m k₀ k₁ b₀ b₁ ω) ha e 0
  obtain ⟨z, -, hz⟩ := sodir_exists_h10 w
  have hgrad := inner_solutionGrad_dilation hr hV (isOpenBoundedConvexDomain_cube_zero 0)
    (hV ▸ isOpenBoundedConvexDomain_cube_zero m) (cube_isDomain 0 0) (cube_isDomain 0 m)
    (coeffField_isUniformlyElliptic hν m (flipShells m k₀ k₁ b₀ b₁ ω) (cube_isDomain 0 m).2.1) ha
    (fun x ↦ rfl) e
  have hq := ivscale_quasiMeasurePreserving hr (cube (0 : Vec d) 0)
  rw [← hV] at hq
  have hJ := ((gradMatrix_ae_eq_iff hν m (flipShells m k₀ k₁ b₀ b₁ ω) _).1
    Filter.EventuallyEq.rfl) e
  refine ⟨z, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hgrad, hq.ae hJ, hz] with y h1 h2 h3
    rw [h2, ← h1, h3]
    rfl
  · have hw := (eq_solution_iff (cube (0 : Vec d) 0) (cube_isDomain 0 0) _ ha e 0 w).1 rfl
      (ZeroTraceSobolev.ofH10Function φ)
    have h0 : ∫ x in cube (0 : Vec d) 0, vecDot ((0 : VectorL2 (cube (0 : Vec d) 0)) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) x)
        = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0))] with x hx
      rw [hx]
      simp [vecDot]
    rw [h0, neg_zero] at hw
    rw [← hw]
    refine integral_congr_ae ?_
    filter_upwards [hz, sodir_grad_ofH10 φ] with y h1 h2
    rw [h1, ← h2]

end IntermittentField
