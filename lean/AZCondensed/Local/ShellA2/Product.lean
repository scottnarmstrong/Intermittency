module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section3.Cutoff.Control
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Mathlib.Analysis.Matrix.Normed
import AZCondensed.Local.ShellA.Product
import AZCondensed.Local.ShellA2.Harmonic
import AZCondensed.Local.ShellB.ForcingNorm
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBound
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Homogenization.Ambient.CoefficientFieldHilbert

/-! The fractional norm of a smooth shell field times a gradient. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

private theorem fresh_gradient_deriv_bound {d : ℕ} (v : Vec d → ℝ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (a : Vec d) :
    let G (y : Vec d) := HilbertVec.ofVec (euclideanGradient v y + a)
    ContDiff ℝ 1 G ∧
    ∀ y u, ‖fderiv ℝ G y u‖ ≤ d *
      ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ *
      euclideanNorm u := by
  intro G
  let E := EuclideanSpace ℝ (Fin d)
  let V : E → ℝ := v ∘ toEuc.symm
  let P : (E →L[ℝ] ℝ) →L[ℝ] HilbertVec d :=
    (HilbertVec.ofVecL d).comp (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.apply ℝ ℝ (toEuc (basisVec i) : E))
  have hP (f : E →L[ℝ] ℝ) : ‖P f‖ ≤ d * ‖f‖ := by
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    have he : ‖toEuc (basisVec i : Vec d)‖ = 1 := by rw [toEuc_basisVec, PiLp.norm_single, norm_one]
    exact (f.le_opNorm _).trans_eq (by rw [he, mul_one])
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := hv.comp toEuc.symm.contDiff
  have hf : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by simp)
  have he : G = fun y ↦ P (fderiv ℝ V (toEuc y)) + HilbertVec.ofVec a := by
    funext y
    have hcomp : V ∘ (toEuc : Vec d → E) = v := by
      funext x
      simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hgrad : euclideanGradient v y = fun i ↦ fderiv ℝ V (toEuc y) (toEuc (basisVec i)) := by
      funext i
      unfold euclideanGradient euclideanCoordDeriv
      rw [← hcomp, fderiv_comp_toEuc]
      rfl
    change HilbertVec.ofVecL d (euclideanGradient v y + a) = _
    rw [map_add, hgrad]
    rfl
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (P.contDiff.comp (hf.comp toEuc.contDiff)).add contDiff_const
  · intro y u
    rw [he]
    have h := (P.hasFDerivAt.comp y (((hf.differentiable (by norm_num) (toEuc y)).hasFDerivAt).comp y
      toEuc.toContinuousLinearMap.hasFDerivAt)).add_const (HilbertVec.ofVec a)
    change ‖fderiv ℝ (fun y ↦ (P ∘ fderiv ℝ V ∘ (toEuc : Vec d → E)) y + HilbertVec.ofVec a) y u‖ ≤ _
    rw [h.fderiv]
    change ‖P (fderiv ℝ (fderiv ℝ V) (toEuc y) (toEuc u))‖ ≤ _
    exact (hP _).trans (by
      rw [mul_assoc, euclideanNorm_eq_norm_ofVec]
      exact mul_le_mul_of_nonneg_left
        (show _ ≤ _ from (ContinuousLinearMap.le_opNorm _ (toEuc u))) (by positivity))

/-- The product estimate with the shell norms taken on a surrounding cube.
A pointwise value-plus-derivative bound for the gradient factor suffices. -/
private theorem exists_fracFullNorm_shell_gradient_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z x : Vec d) (m i L : ℤ), cube x i ⊆ cube z m →
    ∀ (K : ShellField d) (v : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) v →
    ∀ (a : Vec d) (B : ℝ), 0 ≤ B →
    (∀ y ∈ cube x i, euclideanNorm (euclideanGradient v y + a) +
      (3 : ℝ) ^ L * ‖fderiv ℝ (fderiv ℝ (v ∘ (toEuc.symm :
        EuclideanSpace ℝ (Fin d) → Vec d))) (toEuc y)‖ ≤ B) →
    let T := ShellField.translate z K
    Prelim.fracFullNorm L (cube x i) (fun y ↦ matVecMul (K y) (euclideanGradient v y + a)) ≤
      ENNReal.ofReal (C * (Cutoff.localCubeControl m T + (3 : ℝ) ^ L * localCubeDerivNorm m T) * B) := by
  obtain ⟨C, hC, HC⟩ := exists_fracFullNorm_clm_apply_le d
  refine ⟨C * (1 + d), by positivity, ?_⟩
  intro z x m i L hsub K v hv a B hB hbound T
  let A (y : Vec d) := matToHilbertOperator d (K y)
  let G (y : Vec d) := HilbertVec.ofVec (euclideanGradient v y + a)
  have hA : ContDiff ℝ 1 A := (matToHilbertOperator d).contDiff.comp
    (K.contDiff_two.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨hG, hDG⟩ := fresh_gradient_deriv_bound v hv a
  let a₀ := Cutoff.localCubeControl m T
  let a₁ := localCubeDerivNorm m T
  have ha₀ : 0 ≤ a₀ := Cutoff.localCubeControl_nonneg _ _
  have ha₁ : 0 ≤ a₁ := localCubeDerivNorm_nonneg _ _
  have hS : IsOpenBoundedConvexDomain (cube x i) := by
    obtain ⟨ho, hb, _⟩ := Model.cube_isDomain x i
    refine ⟨ho, hb.isBoundedDomain, ?_⟩
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  have hscale : 0 < (3 : ℝ) ^ L := by positivity
  have hK (y : Vec d) (hy : y ∈ cube x i) :
      ‖A y‖ ≤ a₀ ∧ ∀ u, ‖fderiv ℝ A y u‖ ≤ a₁ * euclideanNorm u := by
    have hy' := (mem_cubeSetAt_iff.mp (hsub hy))
    constructor
    · change matrixOperatorNorm (K y) ≤ _
      have h := matrixOperatorNorm_le_localCubeControl_cubeSet m T (openCubeSet_subset_cubeSet _ hy')
      change matrixOperatorNorm (K (y - z + z)) ≤ _ at h
      rwa [sub_add_cancel] at h
    · intro u
      change ‖fderiv ℝ (matToHilbertOperator d ∘ K) y u‖ ≤ _
      rw [((matToHilbertOperator d).hasFDerivAt.comp y (K.hasFDerivAt y)).fderiv]
      have hder := matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z m K (hsub hy)
      change matrixOperatorNorm (K.deriv y u) ≤ _
      have hnorm : vecNorm u = euclideanNorm u := by
        rw [euclideanNorm, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
      refine (matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm (K.deriv y) u).trans ?_
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right hder (euclideanNorm_nonneg _)
  have hV (y : Vec d) (hy : y ∈ cube x i) :
      ‖G y‖ ≤ B ∧ ∀ u, ‖fderiv ℝ G y u‖ ≤ (d * (B / (3 : ℝ) ^ L)) * euclideanNorm u := by
    have H := hbound y hy
    refine ⟨(euclideanNorm_eq_norm_ofVec _).symm.trans_le
      ((le_add_of_nonneg_right (by positivity)).trans H), fun u ↦ (hDG y u).trans ?_⟩
    have h := (le_div_iff₀ hscale).2
      ((mul_comm _ _).trans_le ((le_add_of_nonneg_left (euclideanNorm_nonneg _)).trans H))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      (euclideanNorm_nonneg _)
  have h := HC hS (Model.cube_isDomain x i).2.2 L A G hA hG a₀ a₁ B
    ((d : ℝ) * (B / (3 : ℝ) ^ L)) ha₀ ha₁ hB (by positivity) hK hV
  change Prelim.fracFullNorm L (cube x i) (fun y ↦ matVecMul (K y) (euclideanGradient v y + a)) ≤ _ at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (3 : ℝ) ^ L * ((d : ℝ) * (B / (3 : ℝ) ^ L)) = d * B by field_simp]
  apply le_of_eq
  ring

/-- Equation (7.17). The normalized mixed norm of the smooth product is bounded by the fresh norm
times the comparison error. -/
theorem fresh_harmonic_product_norm_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (J : ℕ) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d) (η ξ : Vec d),
      let r := freshComparisonHarmonicDefect M z x m i hx ω η
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let σ := ENNReal.ofReal (sigmaBar M L)
      let K := ShellField.sum (Finset.Ioc L m) ω
      let V := fun y ↦ harmonicCubeGrad M z m ω η y -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y - ξ
      σ⁻¹ * Prelim.fracFullNorm L (cube x i) (fun y ↦ matVecMul (K y) (V y)) ≤
        (C : ℝ≥0∞) * κ * Z := by
  obtain ⟨A, hA, HA⟩ := fresh_comparison_harmonic_derivatives d
  obtain ⟨B, hB, HB⟩ := exists_fracFullNorm_shell_gradient_le d
  refine ⟨(B * A).toNNReal, ?_⟩
  intro M J z x m i L hLi him hx hS ω η ξ r κ Z σ K V
  obtain ⟨v, hv, hvae, hpoint, _⟩ := HA M J z x m i L hLi him hx hS ω η ξ
  let T := ShellField.translate z K
  let Z₀ := freshComparisonError M J z x m i L hx ω η ξ
  have hSnon : (cube x i).Nonempty := (Model.cube_isDomain x i).2.2
  obtain ⟨y, hy⟩ := hSnon
  have hAZ : 0 ≤ A * Z₀ :=
    (add_nonneg (euclideanNorm_nonneg _) (by positivity)).trans (hpoint y hy)
  have hZ : 0 ≤ Z₀ := nonneg_of_mul_nonneg_right hAZ hA
  have h := HB z x m i L hS K v hv (η - ξ) (A * Z₀) hAZ hpoint
  rw [← fracFullNorm_congr_ae L (hvae.mono fun y hy ↦ congrArg (matVecMul (K y)) hy)]
  refine (mul_le_mul' le_rfl h).trans ?_
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have h₀ := Cutoff.localCubeControl_nonneg m T
  have h₁ := localCubeDerivNorm_nonneg m T
  have h₂ := localCubeSecondDerivNorm_nonneg m T
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  dsimp only [κ, Z, σ, freshShellDerivativeNorm]
  rw [← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (B * A) * ((sigmaBar M L)⁻¹ *
    (Cutoff.localCubeControl m T + (3 : ℝ) ^ L * localCubeDerivNorm m T +
      (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m T)) * Z₀
  nlinarith only [show 0 ≤ (B * A) * ((sigmaBar M L)⁻¹ *
    ((3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m T)) * Z₀ by positivity]

end AZCondensed.Local
