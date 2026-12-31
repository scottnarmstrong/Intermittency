module

public import SpontaneousStochasticity.Gaussian.Tail.SmoothingBound
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The deterministic J2 bound on the good set

Convolution commutes with the first two spatial derivatives. Each matrix entry
is controlled by the sheet energy, which also bounds the Euclidean induced
norms occurring in the J2 observable.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Set
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {psi : Vec d → ℝ}

/-- Spatial constant for the weighted J2 norm. The positive slack also covers
zero-dimensional and degenerate kernels. -/
@[expose] noncomputable def gaussianTailProfileConstant (d : ℕ) (psi : Vec d → ℝ) : ℝ :=
  1 + 2 * (d : ℝ) ^ 2 * (gaussianTailKernelNorm (profileMixedDerivative psi) +
    Real.sqrt d * gaussianTailKernelNorm (fderiv ℝ (profileMixedDerivative psi)) +
    (d : ℝ) * gaussianTailKernelNorm (fderiv ℝ (fderiv ℝ (profileMixedDerivative psi))))

theorem gaussianTailProfileConstant_pos (d : ℕ) (psi : Vec d → ℝ) :
    0 < gaussianTailProfileConstant d psi := by
  unfold gaussianTailProfileConstant gaussianTailKernelNorm
  positivity

private noncomputable def tailEntryProjection (i k : Fin d) : Mat d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))

private theorem tailEntry_fderiv (j : ShellField d) (x v : Vec d) (i k : Fin d) :
    fderiv ℝ (fun y => j y i k) x v = j.deriv x v i k := by
  have he := ((tailEntryProjection i k).hasFDerivAt.comp x (j.hasFDerivAt x)).fderiv
  exact congrArg (fun D : Vec d →L[ℝ] ℝ => D v) he

private theorem tailEntry_secondFDeriv (j : ShellField d) (x u v : Vec d) (i k : Fin d) :
    fderiv ℝ (fderiv ℝ (fun y => j y i k)) x u v = j.secondDeriv x u v i k := by
  let L : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hD : HasFDerivAt (fun y => j.deriv y v)
      ((ContinuousLinearMap.apply ℝ (Mat d) v).comp (j.secondDeriv x)) x :=
    (ContinuousLinearMap.apply ℝ (Mat d) v).hasFDerivAt.comp x (j.deriv_hasFDerivAt x)
  have he : (fun y => L (fderiv ℝ (fun z => j z i k) y)) =
      (fun y => tailEntryProjection i k (j.deriv y v)) := by
    funext y
    exact tailEntry_fderiv j y v i k
  have hf : ContDiff ℝ 2 (fun y => j y i k) :=
    (tailEntryProjection i k).contDiff.comp j.contDiff_two
  have hleft' := (L.hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => L (fderiv ℝ (fun z => j z i k) y)) x = _ at hleft'
  rw [he] at hleft'
  have hright := ((tailEntryProjection i k).hasFDerivAt.comp x hD).fderiv
  have hEq := hleft'.symm.trans hright
  exact congrArg (fun D : Vec d →L[ℝ] ℝ => D u) hEq

private theorem tail_convolution_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : Vec d → E} {F : Vec d → ℝ}
    (hcp : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (hF : LocallyIntegrable F volume) :
    fderiv ℝ (gaussianSheetSmooth p F) = gaussianSheetSmooth (fderiv ℝ p) F :=
  funext fun x => (hasFDerivAt_gaussianSheetSmooth hcp hp hF x).fderiv

private theorem tailMatrixNorm_le {A : Mat d} {C : ℝ}
    (h : ∀ i k, ‖A i k‖ ≤ C) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * C := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
  calc
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, C :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ring

private theorem tailDerivativeNorm_le {D : ShellField.MatrixDerivative d} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, vecNorm v ≤ 1 → matrixOperatorNorm (D v) ≤ C) :
    ShellField.matrixDerivativeNorm D ≤ C := by
  unfold ShellField.matrixDerivativeNorm ShellField.matrixDerivativeNormValueSet
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨o, rfl⟩
  cases o with
  | none => exact hC
  | some v => exact h v.1 v.2

private theorem tailCubeSup_le {f : Option (ShellField.UnitOpenCubePoint d) → ℝ} {C : ℝ}
    (h0 : f none ≤ C) (h : ∀ x, f (some x) ≤ C) : sSup (Set.range f) ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨o, rfl⟩
  cases o with
  | none => exact h0
  | some x => exact h x

private theorem tail_hval (hpsi : IsShellProfile d psi) {a : ℝ} (ha : 0 ≤ a)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
     (x : ShellField.UnitOpenCubePoint d) :
      matrixOperatorNorm (gaussianZeroShellField d a psi ω x.1) ≤
      (d : ℝ) ^ 2 * (2 * a * Real.sqrt (gaussianSheetEnergy d ω)) *
        gaussianTailKernelNorm (profileMixedDerivative psi) := by
  let p := profileMixedDerivative psi
  have hc : HasCompactSupport p :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 3 p := (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  have hs : tsupport p ⊆ tsupport psi := tsupport_profileMixedDerivative_subset psi
  rw [mul_assoc, mul_comm (2 * a * Real.sqrt (gaussianSheetEnergy d ω))
    (gaussianTailKernelNorm p)]
  apply tailMatrixNorm_le
  intro i k
  rw [gaussianZeroShellField_apply_of_good hpsi a hω]
  exact norm_gaussianSheetSmooth_skewSheetPath_le hpsi hp.continuous hc hs ha hω x i k

private theorem tail_hderiv (hpsi : IsShellProfile d psi) {a : ℝ} (ha : 0 ≤ a)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
     (x : ShellField.UnitOpenCubePoint d) (v : Vec d) (hv : vecNorm v ≤ 1) :
      matrixOperatorNorm ((gaussianZeroShellField d a psi ω).deriv x.1 v) ≤
      (d : ℝ) ^ 2 * (2 * a * Real.sqrt (gaussianSheetEnergy d ω)) *
        gaussianTailKernelNorm (fderiv ℝ (profileMixedDerivative psi)) := by
  let p := profileMixedDerivative psi
  let p₁ := fderiv ℝ p
  have hc : HasCompactSupport p :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 3 p := (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  have hp₁ : ContDiff ℝ 2 p₁ := hp.fderiv_right (by norm_num)
  have hs : tsupport p ⊆ tsupport psi := tsupport_profileMixedDerivative_subset psi
  have hs₁ : tsupport p₁ ⊆ tsupport psi := (tsupport_fderiv_subset ℝ).trans hs
  rw [mul_assoc, mul_comm (2 * a * Real.sqrt (gaussianSheetEnergy d ω))
    (gaussianTailKernelNorm p₁)]
  apply tailMatrixNorm_le
  intro i k
  let F := gaussianSkewSheetPath a i k ω
  have hj : (fun y => gaussianZeroShellField d a psi ω y i k) = gaussianSheetSmooth p F :=
    funext fun y => gaussianZeroShellField_apply_of_good hpsi a hω y i k
  rw [← tailEntry_fderiv, hj, tail_convolution_fderiv hc (hp.of_le (by norm_num))
    (locallyIntegrable_gaussianSkewSheetPath hω a i k)]
  exact ((ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((ShellField.norm_vec_le_vecNorm v).trans hv))).trans
    (norm_gaussianSheetSmooth_skewSheetPath_le hpsi hp₁.continuous (hc.fderiv ℝ) hs₁ ha hω x i k)

private theorem tail_hsecond (hpsi : IsShellProfile d psi) {a : ℝ} (ha : 0 ≤ a)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
     (x : ShellField.UnitOpenCubePoint d) (u v : Vec d)
      (hu : vecNorm u ≤ 1) (hv : vecNorm v ≤ 1) :
      matrixOperatorNorm ((gaussianZeroShellField d a psi ω).secondDeriv x.1 u v) ≤
      (d : ℝ) ^ 2 * (2 * a * Real.sqrt (gaussianSheetEnergy d ω)) *
        gaussianTailKernelNorm (fderiv ℝ (fderiv ℝ (profileMixedDerivative psi))) := by
  let p := profileMixedDerivative psi
  let p₁ := fderiv ℝ p
  let p₂ := fderiv ℝ p₁
  have hc : HasCompactSupport p :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 3 p := (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  have hp₁ : ContDiff ℝ 2 p₁ := hp.fderiv_right (by norm_num)
  have hp₂ : ContDiff ℝ 1 p₂ := hp₁.fderiv_right (by norm_num)
  have hs : tsupport p ⊆ tsupport psi := tsupport_profileMixedDerivative_subset psi
  have hs₁ : tsupport p₁ ⊆ tsupport psi := (tsupport_fderiv_subset ℝ).trans hs
  have hs₂ : tsupport p₂ ⊆ tsupport psi := (tsupport_fderiv_subset ℝ).trans hs₁
  rw [mul_assoc, mul_comm (2 * a * Real.sqrt (gaussianSheetEnergy d ω))
    (gaussianTailKernelNorm p₂)]
  apply tailMatrixNorm_le
  intro i k
  let F := gaussianSkewSheetPath a i k ω
  have hj : (fun y => gaussianZeroShellField d a psi ω y i k) = gaussianSheetSmooth p F :=
    funext fun y => gaussianZeroShellField_apply_of_good hpsi a hω y i k
  have hF := locallyIntegrable_gaussianSkewSheetPath hω a i k
  rw [← tailEntry_secondFDeriv, hj, tail_convolution_fderiv hc (hp.of_le (by norm_num)) hF,
    tail_convolution_fderiv (hc.fderiv ℝ) (hp₁.of_le (by norm_num)) hF]
  let B := gaussianSheetSmooth p₂ F x.1
  have hu' := (ShellField.norm_vec_le_vecNorm u).trans hu
  have hv' := (ShellField.norm_vec_le_vecNorm v).trans hv
  calc
    ‖B u v‖ ≤ ‖B u‖ := (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv')
    _ ≤ ‖B‖ := (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu')
    _ ≤ _ := norm_gaussianSheetSmooth_skewSheetPath_le hpsi hp₂.continuous
      ((hc.fderiv ℝ).fderiv ℝ) hs₂ ha hω x i k

/-- On the common good set the J2 observable is controlled by the square root
of the ordered-entry sheet energy. -/
theorem j2Observable_le_sheetNorm (hpsi : IsShellProfile d psi) {a : ℝ} (ha : 0 ≤ a)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d) :
    ShellField.j2Observable d (gaussianZeroShellField d a psi ω) ≤
      a * gaussianTailProfileConstant d psi * Real.sqrt (gaussianSheetEnergy d ω) := by
  let p := profileMixedDerivative psi
  let p₁ := fderiv ℝ p
  let p₂ := fderiv ℝ p₁
  let j := gaussianZeroShellField d a psi ω
  let S := Real.sqrt (gaussianSheetEnergy d ω)
  let A := 2 * a * S
  let C := (d : ℝ) ^ 2 * A
  have hA : 0 ≤ A := by dsimp [A, S]; positivity
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hA
  have hy₀ : ShellField.unitCubeValueNorm j ≤ C * gaussianTailKernelNorm p :=
    tailCubeSup_le (mul_nonneg hC ENNReal.toReal_nonneg) (tail_hval hpsi ha hω)
  have hy₁ : ShellField.unitCubeDerivNorm j ≤ C * gaussianTailKernelNorm p₁ :=
    tailCubeSup_le (mul_nonneg hC ENNReal.toReal_nonneg) fun x =>
      tailDerivativeNorm_le (mul_nonneg hC ENNReal.toReal_nonneg) (tail_hderiv hpsi ha hω x)
  have hy₂ : ShellField.unitCubeSecondDerivNorm j ≤ C * gaussianTailKernelNorm p₂ :=
    (ShellField.unitCubeSecondDerivNorm_le_iff _ _).2 ⟨mul_nonneg hC ENNReal.toReal_nonneg,
      fun x => (ShellField.matrixSecondDerivativeNorm_le_iff _ _).2
        ⟨mul_nonneg hC ENNReal.toReal_nonneg, fun u hu =>
          tailDerivativeNorm_le (mul_nonneg hC ENNReal.toReal_nonneg) fun v hv =>
            tail_hsecond hpsi ha hω x u v hu hv⟩⟩
  calc
    _ ≤ C * gaussianTailKernelNorm p + Real.sqrt d * (C * gaussianTailKernelNorm p₁) +
          (d : ℝ) * (C * gaussianTailKernelNorm p₂) := by
      unfold ShellField.j2Observable
      gcongr
    _ = a * gaussianTailProfileConstant d psi * S - a * S := by
      dsimp only [gaussianTailProfileConstant, C, A, p, p₁, p₂]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg ha (Real.sqrt_nonneg _))

end SpontaneousStochasticity.Gaussian
