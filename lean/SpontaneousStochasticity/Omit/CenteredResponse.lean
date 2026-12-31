module

public import SpontaneousStochasticity.Omit.PerturbedResponse
public import Algsuperdiff.Section3.Provider.BadEvents.LambdaCovariance
public import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.PrincipalResponseSwitchActualShell
public import SpontaneousStochasticity.Blocks.Fields
import Algsuperdiff.Section4.Provider.Annular.ValueBridge
import Algsuperdiff.Section4.Provider.Annular.ErrorTransport
import Algsuperdiff.Section4.Support.GaugeBridge
import SpontaneousStochasticity.Composite.BlockGauges

/-! # The response after subtracting the upper skew at the box center -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Algsuperdiff.Section4.Provider.Annular
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise

private theorem omission_shell_center_value {d : ℕ} [NeZero d] (Q : Homogenization.TriadicCube d)
    (f : ShellField d) (K : Mat d) (hK : matTranspose K = -K) (hcenter : K = f (cubeBasePoint Q)) :
    (cubeUnitCube Q (subConstShell K hK f)).valueL2 ≤
      (2 * centeringConst d) * cubeOscGauge Q f := by
  let ℓ := Q.scale
  let g := ShellField.translate (cubeBasePoint Q) f
  let A := cubeAverageMat (originCube d ℓ) (fun x => g x)
  let H := centeringConst d * cubeOscGauge Q f
  have hd0 : 0 ≤ centeringConst d := by dsimp [centeringConst]; positivity
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d ℓ) := by
    apply mem_openCubeSet_originCube_iff.2
    intro i
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ ℓ < 0 ∧ 0 < (1 / 2 : ℝ) * (3 : ℝ) ^ ℓ
    exact ⟨mul_neg_of_neg_of_pos (by norm_num) (by positivity), by positivity⟩
  have hvalue (x : Vec d) (hx : x ∈ openCubeSet (originCube d ℓ)) : matrixNorm (g x - A) ≤ H := by
    have h := matrixNorm_sub_cubeAverageMat_originCube_le ℓ g hx
    dsimp only [g] at h
    rw [← Algsuperdiff.Section4.Support.cubeOscGauge_eq_zpow_mul_shellW1InfGradNorm] at h
    exact h
  have hneg : matrixNorm (A - g 0) = matrixNorm (g 0 - A) := by
    rw [show A - g 0 = (-1 : ℝ) • (g 0 - A) by simp]
    simp only [matrixNorm_eq_matrixOperatorNorm, matrixOperatorNorm_smul_real,
      abs_neg, abs_one, one_mul]
  have hdiff (x : Vec d) (hx : x ∈ openCubeSet (originCube d ℓ)) :
      matrixNorm (g x - g 0) ≤ 2 * H := by
    have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
      (g x - g 0) (g x - A)
    simp only [← matrixNorm_eq_matrixOperatorNorm] at h
    rw [show g x - g 0 - (g x - A) = A - g 0 by abel, hneg] at h
    exact h.trans ((add_le_add (hvalue x hx) (hvalue 0 h0)).trans_eq (by ring))
  apply valueL2_le_of_ae_bound _ (mul_nonneg (mul_nonneg (by norm_num) hd0) (cubeOscGauge_nonneg Q f))
  filter_upwards [ae_restrict_mem (measurableSet_openCubeSet (originCube d 0))] with y hy
  have hyQ : ((3 : ℝ) ^ ℓ) • y ∈ openCubeSet (originCube d ℓ) := by
    have hρ : 0 < (3 : ℝ) ^ ℓ := by positivity
    apply mem_openCubeSet_originCube_iff.2
    intro i
    obtain ⟨hlo, hhi⟩ := mem_openCubeSet_originCube_iff.mp hy i
    rw [zpow_zero] at hlo hhi
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ ℓ < ((3 : ℝ) ^ ℓ) * y i ∧
      ((3 : ℝ) ^ ℓ) * y i < (1 / 2 : ℝ) * (3 : ℝ) ^ ℓ
    constructor
    · convert mul_lt_mul_of_pos_left hlo hρ using 1; ring
    · convert mul_lt_mul_of_pos_left hhi hρ using 1; ring
  change matrixNorm ((cubeUnitCube Q (subConstShell K hK f)).toLInfSkewMatrixFieldOn.1.1 y) ≤ _
  rw [cubeUnitCube_value, subConstShell_apply, hcenter]
  have h := hdiff (((3 : ℝ) ^ ℓ) • y) hyQ
  change matrixNorm (f (((3 : ℝ) ^ ℓ) • y + cubeBasePoint Q) - f (0 + cubeBasePoint Q)) ≤ _ at h
  rw [zero_add] at h
  exact h.trans_eq (by dsimp only [H]; ring)

/-- Rescale the actual centered upper-shell band in
`sections/05-contraction.tex:207–211`. The unperturbed defect and normalized
inverse ellipticity are on the original tile, and the derivative size is
that of the normalized upper band. -/
theorem omission_centered_tile_response (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (Q : Homogenization.TriadicCube d) (m h h₀ : ℤ)
        (ω : Cutoff.CutoffSample d),
        let σ := Annealed.sigmaBar M m
        let f := shellIncrement ω.1 (m + h₀) (m + h)
        let K := f (cubeBasePoint Q)
        let k := cubeUnitCube Q (subConstShell K (f.skew _) f)
        let a := unitRescaledCutoffCoeff M Q m ω
        let L := σ.1 * (lambdaSq Q (1 / 4) (.finite 2)
          (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
        let D := HomogenizationErrorOnCube Q (1 / 4) (.finite 2) (.finite 2)
          (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ.1)
        let H := Blocks.blockDerivativeSize Q.scale (cubeBasePoint Q) (ShellField.scale σ.1⁻¹ f)
        ∀ e : Vec d, vecNorm e = 1 →
          responseJ (cubeDomain (originCube d 0))
            (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1)
            ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e) ≤
            C * (1 + H * L) * (D ^ 2 + (1 + L) ^ 2 * H ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hresp⟩ := omission_perturbed_response_unit d hd
  let Kd := 2 * centeringConst d
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hKd : 1 ≤ Kd := by
    dsimp only [Kd, centeringConst]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd₁)
  have hKd₀ : 0 ≤ Kd := zero_le_one.trans hKd
  refine ⟨C * Kd ^ 3, by positivity, ?_⟩
  intro M Q m h h₀ ω σ f K k a L D H e he
  have hH : 0 ≤ H := Composite.composite_blockDerivativeSize_nonneg Q _
  have hL : 0 ≤ L := mul_nonneg σ.2.le (inv_nonneg.mpr (lambdaSq_nonneg Q
    (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (by norm_num) (by norm_num)))
  have hG := Composite.composite_block_oscGauge_le Q f σ
  have hval : σ.1⁻¹ * k.valueL2 ≤ Kd * H := by
    have h := omission_shell_center_value Q f K (f.skew _) rfl
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr σ.2.le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hG hKd₀
  have hderiv : σ.1⁻¹ * k.gradientW1Infinity ≤ Kd * H := by
    have h := gradientW1Infinity_cubeUnitCube_le Q (subConstShell K (f.skew _) f)
    rw [cubeOscGauge_subConstShell] at h
    exact ((mul_le_mul_of_nonneg_left h (inv_nonneg.mpr σ.2.le)).trans hG).trans
      (le_mul_of_one_le_left hH hKd)
  have hlam : unitCubeLambda (1 / 4) (.finite 2) a =
      lambdaSq Q (1 / 4) (.finite 2) (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) :=
    unitCubeLambda_unitRescaledCutoffCoeff M Q m _ _ ω
  have hD : unitCubeHomogenizationError (1 / 4) (.finite 2) (.finite 2) a (scalarMatrix σ.1) = D :=
    (unitCubeHomogenizationError_unitRescaledCutoffCoeff M Q m _ _ _ _ ω).trans
      (homogenizationErrorOnCube_translateCutoffSample M m Q _ _ _ _ ω).symm
  have h := hresp a k σ.1 (Kd * H) σ.2 (mul_nonneg hKd₀ hH) hval hderiv e he
  rw [hlam, hD] at h
  refine h.trans ?_
  have hfirst : 1 + Kd * H * L ≤ Kd * (1 + H * L) := by
    rw [mul_add, mul_one, mul_assoc]
    exact add_le_add hKd le_rfl
  have hsecond : D ^ 2 + (1 + L) ^ 2 * (Kd * H) ^ 2 ≤
      Kd ^ 2 * (D ^ 2 + (1 + L) ^ 2 * H ^ 2) := by
    have hd' := le_mul_of_one_le_left (sq_nonneg D) (one_le_pow₀ (n := 2) hKd)
    rw [mul_add, mul_pow]
    convert add_le_add hd' (le_refl ((1 + L) ^ 2 * (Kd ^ 2 * H ^ 2))) using 1; ring
  calc
    _ ≤ C * (Kd * (1 + H * L)) * (Kd ^ 2 * (D ^ 2 + (1 + L) ^ 2 * H ^ 2)) := by
      gcongr
    _ = _ := by ring

end SpontaneousStochasticity.Omit
