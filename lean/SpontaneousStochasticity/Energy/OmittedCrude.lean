module

public import SpontaneousStochasticity.Energy.CrudeMollified
public import SpontaneousStochasticity.Energy.ClippingReadout
public import SpontaneousStochasticity.Composite.BlockResponseTransport
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
public import SpontaneousStochasticity.Tiling.Transpose
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField
import Homogenization.PDE.HarmonicCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The whole-cube estimate for the actual omitted coefficient -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book MeasureTheory
open CoarseObservables Grad Radial Interfaces.Compare Algsuperdiff.Section4.Support
open ZeroTraceNegativeNorm

private theorem energy_omitted_coeff_field {d : ℕ} (ν : {v : ℝ // 0 < v})
    (m h h0 : ℤ) (ω : ShellSequence d) (adjoint : Bool) (Q : TriadicCube d) (x : Vec d) :
    let F := Composite.composite_neutralBlockFamily ν m h h0 ω
    let a := if adjoint then Tiling.tilingTransposeFamily F else F
    (a.coeffOn Q).toCoeffField x = comparisonOrient adjoint
      (ν.1 • (1 : Mat d) + Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x) := by
  intro F a
  have he (y : Vec d) : (F.coeffOn Q).toCoeffField y =
      ν.1 • (1 : Mat d) + Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω y := by
    simp only [F, Composite.composite_neutralBlockFamily, Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
      Ch04.coeffOnOfAEEllipticOn_toCoeffField]
    rfl
  cases adjoint
  · exact he x
  · change ((F.coeffOn Q).toCoeffField x).transpose = _
    rw [he]
    rfl

/-- The order-two Poincaré readouts bound the actual omitted field and its
transpose on the top cube. Almost-everywhere agreement with the public
coefficient representative suffices for both flux and energy. -/
theorem block_omitted_crude (d : ℕ) [NeZero d] (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ), 0 ≤ h →
      ∀ hd : 2 ≤ d, ∀ ψ, IsComparisonBump ψ →
      ∀ (adjoint : Bool) (ω : ShellSequence d),
        let σ := effectiveDiffusivity P hP m ν
        let n := m + h
        let Q := originCube d n
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
        let F := Composite.composite_neutralBlockFamily ν m h h0 ω
        let a := if adjoint then Tiling.tilingTransposeFamily F else F
        let A := fun x => comparisonOrient adjoint
          (ν.1 • (1 : Mat d) + Blocks.retainedShellSum n (Finset.Ioc m (m + h0)) ∅ ω x)
        let B₀ := Blocks.normalizedUpperBlock P hP ν m h h0
        let B := comparisonOrient adjoint (B₀ ω 0)
        let Bt := comparisonOrient adjoint (clippedComparisonSkew hd ψ B₀ ω 0)
        ∀ w : H1Function U, IsDivFormWeakSolutionOn A U w 0 →
        let D := Interfaces.Energy.blockNormalizedEnergy ν.1 σ.1 U w.grad
        let G := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (w.grad x)
        let J := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A x) (w.grad x))
        let Z := relativeCoarseEllipticity Q a (1 / 32) σ
        let R := σ.1⁻¹ • J - (G + matToHilbertOperator d B G)
        let S := matToHilbertOperator d (B - Bt) G
        ‖G‖ + ‖R‖ + ‖S‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
            (1 + Ch02.matrixFrobeniusNorm B) * Real.sqrt Z * D := by
  obtain ⟨C, hC, HC⟩ := block_crude_mollified d ζ hζ hcs hs
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν m h h0 hh hd ψ hψ adjoint ω σ n Q U F a A B₀ B Bt w hw D G J Z R S
  let A' := Ch03.publicCoeffField Q a
  have hU : U = openCubeSet Q := by
    change openCube (0 : Vec d) ((3 : ℝ) ^ n) = _
    rw [openCube_eq_translateSet_originCube, translateSet_zero]
  have hAe : A' =ᵐ[volume.restrict (cubeSet Q)] A :=
    (Ch03.publicCoeffField_ae_eq_cubeSet Q a).trans
      (ae_of_all _ (energy_omitted_coeff_field ν m h h0 ω adjoint Q))
  have hAo : A' =ᵐ[volume.restrict U] A := by
    rw [hU, ← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    exact hAe
  have hsym (x : Vec d) : symmPart (A x) = scalarMatrix ν.1 := by
    let M := Blocks.retainedShellSum n (Finset.Ioc m (m + h0)) ∅ ω x
    have hM : M.transpose = -M :=
      Blocks.retainedShellSum_skew n (Finset.Ioc m (m + h0)) ∅ ω x
    have he (K : Mat d) (hK : K.transpose = -K) : symmPart (ν.1 • (1 : Mat d) + K) = scalarMatrix ν.1 := by
      rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hK]
      rw [show ν.1 • (1 : Mat d) + K + (ν.1 • 1 + -K) = (2 * ν.1) • (1 : Mat d) by
        rw [mul_smul, two_smul]
        abel, smul_smul, ← mul_assoc]
      simp [scalarMatrix]
    cases adjoint
    · exact he M hM
    · change symmPart (ν.1 • (1 : Mat d) + M).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hM]
      exact he (-M) (by rw [Matrix.transpose_neg, hM])
  have hAs : ∀ᵐ x ∂volume.restrict (cubeSet Q), symmPart (A' x) = scalarMatrix ν.1 := by
    filter_upwards [hAe] with x hx
    rw [hx, hsym]
  have hwA : IsAHarmonicGradient A U w.grad := by
    refine ⟨⟨w, rfl⟩, ?_⟩
    intro φ
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hw φ
  let v : AHarmonicFunction A' (openCubeSet Q) :=
    ⟨w.castDomain hU, by
      rw [H1Function.grad_castDomain, ← hU]
      exact IsAHarmonicGradient.of_ae_eq_coeff hAo.symm hwA⟩
  let u := v.toCubeSetOriginCube (n := n)
  have hu : u.toH1.grad = w.grad := by
    simp only [u, AHarmonicFunction.grad_toCubeSetOriginCube, v, H1Function.grad_castDomain]
  have hb := HC m n (by dsimp only [n]; omega) ν σ a hAs
    (Ch03.publicCoeffField_isEllipticFieldOn_cubeSet Q a) u B Bt
    (block_clipping_error_frobenius hd hψ B₀ ω 0 adjoint)
  dsimp only at hb
  rw [hu] at hb
  have hJ : (∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A' x) (w.grad x))) = J := by
    have hk := (block_mollifier_origin_support m hζ hcs hs).2.2
    have hsub : openCube (0 : Vec d) ((3 : ℝ) ^ m) ⊆ U := by
      change openCube (0 : Vec d) _ ⊆ openCube 0 _
      rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
      exact Metric.ball_subset_ball
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [n]; omega)) (by norm_num))
    have hz (x : Vec d) (hx : x ∉ U) : radialMollifier ζ m (-x) = 0 := by
      by_contra hf
      exact hx (hsub (hk (subset_tsupport (f := fun z => radialMollifier ζ m (-z)) hf)))
    change _ = ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A x) (w.grad x))
    calc
      _ = ∫ x in U, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A' x) (w.grad x)) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, zero_smul])).symm
      _ = ∫ x in U, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A x) (w.grad x)) := by
        apply integral_congr_ae
        exact hAo.mono (fun x hx => by dsimp only; rw [hx])
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, zero_smul])
  change ‖G‖ + ‖σ.1⁻¹ • _ - (G + matToHilbertOperator d B G)‖ + ‖S‖ ≤ _ at hb
  rw [hJ, show (n : ℝ) - m = (h : ℝ) by dsimp only [n]; push_cast; ring] at hb
  exact hb

end SpontaneousStochasticity.Energy
