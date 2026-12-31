module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.Diff.CutoffLoad
import SpontaneousStochasticity.Reinsert.Diff.HarmonicGradient
import SpontaneousStochasticity.Reinsert.Diff.NormalizedDuality
import SpontaneousStochasticity.BlockDuality.OpenCube

/-! # The bound for the localized reinsertion flux on one sample -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Blocks BlockDuality Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- Apply the order-one-quarter dual estimate to the actual localized load
and the neutral adjoint gradient. -/
theorem exists_reinsertion_cutoff_flux_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (ν σ : {v : ℝ // 0 < v}) (β : ℝ), 0 ≤ β → β ≤ 1 / 4 →
      let r := (3 : ℝ) ^ m
      let U := openCube (0 : Vec d) r
      let Q := originCube d m
      let χ := fun x => (1 / 2 : ℝ) * ζ (r⁻¹ • x)
      ∀ (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x)
        (K : CoeffField d), ContDiff ℝ 2 K →
      ∀ (v : H1Function U),
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + k x) U v 0 →
      ∀ (V : Set (Vec d)), U ⊆ V →
      ∀ (w : Vec d → ℝ) (g : Vec d → Vec d), IntegrableOn w U →
      pairingHolderSeminormOn V (1 - β) w < ⊤ →
      let F := fun x => (w x - volumeAverage U w) •
        (χ x • blockColumnDivergence K x +
          matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))
      let a := blockCenteredCoeffFamily ν 0 k hskew false
      let L := σ.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
      let D := Interfaces.Energy.blockNormalizedEnergy ν σ U v.grad
      ENNReal.ofReal |volumeAverage U (fun x => vecDot (F x) (v.grad x))| ≤
        ENNReal.ofReal (C * σ.1) *
          (ENNReal.ofReal σ.1⁻¹ * ENNReal.ofReal (skewSupNorm U K) + forcingHolderGauge m σ U K) *
          holderPairNorm m β σ V w g * ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal D := by
  obtain ⟨Cg, hCg, HG⟩ := reinsertion_harmonic_gradient_negative d
  obtain ⟨Cs, hCs, HS⟩ := exists_reinsertion_cutoff_load_spatial d hd ζ hζ hζc
  let Cd := cubeEuclideanNegativeWspSmoothDualBesovConstant d
  have hCd : Cd ≠ ∞ := (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne
  refine ⟨(1 + Cd.toReal) * Cg * Cs, by positivity, ?_⟩
  intro m ν σ β hβ hβ₁ r U Q χ k hskew K hK v hv V hUV w g hw hhol F a L D
  have hH := HG m ν σ k hskew
  dsimp only at hH
  rw [← block_openCube_origin m] at hH
  have hn : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) N v.grad ≤
      Cg * Real.sqrt L * D := hH v hv
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hgrad : MemLp (fun x => HilbertVec.ofVec (v.grad x)) 2 (normalizedCubeMeasure Q) :=
    (block_memLp_normalized_origin_iff m v.grad).2
      ((HilbertVec.ofVecL d).comp_memLp' v.grad_memVectorL2)
  let f : CubeEuclideanLpField Q FiniteLpExponent.two := ⟨v.grad, hgrad⟩
  obtain ⟨hm, hb⟩ := HS m σ β σ.2 hβ hβ₁ K hK V hUV w g hw hhol
  have hdual := reinsertion_quarter_normalized_duality Q f F (Cg * Real.sqrt L * D)
    hm (by positivity) hn
  have havg : (∫ x, vecDot (f.toField x) (F x) ∂normalizedCubeMeasure Q) =
      volumeAverage U (fun x => vecDot (F x) (v.grad x)) := by
    change (∫ x, vecDot (v.grad x) (F x) ∂normalizedCubeMeasure (originCube d m)) = _
    rw [block_normalized_origin_eq_openCube, integral_smul_measure, ENNReal.toReal_inv, volumeAverage]
    change (volume U).toReal⁻¹ * (∫ x in U, vecDot (v.grad x) (F x)) =
      (volume U).toReal⁻¹ * (∫ x in U, vecDot (F x) (v.grad x))
    simp only [vecDot_comm]
  rw [havg, show cubeScaleFactor Q = r from cubeScaleFactor_originCube m] at hdual
  refine hdual.trans ((mul_le_mul_right hb _).trans ?_)
  nth_rw 1 [← ENNReal.ofReal_toReal hCd]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rw [ENNReal.ofReal_mul (mul_nonneg hCg.le (Real.sqrt_nonneg _)),
    ENNReal.ofReal_mul hCg.le, ENNReal.ofReal_mul hCs.le]
  have hc : ENNReal.ofReal Cd.toReal * ENNReal.ofReal Cg * ENNReal.ofReal Cs * ENNReal.ofReal σ.1 ≤
      ENNReal.ofReal ((1 + Cd.toReal) * Cg * Cs * σ.1) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + Cd.toReal)]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hc _) _) _) _)
  apply le_of_eq
  rw [ENNReal.ofReal_toReal hCd]
  dsimp only [Cd, U, r]
  ac_rfl

end SpontaneousStochasticity.Reinsert
