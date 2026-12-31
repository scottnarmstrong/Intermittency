module

public import SpontaneousStochasticity.Energy.Crude
public import SpontaneousStochasticity.Energy.KernelTest

/-! # The whole-cube bound with the actual radial kernel -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book MeasureTheory
open CoarseObservables Grad Radial
open scoped ENNReal NNReal

/-- The exponentially costly estimate of sections/06-rate.tex:228–233
holds for the true mollified gradient and the two terms in its residual. -/
theorem block_crude_mollified (d : ℕ) [NeZero d] (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℤ), m ≤ n →
      ∀ (ν σ : {v : ℝ // 0 < v}) (a : Ch03.CoeffFamily d),
        let Q := originCube d n
        let A := Ch03.publicCoeffField Q a
        (∀ᵐ x ∂volume.restrict (cubeSet Q), symmPart (A x) = scalarMatrix ν.1) →
        ∀ {lam Lam : ℝ}, IsEllipticFieldOn lam Lam (cubeSet Q) A →
        ∀ u : AHarmonicFunction A (cubeSet Q), ∀ B Btr : Mat d,
        Ch02.matrixFrobeniusNorm (B - Btr) ≤ Ch02.matrixFrobeniusNorm B →
        let g := u.toH1.grad
        let D := Interfaces.Energy.blockNormalizedEnergy ν.1 σ.1
          (openCube (0 : Vec d) ((3 : ℝ) ^ n)) g
        let G := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (g x)
        let J := ∫ x, radialMollifier ζ m (-x) • HilbertVec.ofVec (matVecMul (A x) (g x))
        let Z := relativeCoarseEllipticity Q a (1 / 32) σ
        let R := σ.1⁻¹ • J - (G + matToHilbertOperator d B G)
        let S := matToHilbertOperator d (B - Btr) G
        ‖G‖ + ‖R‖ + ‖S‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - m)) *
            (1 + Ch02.matrixFrobeniusNorm B) * Real.sqrt Z * D := by
  obtain ⟨C, hC, HC⟩ := block_crude_readout d
  obtain ⟨K, hK, HK⟩ := block_mollifier_test ζ hζ hcs hs
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro m n hmn ν σ a Q A ha l L hA u B Btr hclip g D G J Z R S
  obtain ⟨M, hsup, hlip, htest, hrep⟩ := HK m
  let r := (3 : ℝ) ^ m
  let U := openCube (0 : Vec d) r
  let φ : Vec d → ℝ := fun x => K⁻¹ * ζ (r⁻¹ • (-x))
  let G₀ := ⨍ x in U, φ x • HilbertVec.ofVec (g x) ∂volume
  let J₀ := ⨍ x in U, φ x • HilbertVec.ofVec (matVecMul (A x) (g x)) ∂volume
  let R₀ := σ.1⁻¹ • J₀ - (G₀ + matToHilbertOperator d B G₀)
  let S₀ := matToHilbertOperator d (B - Btr) G₀
  have hG : G = K • G₀ := hrep _
  have hJ : J = K • J₀ := hrep _
  have hR : R = K • R₀ := by
    change σ.1⁻¹ • J - (G + matToHilbertOperator d B G) = _
    rw [hG, hJ, map_smul, smul_sub, smul_add, smul_comm K σ.1⁻¹]
  have hS : S = K • S₀ := by
    change matToHilbertOperator d (B - Btr) G = _
    rw [hG, map_smul]
  have h := HC m n hmn φ M hsup hlip htest ν σ a ha hA u B Btr hclip
  change ‖G₀‖ + ‖R₀‖ + ‖S₀‖ ≤ _ at h
  rw [hG, hR, hS, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hK.le, ← mul_add, ← mul_add]
  exact (mul_le_mul_of_nonneg_left h hK.le).trans_eq (by ring)

end SpontaneousStochasticity.Energy
