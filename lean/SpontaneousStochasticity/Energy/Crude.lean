module

public import SpontaneousStochasticity.Energy.CoarsePoincare
public import SpontaneousStochasticity.Energy.EllipticityGauge
public import SpontaneousStochasticity.Grad.SkewFieldFlux

/-! # The whole-cube bound for the gradient and its two residuals -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book MeasureTheory
open CoarseObservables Grad
open scoped ENNReal NNReal

private theorem energy_matrix_readout {d : ℕ} (B : Mat d) (v : HilbertVec d) :
    ‖matToHilbertOperator d B v‖ ≤ Ch02.matrixFrobeniusNorm B * ‖v‖ :=
  ((matToHilbertOperator d B).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((show ‖matToHilbertOperator d B‖ = Ch02.matrixOperatorNorm B from rfl).le.trans
      (Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm B)) (norm_nonneg _))

private theorem energy_crude_residual_sum {d : ℕ} (B Btr : Mat d)
    (hclip : Ch02.matrixFrobeniusNorm (B - Btr) ≤ Ch02.matrixFrobeniusNorm B)
    (G J : HilbertVec d) {M : ℝ} (hG : ‖G‖ ≤ M) (hJ : ‖J‖ ≤ M) :
    ‖G‖ + ‖J - (G + matToHilbertOperator d B G)‖ + ‖matToHilbertOperator d (B - Btr) G‖ ≤
      3 * (1 + Ch02.matrixFrobeniusNorm B) * M := by
  let b := Ch02.matrixFrobeniusNorm B
  have hb : 0 ≤ b := Ch02.matrixFrobeniusNorm_nonneg B
  have hM : 0 ≤ M := (norm_nonneg _).trans hG
  have hBg : ‖matToHilbertOperator d B G‖ ≤ b * M :=
    (energy_matrix_readout B G).trans (mul_le_mul_of_nonneg_left hG hb)
  have hDt : ‖matToHilbertOperator d (B - Btr) G‖ ≤ b * M :=
    (energy_matrix_readout (B - Btr) G).trans (mul_le_mul hclip hG (norm_nonneg _) hb)
  have hR : ‖J - (G + matToHilbertOperator d B G)‖ ≤ M + (M + b * M) :=
    (norm_sub_le _ _).trans (add_le_add hJ ((norm_add_le _ _).trans (add_le_add hG hBg)))
  change _ ≤ 3 * (1 + b) * M
  refine (add_le_add (add_le_add hG hR) hDt).trans ?_
  nlinarith only [mul_nonneg hb hM]

/-- The estimate of sections/06-rate.tex:228–233 for a normalized small-cube
test. Taking the rescaled radial mollifier divided by its fixed test constant
gives the mollified quantities in the proof. -/
theorem block_crude_readout (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℤ), m ≤ n → ∀ (φ : Vec d → ℝ) (K : ℝ≥0),
      tsupport φ ⊆ closure (openCube (0 : Vec d) ((3 : ℝ) ^ m)) →
      LipschitzWith K φ → (∀ x, |φ x| + (3 : ℝ) ^ m * (K : ℝ) ≤ 1) →
      ∀ (ν σ : {v : ℝ // 0 < v}) (a : Ch03.CoeffFamily d),
        let Q := originCube d n
        let A := Ch03.publicCoeffField Q a
        (∀ᵐ x ∂volume.restrict (cubeSet Q), symmPart (A x) = scalarMatrix ν.1) →
        ∀ {lam Lam : ℝ}, IsEllipticFieldOn lam Lam (cubeSet Q) A →
        ∀ u : AHarmonicFunction A (cubeSet Q), ∀ B Btr : Mat d,
        Ch02.matrixFrobeniusNorm (B - Btr) ≤ Ch02.matrixFrobeniusNorm B →
        let O := openCube (0 : Vec d) ((3 : ℝ) ^ m)
        let g := u.toH1.grad
        let D := Interfaces.Energy.blockNormalizedEnergy ν.1 σ.1
          (openCube (0 : Vec d) ((3 : ℝ) ^ n)) g
        let G := ⨍ x in O, φ x • HilbertVec.ofVec (g x) ∂volume
        let J := ⨍ x in O, φ x • HilbertVec.ofVec (matVecMul (A x) (g x)) ∂volume
        let Z := relativeCoarseEllipticity Q a (1 / 32) σ
        let R := σ.1⁻¹ • J - (G + matToHilbertOperator d B G)
        let S := matToHilbertOperator d (B - Btr) G
        ‖G‖ + ‖R‖ + ‖S‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - m)) *
            (1 + Ch02.matrixFrobeniusNorm B) * Real.sqrt Z * D := by
  obtain ⟨C, hC, HC⟩ := block_coarse_poincare_readout d
  obtain ⟨L, hL, HL⟩ := block_readout_ellipticity d
  refine ⟨3 * C * L, by positivity, ?_⟩
  intro m n hmn φ K hsup hlip ht ν σ a Q A ha lam Lam he u B Btr hclip O g D G J Z R S
  obtain ⟨hG, hJ⟩ := HC m n hmn φ K hsup hlip ht ν.2 σ.2 ha he u
  obtain ⟨hgl, hju⟩ := HL Q a σ
  let W := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - m))
  let M := C * W * (L * Real.sqrt Z) * D
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
  have hCW : 0 ≤ C * W := mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  have hG' : ‖G‖ ≤ M := hG.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgl hCW) hD)
  have hJ' : ‖σ.1⁻¹ • J‖ ≤ M := hJ.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hju hCW) hD)
  refine (energy_crude_residual_sum B Btr hclip G (σ.1⁻¹ • J) hG' hJ').trans_eq ?_
  dsimp only [M, W]
  ring

end SpontaneousStochasticity.Energy
