module

public import SpontaneousStochasticity.Energygood.GradientEnergy
public import SpontaneousStochasticity.Energygood.PerturbedEllipticity
import SpontaneousStochasticity.Energygood.Harmonic
import SpontaneousStochasticity.Energygood.Coefficient
import SpontaneousStochasticity.Gridholder.ABK

/-! # Coarse Poincaré for the omitted field on the common good event -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Interfaces Interfaces.Energygood

private theorem energygood_symmPart_viscous_skew {d : ℕ} (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) : symmPart (ν • (1 : Mat d) + K) = ν • 1 := by
  rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hK]
  rw [show ν • (1 : Mat d) + K + (ν • 1 + -K) = (2 * ν) • (1 : Mat d) by
    rw [mul_smul, two_smul]
    abel, smul_smul]
  rw [← mul_assoc]
  norm_num

/-- On the common good event, both oriented omitted fields have
bounded inverse coarse ellipticity and their harmonic gradients satisfy
the normalized negative Besov estimate of sections/06-rate.tex:144–147. -/
theorem block_perturbed_energy (d : ℕ) [NeZero d] :
    ∃ η0 C : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ 0 < C ∧
    ∀ (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ η0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Bool → Lp (HilbertVec d) 2 P.toMeasure,
      (∀ adjoint, Grad.IsShellStationaryGradient P
        (fun ω => Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) +
          Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω 0)) e (F adjoint)) →
      ∀ᵐ ω ∂P.toMeasure,
        ω ∈ blockGoodEvent P hP ν m h h0
          (Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η →
        ∀ k : ℤ, m ≤ k → k ≤ m + 3 → ∀ adjoint : Bool,
          let Q := originCube d k
          let K := Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω
          let b := Blocksetup.blockCenteredCoeffFamily ν 0 K (Blocks.retainedShellSum_skew _ _ _ ω) adjoint
          σ * (lambdaSq Q (1 / 4) (.finite 2) b)⁻¹ ≤ C ∧
            ∀ u : H1Function (openCubeSet Q), Energy.isBlockPotentialOn e (F adjoint) ω u →
              cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad ≤
                C * Energy.blockNormalizedEnergy ν σ (openCubeSet Q) u.grad := by
  obtain ⟨η0, L, hη0, hη01, hL, hLambda⟩ := block_perturbed_inverse_ellipticity d
  let D := Homogenization.Book.Ch03.poincareDiscountFactor (1 / 4) (.finite 2)
  have hD : 0 < D := by
    change 0 < Real.rpow (Homogenization.Book.Ch02.geometricDiscount (1 / 4) 2) _
    exact Real.rpow_pos_of_pos (geometricDiscount_pos (by norm_num)) _
  let C := max L (D * Real.sqrt L)
  refine ⟨η0, C, hη0, hη01, hL.trans_le (le_max_left _ _), ?_⟩
  intro gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall h σ e _ F hF
  have hh0 : 0 ≤ h0 := by have H := hact.2.2.2.2.1; omega
  have hh : h0 ≤ h := by have H := hact.2.2.2.2.2; omega
  have hweak := ae_all_iff.2 fun adjoint =>
    ae_block_omitted_harmonic P hP ν m h h0 hh0 hh e adjoint (F adjoint) (hF adjoint)
  filter_upwards [hLambda gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall, hweak]
    with ω hLambda hweak
  intro hgood k hmk hk adjoint Q K b
  have hL' := hLambda hgood k hmk hk adjoint
  refine ⟨hL'.trans (le_max_left _ _), fun u hu => ?_⟩
  have hQ : openCubeSet Q = openCube (0 : Vec d) ((3 : ℝ) ^ k) :=
    (cubeSetAt_zero_eq_openCubeSet (d := d) k).symm.trans
      (Gridholder.gridholder_cubeSetAt_eq_openCube 0 k)
  have hsol := hweak adjoint k
  dsimp only at hsol
  rw [← hQ] at hsol
  have he : (b.coeffOn Q).toCoeffField =
      (fun x => Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + K x)) := by
    funext x
    exact (block_centeredCoeffFamily_origin_toCoeffField ν K
      (Blocks.retainedShellSum_skew _ _ _ ω) adjoint Q x).trans
      (block_orient_viscosity_add adjoint ν (K x)).symm
  have hw : IsDivFormWeakSolutionOn (b.coeffOn Q).toCoeffField (openCubeSet Q) u 0 := by
    rw [he]
    exact hsol u hu
  have hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
      symmPart ((b.coeffOn Q).toCoeffField x) = ν.1 • (1 : Mat d) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [he]
    change symmPart (Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + K x)) = _
    rw [block_orient_viscosity_add]
    apply energygood_symmPart_viscous_skew
    have H := Blocks.retainedShellSum_skew (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
    cases adjoint
    · exact H
    · change (K x).transpose.transpose = -(K x).transpose
      rw [Matrix.transpose_transpose, show (K x).transpose = -K x from H, neg_neg]
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hPoincare := block_gradient_negative_norm Q b ν.2 hσ hs u hw
  refine hPoincare.trans ?_
  have hE : 0 ≤ Energy.blockNormalizedEnergy ν σ (openCubeSet Q) u.grad :=
    mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL') hD.le).trans (le_max_right _ _)) hE

end SpontaneousStochasticity.Energygood
