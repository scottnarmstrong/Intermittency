module

public import SpontaneousStochasticity.Omit.CenteredResidual
public import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The clipping error in the normalized box equation -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Compare Grad
open scoped ENNReal

/-- The order-eight comparison load is the sum of the normalized
centered flux residual and the clipping defect acting on the mean
gradient. The two order-sixteen factors are the ones in
sections/05-contraction.tex:227. -/
theorem omission_comparison_load_moment {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ) (e : Vec d) (F J : ShellGradientL2 P)
    (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    let G := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n F ω
    let B := Blocks.normalizedUpperBlock P hP ν m h h₀
    let Bt := clippedUpperBlock P hP ν m h h₀ hd ψ
    let Y := fun ω => matrixFrobeniusNorm (Bt ω 0 - B ω 0)
    let R := omissionBoxResidual hP ν m h h₀ n e F J
    let W := fun ω => HilbertVec.applyMat (B ω 0 - Bt ω 0) (G ω)
    let L := R + W
    MemLp R 8 P.toMeasure → MemLp Y 16 P.toMeasure → MemLp G 16 P.toMeasure →
    MemLp L 8 P.toMeasure ∧
      eLpNorm L 8 P.toMeasure ≤ eLpNorm R 8 P.toMeasure + eLpNorm Y 16 P.toMeasure * eLpNorm G 16 P.toMeasure ∧
    MemLp W 8 P.toMeasure ∧ eLpNorm W 8 P.toMeasure ≤ eLpNorm Y 16 P.toMeasure * eLpNorm G 16 P.toMeasure := by
  intro G B Bt Y R W L hR hY hG
  let : ENNReal.HolderTriple 16 16 8 := by
    have h : (16 : ℝ).HolderTriple 16 8 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have hB : Measurable (fun ω => B ω 0) := by
    dsimp only [B, Blocks.normalizedUpperBlock]
    exact ((measurable_pi_apply (0 : Vec d)).comp (Blocks.finiteShellIncrement_measurable_realization _ _)).const_smul
      (effectiveDiffusivity P hP m ν : ℝ)⁻¹
  have hBt : Measurable (fun ω => Bt ω 0) :=
    (continuous_comparisonClip hψ (comparisonRadius hd)).measurable.comp hB
  let : MeasurableSub₂ (Mat d) := inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hK := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) (κ := fun ω x => B ω x - Bt ω x) (hB.sub hBt)
  have hG' : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable _)
  have happ : Continuous (fun t : (HilbertVec d →L[ℝ] HilbertVec d) × HilbertVec d => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  have hW : StronglyMeasurable W := happ.comp_stronglyMeasurable (hK.prodMk hG')
  have hpoint : ∀ᵐ ω ∂P.toMeasure, ‖W ω‖ ≤ ‖(Y • G) ω‖ := by
    refine ae_of_all _ fun ω => ?_
    have hY₀ : 0 ≤ Y ω := matrixFrobeniusNorm_nonneg _
    change ‖W ω‖ ≤ ‖Y ω • G ω‖
    rw [norm_smul, Real.norm_of_nonneg hY₀]
    refine ((HilbertVec.applyMat (B ω 0 - Bt ω 0)).le_opNorm (G ω)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change matrixOperatorNorm (B ω 0 - Bt ω 0) ≤ matrixFrobeniusNorm (Bt ω 0 - B ω 0)
    calc
      _ ≤ matrixFrobeniusNorm (B ω 0 - Bt ω 0) := matrixOperatorNorm_le_matrixFrobeniusNorm _
      _ = _ := by
        rw [← neg_sub]
        simp only [matrixFrobeniusNorm, matrixFrobeniusNormSq, Matrix.neg_apply, neg_sq]
  have hw := (eLpNorm_mono_ae (p := 8) hW.aestronglyMeasurable hpoint).trans
    (eLpNorm_smul_le_mul_eLpNorm (p := 16) (q := 16) (r := 8)
      hY.aestronglyMeasurable hG.aestronglyMeasurable)
  have hWL : MemLp W 8 P.toMeasure := hw.trans_lt (ENNReal.mul_lt_top hY.eLpNorm_lt_top hG.eLpNorm_lt_top)
  exact ⟨hR.add hWL, (eLpNorm_add_le (by norm_num)).trans (add_le_add_right hw _), hWL, hw⟩

end SpontaneousStochasticity.Omit
