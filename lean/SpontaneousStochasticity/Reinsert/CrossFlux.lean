module

public import SpontaneousStochasticity.Grad.StationaryPairing
public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Grad.StationaryExistence
import Mathlib.MeasureTheory.Function.Holder

/-! # Cross-testing the two stationary fluxes in the reinsertion identity -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks
open scoped ENNReal InnerProductSpace

private theorem reinsertion_cross_test {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : IsStationarySkewField P κ ρ) (ν : ℝ) (e : Vec d) (F H : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hH : H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (h₂ : MemLp (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) 2 P.toMeasure) :
    let E := HilbertVec.ofVec e
    let J := shellSkewFlux ν κ (fun ω => E + F ω)
    (∫ ω, ⟪J ω, E + H ω⟫_ℝ ∂P.toMeasure) =
      ⟪∫ ω, J ω ∂P.toMeasure, E⟫_ℝ := by
  intro E J
  have hG : StronglyMeasurable (fun ω => E + F ω) :=
    stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hG₂ : MemLp (fun ω => E + F ω) 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hI : Integrable (fun ω => ⟪J ω, H ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 h₂ (Lp.memLp H))
  have hzero := integral_inner_eq_zero_of_stationary_flux hP hκ ν hG hG₂ H hH
    (ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF) hI
  change (∫ ω, ⟪J ω, H ω⟫_ℝ ∂P.toMeasure) = 0 at hzero
  have hIJ : Integrable J P.toMeasure := h₂.integrable (by norm_num)
  simp_rw [inner_add_right]
  rw [integral_add (hIJ.inner_const E) hI, hzero, add_zero]
  calc
    _ = ∫ ω, ⟪E, J ω⟫_ℝ ∂P.toMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
    _ = ⟪E, ∫ ω, J ω ∂P.toMeasure⟫_ℝ := integral_inner hIJ E
    _ = _ := real_inner_comm _ _

private theorem reinsertion_flux_difference_pointwise {d : ℕ}
    (ν : ℝ) (A B : Mat d) (hB : B.transpose = -B) (g v : HilbertVec d) :
    ⟪HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + A) g.toVec), v⟫_ℝ -
      ⟪HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) - B) v.toVec), g⟫_ℝ =
      vecDot (matVecMul (A - B) g.toVec) v.toVec := by
  simp only [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  have ht : (ν • (1 : Mat d) - B).transpose = ν • (1 : Mat d) + B := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hB, sub_neg_eq_add]
  rw [← vecDot_matVecMul_transpose v.toVec g.toVec (ν • (1 : Mat d) - B)]
  change vecDot (matVecMul (ν • (1 : Mat d) + A) g.toVec) v.toVec -
    vecDot v.toVec (matVecMul ((ν • (1 : Mat d) - B).transpose) g.toVec) = _
  rw [ht, vecDot_comm v.toVec]
  simp only [sub_eq_add_neg, add_matVecMul, neg_matVecMul, vecDot_add_left, vecDot_neg_left]
  ring

/-- Cross-testing at fixed viscosity identifies the mean-flux difference
with the coefficient difference paired against the restored forward and
neutral adjoint gradients, as in sections/05-contraction.tex:354–357. -/
theorem reinsertion_stationary_cross_flux {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {κ η : ShellSequence d → Vec d → Mat d} {ρκ ρη : ℝ}
    (hκ : IsStationarySkewField P κ ρκ) (hη : IsStationarySkewField P η ρη)
    (ν : ℝ) (e : Vec d) (F H : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hH : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + -η ω 0) e H) :
    let E := HilbertVec.ofVec e
    let G (ω : ShellSequence d) := E + F ω
    let V (ω : ShellSequence d) := E + H ω
    let J := shellSkewFlux ν κ G
    let K := shellSkewFlux ν (fun ω x => -η ω x) V
    MemLp J 2 P.toMeasure → MemLp K 2 P.toMeasure →
    let f (ω : ShellSequence d) := vecDot (matVecMul (κ ω 0 - η ω 0) (G ω).toVec) (V ω).toVec
    Integrable f P.toMeasure ∧
      ⟪∫ ω, J ω ∂P.toMeasure, E⟫_ℝ - ⟪∫ ω, K ω ∂P.toMeasure, E⟫_ℝ =
        ∫ ω, f ω ∂P.toMeasure := by
  intro E G V J K hJ hK f
  have hL (W : ShellGradientL2 P) : MemLp (fun ω => E + W ω) 2 P.toMeasure :=
    (memLp_const E).add (Lp.memLp W)
  have hIJ : Integrable (fun ω => ⟪J ω, V ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hJ (hL H))
  have hIK : Integrable (fun ω => ⟪K ω, G ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hK (hL F))
  have hy : (fun ω => ⟪J ω, V ω⟫_ℝ - ⟪K ω, G ω⟫_ℝ) = f := by
    funext ω
    have hJ' : J ω = HilbertVec.ofVec
        (matVecMul (ν • (1 : Mat d) + κ ω 0) (G ω).toVec) := by
      rw [← shellSkewFlux_toVec ν κ G ω, HilbertVec.ofVec_toVec]
    have hK' : K ω = HilbertVec.ofVec
        (matVecMul (ν • (1 : Mat d) - η ω 0) (V ω).toVec) := by
      rw [sub_eq_add_neg, ← shellSkewFlux_toVec ν (fun ω x => -η ω x) V ω,
        HilbertVec.ofVec_toVec]
    rw [hJ', hK']
    exact reinsertion_flux_difference_pointwise ν _ _ (hη.2.2.1 ω 0) (G ω) (V ω)
  refine ⟨hy ▸ hIJ.sub hIK, ?_⟩
  rw [← hy, integral_sub hIJ hIK]
  rw [reinsertion_cross_test hP hκ ν e F H hF hH.1 hJ,
    reinsertion_cross_test hP (stationarySkewField_neg hη) ν e H F hH hF.1 hK]

end SpontaneousStochasticity.Reinsert
