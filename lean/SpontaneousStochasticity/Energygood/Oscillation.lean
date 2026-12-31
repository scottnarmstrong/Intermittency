module

public import SpontaneousStochasticity.Energygood.PerturbedEnergy
public import SpontaneousStochasticity.Energygood.EnergyRestriction
import SpontaneousStochasticity.Energygood.LoadDivergence
import SpontaneousStochasticity.Energygood.LoadScaling
import SpontaneousStochasticity.Energygood.PotentialOscillation
import SpontaneousStochasticity.Energygood.OverlapReadout
import SpontaneousStochasticity.Composite.BlockGauges

/-! # Oscillation and centered load on the common omitted-block event -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces
open Interfaces.Energygood
open scoped ENNReal

/-- Both terms of the scalar oscillation estimate and the fractional
divergence load estimate hold on the same good event for both orientations. -/
theorem blockOscStmt_cond : blockOscStmt := by
  intro d inst
  by_cases hd : 2 ≤ d
  swap
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intro gamma cstar _ _ P hP ν
    exact (hd (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension).elim
  obtain ⟨η0, A, hη0, hη01, hA, henergy⟩ := block_perturbed_energy d
  obtain ⟨L, hL, hcenter⟩ := exists_block_centered_potential_le d
  obtain ⟨S, hS, hfrac⟩ := exists_block_fractional_potential_le d
  obtain ⟨G, hG, hload⟩ := exists_block_load_normalized_le d hd
  let V := (3 : ℝ) ^ (3 * (d : ℝ) / 2)
  let C₀ := (L + S) * (A * V)
  let C := (1 + G) * C₀
  have hV : 0 < V := by dsimp [V]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨η0, C, hη0, hη01, by dsimp [C]; positivity, ?_⟩
  intro gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall h σ B a0 e he F hF
  have H := henergy gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall e he F hF
  filter_upwards [H, ae_block_gradient_sq_integrable hP m e F] with ω hw hs
  intro hgood adjoint k hmk hk Q Qstar D u hu u0 g
  let R := originCube d k
  have hQ : openCubeSet R = Q := by
    rw [Composite.composite_openCubeSet_eq, energygood_origin_basePoint]
    rfl
  let v := u.castDomain hQ.symm
  have hvg : v.grad = u.grad := H1Function.grad_castDomain hQ.symm u
  have hvu : v.toFun = u0 := H1Function.toFun_castDomain hQ.symm u
  have hv : Energy.isBlockPotentialOn e (F adjoint) ω v := by
    change v.grad =ᵐ[volume.restrict (openCubeSet R)] _
    rw [hvg, hQ]
    exact hu
  let i : Fin d := ⟨0, by have H := NeZero.ne d; omega⟩
  have htest : Blocks.upperBlockDerivativeSize P hP ν m h h0 ω ≤ η := hgood.2.1
  obtain ⟨hcont, hsize, hdiff⟩ := block_load_divergence_bounds P hP ν m h h0 k hk ω adjoint hη.le htest
  let N := cubeBesovNegativeVectorSeminormTwo R (1 / 4) v.grad
  have hN0 : 0 ≤ N := cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp R (by norm_num) _
    (MemLp.of_eval v.grad_memL2_normalizedCubeMeasure)
  have hN : N ≤ (A * V) * D := by
    have H' := (hw hgood k hmk hk adjoint).2 v hv
    change N ≤ A * Energy.blockNormalizedEnergy ν σ (openCubeSet R) v.grad at H'
    rw [hvg, hQ] at H'
    exact H'.trans ((mul_le_mul_of_nonneg_left
      (block_potential_energy_le_enlarged hmk hk ν σ e (F adjoint) ω (hs adjoint) u hu) hA.le).trans_eq
      (by change A * (V * D) = _; ring))
  let a := (3 : ℝ) ^ (-k) * normalizedL2On Q (fun x => u0 x - volumeAverage Q u0)
  let b := ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) *
      Blocksetup.blockFractionalSeminorm 0 k (fun x => u0 x • basisVec i)
  have ha : ENNReal.ofReal a ≤ ENNReal.ofReal (L * N) := by
    have H' := hcenter R v
    change ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On (openCubeSet R)
      (fun x => v.toFun x - volumeAverage (openCubeSet R) v.toFun)) ≤ ENNReal.ofReal (L * N) at H'
    rw [hvu, hQ] at H'
    exact H'
  have hb : b ≤ ENNReal.ofReal (S * N) := by
    have H' := hfrac k v i
    dsimp only [b, Blocksetup.blockFractionalSeminorm]
    simpa only [add_zero, hvu] using H'
  have hab : ENNReal.ofReal a + b ≤ ENNReal.ofReal (C₀ * D) := by
    refine (add_le_add ha hb).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hL.le hN0) (mul_nonneg hS.le hN0), ← add_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hN (add_nonneg hL.le hS.le)).trans_eq (by dsimp only [C₀]; ring)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have Hload := hload k i hη.le (effectiveDiffusivity P hP m ν).2 v _ hcont hsize hdiff
  have Hload' : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
      Blocksetup.blockFractionalSeminorm 0 k g ≤ ENNReal.ofReal (G * η) * (ENNReal.ofReal a + b) := by
    dsimp only [a, b, g, blockLocalLoad, Blocksetup.blockFractionalSeminorm]
    simp only [add_zero]
    change openCubeSet (originCube d k) = openCube (0 : Vec d) ((3 : ℝ) ^ k) at hQ
    simpa only [hvu, hQ, σ, B] using Hload
  refine ⟨hab.trans (ENNReal.ofReal_le_ofReal ?_), Hload'.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC₀.le (by linarith)) hD
  · refine (mul_le_mul_right hab _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hG.le hη.le)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith only [mul_nonneg hη.le (mul_nonneg hC₀.le hD)]

end SpontaneousStochasticity.Energygood
