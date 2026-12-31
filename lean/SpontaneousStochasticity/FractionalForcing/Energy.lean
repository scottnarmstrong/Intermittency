module

public import Homogenization.Deterministic.CoarsePoincareRHS.FinalTheorems.ZeroDirichletEnergy
import Homogenization.Deterministic.WeakFluxRHS.WeakSolutionBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.NegNormToL2

/-!
# Zero-Dirichlet forcing at order one half

The two estimates at the normalized Besov forcing scale. The positive
seminorm in this file already includes the factor (3^{m/2}).
-/

public section

namespace SpontaneousStochasticity.FractionalForcing

open Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem half_envelope_eq {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : CoeffField d) (g : Vec d → Vec d)
    (hg : CubeVectorBesovHRegularity Q (1 / 2) g) :
    zeroTraceDirichletEnergyEnvelope Q a (1 / 2) g =
      (1000 + 2 * Real.sqrt 240000 * Real.sqrt 2) *
        ((d : ℝ) * (3 : ℝ) ^ ((d : ℝ) + 1 / 2)) ^ 2 *
        (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ *
        (cubeBesovPositiveVectorSeminormTwo Q (1 / 2) g) ^ 2 := by
  let L := (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
  let D := (d : ℝ) * (3 : ℝ) ^ ((d : ℝ) + 1 / 2)
  let B := cubeBesovPositiveVectorSeminormTwo Q (1 / 2) g
  have hL : 0 ≤ L := inv_nonneg.mpr
    (multiscale_ellipticity_lambdaSq_finite_nonneg Q (1 / 4) 2 a (by norm_num) (by norm_num))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove Q _ g
    hg.partialSeminorms_bddAbove
  unfold zeroTraceDirichletEnergyEnvelope
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    show 250 * ((1 / 2 : ℝ)⁻¹) ^ 2 = 1000 by norm_num,
    show 15000 * ((1 / 2 : ℝ)⁻¹) ^ 4 = 240000 by norm_num]
  change ((d : ℝ) * ((3 : ℝ) ^ ((d : ℝ) + 1 / 2) * B)) ^ 2 * (1000 * L) +
    2 * |(d : ℝ) * ((3 : ℝ) ^ ((d : ℝ) + 1 / 2) * B)| *
      Real.sqrt (240000 * L ^ 2 *
        ((d : ℝ) * ((3 : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt 2)) ^ 2 * B ^ 2) = _
  rw [← mul_assoc (d : ℝ) _ B, ← mul_assoc (d : ℝ) _ (Real.sqrt 2)]
  change (D * B) ^ 2 * (1000 * L) + 2 * |D * B| *
    Real.sqrt (240000 * L ^ 2 * (D * Real.sqrt 2) ^ 2 * B ^ 2) = _
  rw [abs_of_nonneg (mul_nonneg hD hB),
    show (240000 : ℝ) * L ^ 2 * (D * Real.sqrt 2) ^ 2 * B ^ 2 =
      240000 * (L * D * Real.sqrt 2 * B) ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 240000),
    Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg hL hD) (Real.sqrt_nonneg _)) hB)]
  ring

/-- The order-half zero-Dirichlet energy estimate and its zero-trace value
consequence on the coarse-graining cube. -/
theorem exists_half_besov_zero_trace_estimates (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Homogenization.TriadicCube d) (a : CoeffField d) (g : Vec d → Vec d)
        (v : H10Function (cubeSet Q)) (lam Lam : ℝ),
        IsEllipticFieldOn lam Lam (cubeSet Q) a →
        IsZeroTraceDirichletRhsWeakSolution a (cubeSet Q) v g →
        CubeVectorBesovHRegularity Q (1 / 2) g →
        Real.sqrt (cubeAverage Q (coefficientEnergyDensity a v.toH1Function.grad)) ≤
          C * Real.sqrt ((lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) *
            cubeBesovPositiveVectorSeminormTwo Q (1 / 2) g ∧
        cubeBesovScaleWeight 1 Q * cubeLpNorm Q 2 v.toH1Function.toFun ≤
          C * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ *
            cubeBesovPositiveVectorSeminormTwo Q (1 / 2) g := by
  let D := (d : ℝ) * (3 : ℝ) ^ ((d : ℝ) + 1 / 2)
  let K := 1000 + 2 * Real.sqrt 240000 * Real.sqrt 2
  let H := 1000 * (K * D ^ 2) + 240000 * (D * Real.sqrt 2) ^ 2
  let C₁ := Real.sqrt (K * D ^ 2)
  let C₂ := (2 * negNormBaseConst d) * Real.sqrt H
  refine ⟨max 1 (max C₁ C₂), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Q a g v lam Lam hEll hweak hg
  let L := (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
  let B := cubeBesovPositiveVectorSeminormTwo Q (1 / 2) g
  let E := cubeAverage Q (coefficientEnergyDensity a v.toH1Function.grad)
  have hL : 0 ≤ L := inv_nonneg.mpr
    (multiscale_ellipticity_lambdaSq_finite_nonneg Q (1 / 4) 2 a (by norm_num) (by norm_num))
  have hB : 0 ≤ B := cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove Q _ g
    hg.partialSeminorms_bddAbove
  have hE := coefficientEnergy_average_le_zeroTraceDirichletEnergyEnvelope_noteConstants_expanded_of_isZeroTraceDirichletRhsWeakSolution_of_cubeVectorBesovHRegularity
    v (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) hEll hweak hg
  rw [half_envelope_eq Q a g hg] at hE
  change E ≤ K * D ^ 2 * L * B ^ 2 at hE
  have hKD : 0 ≤ K * D ^ 2 := by dsimp [K]; positivity
  have hgrad : Real.sqrt E ≤ C₁ * Real.sqrt L * B := by
    refine (Real.sqrt_le_sqrt hE).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hKD hL), Real.sqrt_mul hKD, Real.sqrt_sq hB]
  constructor
  · exact hgrad.trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right 1 _))
          (Real.sqrt_nonneg _)) hB
  have hw : IsH1DirichletRhsWeakSolutionOn a (cubeSet Q) v.toH1Function g := by
    intro φ
    exact hweak φ
  have hneg :=
    cubeBesovNegativeVectorSeminormTwo_grad_le_sqrt_intrinsicGlobalEnergyForce_noteConstants_expanded_of_h1DirichletRhsWeakSolutionOn_of_cubeVectorBesovHRegularity
      Q a g v.toH1Function (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) hEll hw hg
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    show 250 * ((1 / 2 : ℝ)⁻¹) ^ 2 = 1000 by norm_num,
    show 15000 * ((1 / 2 : ℝ)⁻¹) ^ 4 = 240000 by norm_num,
    ← mul_assoc (d : ℝ) _ (Real.sqrt 2)] at hneg
  change cubeBesovNegativeVectorSeminormTwo Q (1 / 2) v.toH1Function.grad ≤
    Real.sqrt (1000 * L * E + 240000 * L ^ 2 * (D * Real.sqrt 2) ^ 2 * B ^ 2) at hneg
  have hrad :
      1000 * L * E + 240000 * L ^ 2 * (D * Real.sqrt 2) ^ 2 * B ^ 2 ≤
        H * (L * B) ^ 2 := by
    calc
      _ ≤ 1000 * L * (K * D ^ 2 * L * B ^ 2) +
          240000 * L ^ 2 * (D * Real.sqrt 2) ^ 2 * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hE (mul_nonneg (by norm_num) hL)) le_rfl
      _ = _ := by dsimp [H]; ring
  have hneg' := hneg.trans (Real.sqrt_le_sqrt hrad)
  rw [Real.sqrt_mul (by dsimp [H]; positivity), Real.sqrt_sq (mul_nonneg hL hB)] at hneg'
  have hv := cubeLpNorm_h10_le_negativeBesov_quarter Q v (s := 1) (by norm_num) le_rfl
  calc
    _ ≤ 2 * negNormBaseConst d * cubeBesovNegativeVectorSeminormTwo Q (1 / 2)
          v.toH1Function.grad := hv
    _ ≤ 2 * negNormBaseConst d * (Real.sqrt H * (L * B)) :=
      mul_le_mul_of_nonneg_left hneg' (mul_nonneg two_pos.le (negNormBaseConst_pos d).le)
    _ = C₂ * L * B := by dsimp [C₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right 1 _)) hL) hB

end SpontaneousStochasticity.FractionalForcing
