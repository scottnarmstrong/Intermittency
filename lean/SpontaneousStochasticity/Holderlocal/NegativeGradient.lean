module

public import SpontaneousStochasticity.FractionalForcing.Load
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.PDE.EnergyIdentities
import Homogenization.Deterministic.CoarsePoincareRHS.FinalTheorems.ExpandedAndElliptic
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.EllipticityFiniteQ.Series

/-! # The half-order negative gradient estimate with a fractional load -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem load_sqrt_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  linarith only [h]

private theorem residual_isSolenoidal {d : ℕ} {U : Set (Vec d)}
    {a : CoeffField d} {f : H1Function U} {F : Vec d → Vec d}
    (h : IsDivFormWeakSolutionOn a U f F)
    (hA : MemVectorL2 U (fun x => matVecMul (a x) (f.grad x)))
    (hF : MemVectorL2 U F) :
    IsSolenoidalOn U (fun x => matVecMul (a x) (f.grad x) - (-F) x) := by
  intro φ
  simp only [Pi.neg_apply, sub_neg_eq_add, vecDot_add_left]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hA φ.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hF φ.toH1Function.grad_memVectorL2), h φ, neg_add_cancel]

/-- ABK (2.79) at half order, for a general weak solution and a load measured
in the physical Euclidean seminorm. -/
theorem holderlocal_centered_negative_gradient (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (a : CoeffField d) (lam Lam : ℝ)
      (f : H1Function (cubeSet (originCube d j))) (F : CenteredCubeEuclideanL2Field d j),
      let Q := originCube d j
      IsEllipticFieldOn lam Lam (cubeSet Q) a →
      IsDivFormWeakSolutionOn a (cubeSet Q) f F →
      let E := ∫⁻ z : Vec d × Vec d,
        ENNReal.ofReal (euclideanNorm (F z.1 - F z.2) ^ 2 /
          euclideanDist z.1 z.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure Q
      E < ⊤ →
      let L := (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
      let S := (3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal
      cubeBesovNegativeVectorSeminormTwo Q (1 / 2) f.grad ≤
        C * (Real.sqrt L * Real.sqrt (cubeAverage Q (coefficientEnergyDensity a f.grad)) + L * S) := by
  obtain ⟨C₀, hC₀, hF⟩ := FractionalForcing.exists_half_besov_bound_of_euclidean_force d
  let D := (d : ℝ) * ((3 : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := max (Real.sqrt 1000) (Real.sqrt 240000 * D * C₀)
  refine ⟨C, (Real.sqrt_pos.mpr (by norm_num)).trans_le (le_max_left _ _), ?_⟩
  intro j a lam Lam f F Q ha hw E hE L S
  obtain ⟨hg, hbound⟩ := hF j F hE
  have haL2 := memVectorL2_matVecMul_of_isEllipticFieldOn ha f.grad_memVectorL2
  have hFm : MemVectorL2 (cubeSet Q) F := by
    have hm : MemLp (fun x => -F x) 2 (normalizedCubeMeasure Q) := hg.memLp
    have hm' : MemLp (-(-F.toField)) 2 (normalizedCubeMeasure Q) := hm.neg
    rw [neg_neg] at hm'
    exact memVectorL2_cubeSet_of_memLp_normalizedCubeMeasure Q hm'
  have hsol := residual_isSolenoidal hw haL2 hFm
  let B := cubeBesovPositiveVectorSeminormTwo Q (1 / 2) (fun x => -F x)
  let G := cubeAverage Q (coefficientEnergyDensity a f.grad)
  have hG : 0 ≤ G := by
    unfold G cubeAverage
    apply mul_nonneg (inv_nonneg.mpr (cubeVolume_pos _).le)
    exact setIntegral_nonneg (measurableSet_cubeSet Q)
      (fun x hx => coefficientEnergyDensity_nonneg_of_isEllipticFieldOn ha f.grad x hx)
  have hL : 0 ≤ L := inv_nonneg.mpr
    (multiscale_ellipticity_lambdaSq_finite_nonneg Q (1 / 4) 2 a (by norm_num) (by norm_num))
  have hB : 0 ≤ B := cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove Q _ _
    hg.partialSeminorms_bddAbove
  have hn := cubeBesovNegativeVectorSeminormTwo_le_sqrt_intrinsicGlobalEnergyForce_noteConstants_expanded_of_parent_potential_solenoidal
    Q a (fun x => -F x) f.grad (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    ha f.isPotentialOn hsol hg.memLp hg.partialSeminorms_bddAbove
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    show 250 * ((1 / 2 : ℝ)⁻¹) ^ 2 = 1000 by norm_num,
    show 15000 * ((1 / 2 : ℝ)⁻¹) ^ 4 = 240000 by norm_num] at hn
  change _ ≤ Real.sqrt (1000 * L * G + 240000 * L ^ 2 * D ^ 2 * B ^ 2) at hn
  refine hn.trans ((load_sqrt_add_le _ _ (by positivity) (by positivity)).trans ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1000 * L), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1000),
    show (240000 : ℝ) * L ^ 2 * D ^ 2 * B ^ 2 = 240000 * (L * D * B) ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 240000), Real.sqrt_sq (by positivity)]
  have he : Real.sqrt 1000 * Real.sqrt L * Real.sqrt G ≤ C * (Real.sqrt L * Real.sqrt G) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf' : Real.sqrt 240000 * (L * D * B) ≤ C * (L * S) := by
    calc
      _ = Real.sqrt 240000 * D * L * B := by ring
      _ ≤ Real.sqrt 240000 * D * L * (C₀ * S) :=
        mul_le_mul_of_nonneg_left (show B ≤ C₀ * S from hbound.trans_eq (by dsimp [S]; ring))
          (by positivity)
      _ = (Real.sqrt 240000 * D * C₀) * (L * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp [S]; positivity)
  rw [mul_add]
  exact add_le_add he hf'

end SpontaneousStochasticity.Holderlocal
