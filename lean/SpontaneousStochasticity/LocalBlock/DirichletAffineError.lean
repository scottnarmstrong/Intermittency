module

public import SpontaneousStochasticity.Radial.Negative
public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Radial.Basic
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic

/-! # The affine comparison for a homogeneous Dirichlet potential -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- An affine gradient is harmonic for every constant scalar coefficient.
The zero trace of the test removes its constant flux. -/
theorem localBlock_affine_isScalarForcedEquation {d : ℕ} (Q : TriadicCube d)
    (u : H1Function (openCubeSet Q)) (e : Vec d) (he : ∀ x, u.grad x = e) (σ : ℝ) :
    IsScalarForcedEquation Q σ u 0 := by
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  intro t
  simp only [he, matVecMul_scalarMatrix, vecDot_smul_left, Pi.zero_apply, vecDot_zero_left,
    integral_zero, neg_zero]
  rw [integral_const_mul]
  have hi (i : Fin d) : IntegrableOn (fun x => e i * t.toH1Function.grad x i) (openCubeSet Q) :=
    ((t.toH1Function.grad_memL2 i).integrable (by norm_num)).const_mul _
  unfold vecDot
  rw [integral_finsetSum _ (fun i _ => hi i)]
  suffices (∑ i, ∫ x in openCubeSet Q, e i * t.toH1Function.grad x i) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul, integral_grad_coord_h10_eq_zero, mul_zero]

/-- With the affine boundary datum as scalar comparison and with zero
load, the radial comparison leaves precisely the defect times the
normalized Dirichlet energy, as in line 515. -/
theorem localBlock_dirichletAffineError (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (k : ℤ)
      (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
      (ν σ : ℝ), 0 < ν → 0 < σ →
      let Q := originCube d k
      let μ := normalizedCubeMeasure Q
      (∀ᵐ x ∂μ, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      ∀ (u v : H1Function (openCubeSet Q)) (e : Vec d),
        IsForcedEquation Q a u 0 → (∀ x, v.grad x = e) →
        HasZeroTraceDifferenceOn (openCubeSet Q) u v →
        ∀ δ : ℝ, Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
          (rootPointwiseCoeffFamily Q a) (scalarMatrix σ) ≤ δ →
        (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
            eLpNorm (fun x => u.toFun x - v.toFun x) 2 μ ≤
          C * ENNReal.ofReal δ *
            ((ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
              eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 μ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := Radial.exists_radial_basic_centered d hd
  refine ⟨C, hC, ?_⟩
  intro k a ν σ hν hσ Q μ hsym u v e hu hv htrace δ hδ
  obtain ⟨w, hw, _⟩ := htrace
  have ht : HasH10Difference Q u v := by
    refine ⟨w, Filter.Eventually.of_forall fun x => ?_⟩
    change w.toFun x = u.toFun x - v.toFun x
    rw [hw]
    ring
  let s : FractionalOrder := ⟨3 / 8, by norm_num⟩
  have hz : cubeEuclideanWspKernel s FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
    funext p
    simp [cubeEuclideanWspKernel_apply]
  have hzero : MemCubeEuclideanFullWsp Q s FiniteLpExponent.two (0 : Vec d → Vec d) := by
    constructor
    · have heq : (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) = 0 := by
        funext x
        exact WithLp.toLp_zero 2
      change MemLp (fun _ : Vec d => HilbertVec.ofVec (0 : Vec d)) _ μ
      rw [heq]
      exact MemLp.zero
    · unfold MemCubeEuclideanWsp
      rw [hz]
      exact MemLp.zero
  have hgood := h k a ν σ hν hσ hsym 0 hzero u v hu
    (localBlock_affine_isScalarForcedEquation Q v e hv σ) ht
  have hzE : cubeEuclideanWspESeminorm Q s FiniteLpExponent.two (0 : Vec d → Vec d) = 0 := by
    unfold cubeEuclideanWspESeminorm
    rw [hz, eLpNorm_zero]
  refine hgood.trans ?_
  unfold Radial.radialComparisonBudget
  dsimp only
  rw [show (⟨3 / 8, by norm_num⟩ : FractionalOrder) = s from rfl, hzE, mul_zero, add_zero, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hδ) _) _

end SpontaneousStochasticity.LocalBlock
