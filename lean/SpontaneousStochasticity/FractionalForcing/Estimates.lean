module

public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Deterministic.MultiscaleQuantities
public import Homogenization.PDE.DirichletRHS
public import Homogenization.PDE.EnergyIdentities
public import Homogenization.Sobolev.Fractional.Definitions
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.FractionalForcing.Load
import SpontaneousStochasticity.FractionalForcing.OpenCube
import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.EllipticityFiniteQ.Series

/-!
# Normalized fractional forcing estimates for Section 5

The energy and value bounds use the same physical half-order force on the
recentered cube. The symmetric part of either signed coefficient is
`ν I`, and the ellipticity budget is computed for the coefficient of the
equation being solved.
-/

public section

namespace SpontaneousStochasticity.FractionalForcing

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

variable {d : ℕ}

private theorem forcing_volumeAverage_smul (U : Set (Vec d)) (ν : ℝ) (f : Vec d → ℝ) :
    volumeAverage U (fun x => ν * f x) = ν * volumeAverage U f := by
  rw [volumeAverage, volumeAverage, integral_const_mul]
  ring

private theorem forcing_energy_symmPart_smul_one {U : Set (Vec d)} (hU : MeasurableSet U)
    (a : CoeffField d) (G : Vec d → Vec d) (ν : ℝ) (hν : 0 ≤ ν)
    (ha : ∀ x ∈ U, symmPart (a x) = ν • (1 : Mat d)) :
    Real.sqrt (volumeAverage U (coefficientEnergyDensity a G)) =
      Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (G x)) := by
  have heq : volumeAverage U (coefficientEnergyDensity a G) =
      volumeAverage U (fun x => ν * euclideanNorm (G x) ^ 2) := by
    unfold volumeAverage
    congr 1
    apply setIntegral_congr_fun hU
    intro x hx
    simp only [coefficientEnergyDensity, ha x hx, vecDot_matVecMul_smul_one, euclideanNorm_sq]
  rw [heq, forcing_volumeAverage_smul, Real.sqrt_mul hν, normalizedL2On]

private theorem forcing_normalize_energy {ν σ ellInv A B C : ℝ}
    (hν : 0 ≤ ν) (hσ : 0 < σ)
    (h : Real.sqrt ν * A ≤ C * Real.sqrt ellInv * B) :
    Real.sqrt (ν / σ) * A ≤ C * Real.sqrt (σ * ellInv) * (σ⁻¹ * B) := by
  rw [Real.sqrt_div hν]
  have hs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  calc
    Real.sqrt ν / Real.sqrt σ * A = (Real.sqrt ν * A) / Real.sqrt σ := by ring
    _ ≤ (C * Real.sqrt ellInv * B) / Real.sqrt σ :=
      div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hσ.le]
      have hInv : Real.sqrt σ * σ⁻¹ = (Real.sqrt σ)⁻¹ := by
        field_simp [hσ.ne', hs]
        exact Real.sq_sqrt hσ.le
      calc
        _ = C * Real.sqrt ellInv * (Real.sqrt σ * σ⁻¹) * B := by rw [hInv]; ring
        _ = _ := by ring

/-- The order-half zero-Dirichlet branch of ABK (2.82), paired with the
value estimate from (2.79) and (C.8). The physical energy of the load uses
normalized volume in the first variable and volume in the second. -/
theorem exists_half_zero_trace_openCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (F : Vec d → Vec d)
        (v : H10Function (openCube z ((3 : ℝ) ^ j))) (lam Lam : ℝ),
        IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a →
        IsZeroTraceDirichletRhsWeakSolution a (openCube z ((3 : ℝ) ^ j)) v (-F) →
        MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2
          (normalizedCubeMeasure (originCube d j)) →
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
          ∂Gagliardo.gagliardoCubeMeasure (originCube d j)
        E < ∞ →
        let L := (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
        let B := (3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal
        Real.sqrt (volumeAverage (openCube z ((3 : ℝ) ^ j))
            (coefficientEnergyDensity a v.toH1Function.grad)) ≤ C * Real.sqrt L * B ∧
        (3 : ℝ) ^ (-j) * normalizedL2On (openCube z ((3 : ℝ) ^ j)) v.toH1Function.toFun ≤
          C * L * B := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_half_besov_zero_trace_openCube d
  obtain ⟨C₂, hC₂, h₂⟩ := exists_half_besov_bound_of_euclidean_force d
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro z j a F v lam Lam ha hw hF E hE L B
  let Q := originCube d j
  let Fc : CenteredCubeEuclideanL2Field d j :=
    ⟨fun x => F (x + z), by
      simpa only [Q, centeredCubeDomain,
        cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure] using hF⟩
  obtain ⟨hFbesov, hFbound⟩ := h₂ j Fc hE
  rw [mul_assoc] at hFbound
  change cubeBesovPositiveVectorSeminormTwo Q (1 / 2) (fun x => -F (x + z)) ≤ C₂ * B
    at hFbound
  obtain ⟨henergy, hvalue⟩ := h₁ z j a F v lam Lam ha hw hFbesov
  have hL : 0 ≤ L := inv_nonneg.mpr (multiscale_ellipticity_lambdaSq_finite_nonneg
    Q (1 / 4) 2 _ (by norm_num) (by norm_num))
  constructor
  · calc
      _ ≤ C₁ * Real.sqrt L * _ := henergy
      _ ≤ C₁ * Real.sqrt L * (C₂ * B) :=
        mul_le_mul_of_nonneg_left hFbound (mul_nonneg hC₁.le (Real.sqrt_nonneg _))
      _ = C₁ * C₂ * Real.sqrt L * B := by ring
  · calc
      _ ≤ C₁ * L * _ := hvalue
      _ ≤ C₁ * L * (C₂ * B) := mul_le_mul_of_nonneg_left hFbound (mul_nonneg hC₁.le hL)
      _ = C₁ * C₂ * L * B := by ring

/-- The order-half estimates used in omission and local block, with
`L = σ λ⁻¹` and load `σ⁻¹ 3^(j/2) [F]_{H̲^(1/2)}`. The two sides of the
weak equation are represented using the paper's divergence sign. -/
theorem exists_normalized_half_zero_trace_openCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (F : Vec d → Vec d)
        (v : H10Function (openCube z ((3 : ℝ) ^ j))) (lam Lam ν σ : ℝ),
        IsEllipticFieldOn lam Lam (openCube z ((3 : ℝ) ^ j)) a →
        IsZeroTraceDirichletRhsWeakSolution a (openCube z ((3 : ℝ) ^ j)) v (-F) →
        0 < ν → 0 < σ →
        (∀ x ∈ openCube z ((3 : ℝ) ^ j), symmPart (a x) = ν • (1 : Mat d)) →
        MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2
          (normalizedCubeMeasure (originCube d j)) →
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
          ∂Gagliardo.gagliardoCubeMeasure (originCube d j)
        E < ∞ →
        let L := σ * (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
        let B := σ⁻¹ * ((3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal)
        Real.sqrt (ν / σ) *
            normalizedL2On (openCube z ((3 : ℝ) ^ j))
              (fun x => euclideanNorm (v.toH1Function.grad x)) ≤ C * Real.sqrt L * B ∧
        (3 : ℝ) ^ (-j) * normalizedL2On (openCube z ((3 : ℝ) ^ j)) v.toH1Function.toFun ≤
          C * L * B := by
  obtain ⟨C, hC, h⟩ := exists_half_zero_trace_openCube d
  refine ⟨C, hC, ?_⟩
  intro z j a F v lam Lam ν σ ha hw hν hσ hsymm hF E hE L B
  let Q := originCube d j
  let ellInv := (lambdaSq Q (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
  let A := (3 : ℝ) ^ ((j : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal
  obtain ⟨henergy, hvalue⟩ := h z j a F v lam Lam ha hw hF hE
  rw [forcing_energy_symmPart_smul_one (measurableSet_of_isEllipticFieldOn ha)
    a v.toH1Function.grad ν hν.le hsymm] at henergy
  constructor
  · exact forcing_normalize_energy hν.le hσ henergy
  · calc
      _ ≤ C * ellInv * A := hvalue
      _ = C * L * B := by
        change C * ellInv * A = C * (σ * ellInv) * (σ⁻¹ * A)
        field_simp [hσ.ne']

private theorem forcing_triadicCube_eq_openCube (M : ℕ+) :
    (↑(triadicCube d M) : Set (Vec d)) = openCube 0 ((3 : ℝ) ^ (M.val : ℤ)) := by
  change openCube 0 ((3 : ℝ) ^ M.val) = _
  rw [zpow_natCast]

/-- The normalized pair for the centered positive-natural triadic cubes. -/
theorem exists_normalized_half_zero_trace_triadicCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ+) (a : CoeffField d) (F : Vec d → Vec d)
        (v : H10Function (triadicCube d M : Set (Vec d))) (lam Lam ν σ : ℝ),
        IsEllipticFieldOn lam Lam (triadicCube d M : Set (Vec d)) a →
        IsZeroTraceDirichletRhsWeakSolution a (triadicCube d M : Set (Vec d)) v (-F) →
        0 < ν → 0 < σ →
        (∀ x ∈ (triadicCube d M : Set (Vec d)), symmPart (a x) = ν • (1 : Mat d)) →
        MemLp (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure (originCube d M.val)) →
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F p.1 - F p.2) ^ 2 / euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
          ∂Gagliardo.gagliardoCubeMeasure (originCube d M.val)
        E < ∞ →
        let L := σ * (lambdaSq (originCube d M.val) (1 / 4) (.finite 2) a)⁻¹
        let B := σ⁻¹ * ((3 : ℝ) ^ ((M.val : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal)
        Real.sqrt (ν / σ) *
            normalizedL2On (triadicCube d M : Set (Vec d))
              (fun x => euclideanNorm (v.toH1Function.grad x)) ≤ C * Real.sqrt L * B ∧
        (3 : ℝ) ^ (-(M.val : ℤ)) *
            normalizedL2On (triadicCube d M : Set (Vec d)) v.toH1Function.toFun ≤ C * L * B := by
  obtain ⟨C, hC, h⟩ := exists_normalized_half_zero_trace_openCube d
  refine ⟨C, hC, ?_⟩
  intro M a F v lam Lam ν σ ha hw hν hσ hsymm hF E hE L B
  let U := (triadicCube d M : Set (Vec d))
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (M.val : ℤ))
  have hUV : U = V := forcing_triadicCube_eq_openCube M
  let w := v.castDomain hUV
  have hw' : IsZeroTraceDirichletRhsWeakSolution a V w (-F) := by
    intro φ
    have hh := hw (φ.castDomain hUV.symm)
    change (∫ x in U, _) = ∫ x in U, _ at hh
    simp only [H10Function.castDomain_toH1Function_grad,
      show volume.restrict U = volume.restrict V from congrArg volume.restrict hUV] at hh
    simpa only [w, H10Function.castDomain_toH1Function_grad] using hh
  have ha' : IsEllipticFieldOn lam Lam V a := hUV ▸ ha
  have hsymm' : ∀ x ∈ V, symmPart (a x) = ν • (1 : Mat d) := hUV ▸ hsymm
  have h' := h 0 M.val a F w lam Lam ν σ ha' hw' hν hσ hsymm'
    (by simpa only [add_zero] using hF)
    (by simpa only [add_zero] using hE)
  simp only [w, H10Function.castDomain_toH1Function_grad, H10Function.castDomain_toH1Function_toFun,
    add_zero, Int.cast_natCast] at h'
  rw [← forcing_triadicCube_eq_openCube (d := d) M] at h'
  exact h'

end SpontaneousStochasticity.FractionalForcing
