module

public import MatrixChaos.Separable.Smooth.Drivers.Block
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Euler.MomentsQ.Product

/-! # Uniform moments of Euler limits of derivative fields -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Smooth

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

section

variable (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hm : ∀ μ t x, Measurable fun ω => Xd μ t ω x)
    (hc : ∀ μ ω x, Continuous fun t => Xd μ t ω x)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d))

include hk₀ hm hc hg hcen hcov in
/-- Uniform Frobenius moments of every dyadic Euler limit of a derivative-field driver.
The bound is uniform over the spatial points in the entries and over times up to `T`. -/
theorem integral_frobNorm_rpow_blockLimit_le {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t ≤ T →
      ∀ (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
        (Y : Ω → Matrix (Fin n) (Fin n) ℝ),
      TendstoInL2 P (fun m : ℕ => eulerProd (derivDriver Xd c μ k l x)
        (uniformPartition t (2 ^ m))) atTop Y →
      Integrable (fun ω => frobNorm (Y ω) ^ q) P ∧
        (∫ ω, frobNorm (Y ω) ^ q ∂P) ≤ C := by
  obtain ⟨C₀, h⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov c μ k l T
  let K := (n : ℝ) ^ 2 * max C₀ 0
  have hK : 0 ≤ K := by positivity
  have hq₀ : 0 ≤ q := by linarith
  have hq₁ : 0 ≤ q - 1 := by linarith
  let A := q * (q - 1) / 2 * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨(n : ℝ) ^ (q / 2) * Real.exp (A * T), by positivity, fun t ht x Y hY => ?_⟩
  have hB := (h x).mono ht
  have hsq (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ t) (Z : Matrix (Fin n) (Fin n) ℝ) :
      (∫ ω, frobNorm ((derivDriver Xd c μ k l x b ω -
        derivDriver Xd c μ k l x a ω) * Z) ^ (2 : ℕ) ∂P) ≤
        K * ((b : ℝ) - a) * frobNorm Z ^ (2 : ℕ) :=
    (hB.integral_frobNorm_sq_increment_mul_le hab hb Z).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))) (sq_nonneg _))
  obtain ⟨hi, hI⟩ := hB.integral_frobNorm_rpow_limit_le hq hK hsq hY
  exact ⟨hi, hI.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hA))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

end

end MatrixChaos.Smooth
