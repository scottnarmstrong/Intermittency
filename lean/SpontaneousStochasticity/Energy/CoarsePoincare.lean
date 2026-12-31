module

public import SpontaneousStochasticity.Energy.CrudeReadout
public import SpontaneousStochasticity.Interfaces.Energy
public import Homogenization.Deterministic.CoarsePoincare.QTwo

/-! # Gradient and flux readouts of the coarse Poincaré estimate -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Section4.Support BlockDuality
open scoped ENNReal NNReal

private theorem energy_cube_lp_field {d : ℕ} (n : ℤ) {w : Vec d → Vec d}
    (hw : MemVectorL2 (cubeSet (originCube d n)) w) :
    MemLp (fun x => HilbertVec.ofVec (w x)) FiniteLpExponent.two.exponent
      (normalizedCubeMeasure (originCube d n)) := by
  rw [FiniteLpExponent.two_exponent, block_memLp_normalized_origin_iff]
  have hw' := (HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' hw
  rw [block_openCube_origin]
  exact hw'.mono_measure (Measure.restrict_mono (openCubeSet_subset_cubeSet _) le_rfl)

private theorem energy_cube_average_symm_scalar {d : ℕ} (n : ℤ) {ν σ : ℝ} (hν : 0 ≤ ν)
    (hσ : 0 < σ) {a : CoeffField d} (u : AHarmonicFunction a (cubeSet (originCube d n)))
    (ha : ∀ᵐ x ∂volume.restrict (cubeSet (originCube d n)), symmPart (a x) = scalarMatrix ν) :
    Real.sqrt (cubeAverage (originCube d n) (scalarVariationEnergyIntegrand a u)) =
      Real.sqrt σ * Interfaces.Energy.blockNormalizedEnergy ν σ
        (openCube 0 ((3 : ℝ) ^ n)) u.toH1.grad := by
  let Q := originCube d n
  let f (x : Vec d) := ‖HilbertVec.ofVec (u.toH1.grad x)‖ ^ 2
  have he : ∀ᵐ x ∂volume.restrict (cubeSet Q), scalarVariationEnergyIntegrand a u x = ν * f x := by
    filter_upwards [ha] with x hx
    unfold scalarVariationEnergyIntegrand f
    rw [hx, matVecMul_scalarMatrix, vecDot_smul_right, HilbertVec.norm_sq_eq_vecDot]
  have hA : cubeAverage Q (scalarVariationEnergyIntegrand a u) = cubeAverage Q (fun x => ν * f x) := by
    unfold cubeAverage
    rw [integral_congr_ae he]
  have hv : cubeAverage Q (fun x => ν * f x) = ν * volumeAverage (openCube 0 ((3 : ℝ) ^ n)) f := by
    rw [block_openCube_origin]
    unfold cubeAverage volumeAverage
    rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet, integral_const_mul]
    dsimp only [Q]
    ring
  rw [hA]
  change Real.sqrt (cubeAverage Q (fun x => ν * f x)) = _
  rw [hv, Real.sqrt_mul hν]
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On
  rw [← mul_assoc, ← Real.sqrt_mul hσ.le, show σ * (ν / σ) = ν by field_simp]

/-- ABK Proposition 2.7 followed by the small-cube pairing estimate yields
both signed readouts used in sections/06-rate.tex:228–232. The separate
ellipticity factors are at `(1/4,2)` before comparison with the top-cube gauge. -/
theorem block_coarse_poincare_readout (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℤ), m ≤ n → ∀ (φ : Vec d → ℝ) (K : ℝ≥0),
      tsupport φ ⊆ closure (openCube (0 : Vec d) ((3 : ℝ) ^ m)) →
      LipschitzWith K φ → (∀ x, |φ x| + (3 : ℝ) ^ m * (K : ℝ) ≤ 1) →
      ∀ {ν σ : ℝ}, 0 < ν → 0 < σ →
      ∀ {a : CoeffField d} {lam Lam : ℝ},
        (∀ᵐ x ∂volume.restrict (cubeSet (originCube d n)), symmPart (a x) = scalarMatrix ν) →
        IsEllipticFieldOn lam Lam (cubeSet (originCube d n)) a →
        ∀ u : AHarmonicFunction a (cubeSet (originCube d n)),
        let Q := originCube d n
        let O := openCube (0 : Vec d) ((3 : ℝ) ^ m)
        let g := u.toH1.grad
        let D := Interfaces.Energy.blockNormalizedEnergy ν σ
          (openCube (0 : Vec d) ((3 : ℝ) ^ n)) g
        let G := ⨍ x in O, φ x • HilbertVec.ofVec (g x) ∂volume
        let J := ⨍ x in O, φ x • HilbertVec.ofVec (matVecMul (a x) (g x)) ∂volume
        let L := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - m))
        ‖G‖ ≤ C * L * Real.sqrt (σ * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) * D ∧
        ‖σ⁻¹ • J‖ ≤ C * L * Real.sqrt (σ⁻¹ * LambdaSq Q (1 / 4) (.finite 2) a) * D := by
  obtain ⟨C, hC, HC⟩ := block_duality_note_normalized d
  let b := Real.rpow (geometricDiscount (1 / 4) 2) (-1 / 2 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos (geometricDiscount_pos (by norm_num)) _
  refine ⟨C * b, mul_pos hC hb, ?_⟩
  intro m n hmn φ K hsup hlip ht ν σ hν hσ a lam Lam ha hell u Q O g D G J L
  let Fg : CubeEuclideanLpField Q FiniteLpExponent.two := ⟨g, energy_cube_lp_field n u.toH1.grad_memVectorL2⟩
  let Fj : CubeEuclideanLpField Q FiniteLpExponent.two :=
    ⟨fun x => matVecMul (a x) (g x), energy_cube_lp_field n
      (memVectorL2_matVecMul_of_isEllipticFieldOn hell u.toH1.grad_memVectorL2)⟩
  have hG := HC m n hmn φ K hsup hlip ht Fg
  have hJ := HC m n hmn φ K hsup hlip ht Fj
  have ⟨hg, hj⟩ :=
    coarsePoincare_qtwo_note_bounds_of_aHarmonicFunction Q a (1 / 4) (by norm_num) hell u
  have he := energy_cube_average_symm_scalar n hν.le hσ u ha
  rw [he] at hg hj
  let l := lambdaSq Q (1 / 4) (.finite 2) a
  let U := LambdaSq Q (1 / 4) (.finite 2) a
  have hl : 0 ≤ l := multiscale_ellipticity_lambdaSq_finite_nonneg Q _ _ a (by norm_num) (by norm_num)
  have hU : 0 ≤ U := multiscale_ellipticity_LambdaSq_finite_nonneg Q _ _ a (by norm_num) (by norm_num)
  have hrl : Real.rpow l (-1 / 2 : ℝ) = Real.sqrt l⁻¹ := by
    change l ^ (-1 / 2 : ℝ) = Real.sqrt l⁻¹
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hl, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg hl]
  have hru : Real.rpow U (1 / 2 : ℝ) = Real.sqrt U := Real.sqrt_eq_rpow U |>.symm
  have hL : 0 ≤ L := Real.rpow_nonneg (by norm_num) _
  constructor
  · have H := hG.trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hC.le hL))
    change _ ≤ (C * L) * (b * Real.rpow l (-1 / 2 : ℝ) * (Real.sqrt σ * D)) at H
    rw [hrl] at H
    refine H.trans_eq ?_
    change _ = C * b * L * Real.sqrt (σ * l⁻¹) * D
    rw [Real.sqrt_mul hσ.le]
    ring
  · have H := hJ.trans (mul_le_mul_of_nonneg_left hj (mul_nonneg hC.le hL))
    change ‖J‖ ≤ (C * L) * (b * Real.rpow U (1 / 2 : ℝ) * (Real.sqrt σ * D)) at H
    rw [hru] at H
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hσ.le)).trans_eq ?_
    change _ = C * b * L * Real.sqrt (σ⁻¹ * U) * D
    rw [Real.sqrt_mul (inv_nonneg.mpr hσ.le), Real.sqrt_inv]
    have hs : σ⁻¹ * Real.sqrt σ = (Real.sqrt σ)⁻¹ := by
      calc
        _ = ((Real.sqrt σ) ^ (2 : ℕ))⁻¹ * Real.sqrt σ := by rw [Real.sq_sqrt hσ.le]
        _ = _ := by
          rw [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne', mul_one]
    rw [← hs]
    ring

end SpontaneousStochasticity.Energy
