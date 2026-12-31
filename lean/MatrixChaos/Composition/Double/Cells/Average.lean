module

public import MatrixChaos.Frozen.Defs.cellAverage
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Average

/-! # Jensen's inequality for the cell averages (`sections/07-pf-composition.tex:73`)

`cellAverage F x u = ⨍_{Q} F` for the cube `Q = x + [-½e^{-u}, ½e^{-u}]^d` of volume `e^{-du}`;
for continuous `F`, `|⨍_Q F|_F^n ≤ ⨍_Q |F|_F^n`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The cube `x + [-½e^{-u}, ½e^{-u}]^d` of `cellAverage`. -/
abbrev cellCube (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ k, |y k - c k| ≤ Real.exp (-u) / 2}

theorem cellCube_eq (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    cellCube c u = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.Icc (fun k => c k - Real.exp (-u) / 2) (fun k => c k + Real.exp (-u) / 2) := by
  ext y
  constructor
  · intro h
    exact ⟨fun k => by linarith [(abs_le.1 (h k)).1], fun k => by linarith [(abs_le.1 (h k)).2]⟩
  · rintro ⟨h1, h2⟩ k
    exact abs_le.2 ⟨by linarith [h1 k], by linarith [h2 k]⟩

theorem isCompact_cellCube (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    IsCompact (cellCube c u) := by
  rw [cellCube_eq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc

theorem volume_cellCube (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    volume (cellCube c u) = ENNReal.ofReal (Real.exp (-u)) ^ d := by
  rw [cellCube_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have : ∀ k : Fin d, ENNReal.ofReal ((c k + Real.exp (-u) / 2) - (c k - Real.exp (-u) / 2)) =
      ENNReal.ofReal (Real.exp (-u)) := fun k => by congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem real_volume_cellCube (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    Real.exp (d * u) * (volume (cellCube c u)).toReal = 1 := by
  rw [volume_cellCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul, ← Real.exp_add]
  simp

theorem cellAverage_apply (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) (i j : Fin d) :
    cellAverage F c u i j = Real.exp (d * u) * ∫ y in cellCube c u, F y i j := by
  simp [cellAverage, matrixIntegral]

private theorem integrableOn_cellCube {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) : IntegrableOn f (cellCube c u) :=
  hf.continuousOn.integrableOn_compact (isCompact_cellCube c u)

theorem cellAverage_sub_const {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : Continuous F) (B : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    cellAverage (fun y => F y - B) c u = cellAverage F c u - B := by
  ext i j
  have hFij : Continuous fun y => F y i j := (continuous_apply j).comp ((continuous_apply i).comp hF)
  simp only [cellAverage_apply, Matrix.sub_apply]
  rw [integral_sub (integrableOn_cellCube hFij c u) (integrableOn_const (by
    rw [volume_cellCube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top |>.ne)),
    setIntegral_const, mul_sub, smul_eq_mul]
  have := real_volume_cellCube c u
  simp only [Measure.real]
  linear_combination (-(B i j)) * this

/-- **Jensen's inequality for the cell average**: `|⨍_Q F|_F^n ≤ ⨍_Q |F|_F^n`. -/
theorem frobNorm_cellAverage_pow_le {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : Continuous F) (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    frobNorm (cellAverage F c u) ^ n ≤
      Real.exp (d * u) * ∫ y in cellCube c u, frobNorm (F y) ^ n := by
  set a := cellAverage F c u with ha
  set s := Real.exp (d * u) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hcont : Continuous fun y => frobNorm (F y) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).comp hF
  have hFij (i j : Fin d) : Continuous fun y => F y i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hF)
  -- the Cauchy–Schwarz step
  have hCS (y : EuclideanSpace ℝ (Fin d)) :
      ∑ i, ∑ j, a i j * F y i j ≤ frobNorm a * frobNorm (F y) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
      (fun p => a p.1 p.2) (fun p => F y p.1 p.2)
    rw [Fintype.sum_prod_type] at this
    refine this.trans (le_of_eq ?_)
    simp only [frobNorm, frob_eq_sum_entries, Fintype.sum_prod_type, ← pow_two]
  have hint : ∀ i j, Integrable (fun y => a i j * F y i j) (volume.restrict (cellCube c u)) :=
    fun i j => (integrableOn_cellCube (hFij i j) c u).const_mul _
  have hsq : frobNorm a ^ 2 = s * ∫ y in cellCube c u, ∑ i, ∑ j, a i j * F y i j := by
    rw [frobNorm_sq_eq_sum_entries, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint i j]
    simp only [integral_finsetSum _ fun j _ => hint _ j, integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_two]
    conv_lhs => enter [2]; rw [ha, cellAverage_apply]
    ring
  set T := s * ∫ y in cellCube c u, frobNorm (F y) with hT
  have hA0 : 0 ≤ frobNorm a := frobNorm_nonneg _
  have hAT : frobNorm a ≤ T := by
    rcases hA0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hs0.le (integral_nonneg fun y => frobNorm_nonneg _)
    · refine le_of_mul_le_mul_left ?_ hpos
      calc frobNorm a * frobNorm a = frobNorm a ^ 2 := (pow_two _).symm
        _ = s * ∫ y in cellCube c u, ∑ i, ∑ j, a i j * F y i j := hsq
        _ ≤ s * ∫ y in cellCube c u, frobNorm a * frobNorm (F y) := by
            refine mul_le_mul_of_nonneg_left (integral_mono
              (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j)
              ((integrableOn_cellCube hcont c u).const_mul _) hCS) hs0.le
        _ = frobNorm a * T := by rw [integral_const_mul, hT]; ring
  -- Jensen
  have hvol : volume (cellCube c u) ≠ 0 := by
    rw [volume_cellCube]
    exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)) d).ne'
  have hfin : volume (cellCube c u) ≠ ∞ := by
    rw [volume_cellCube]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (cellCube c u)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have : NeZero (volume.restrict (cellCube c u)) :=
    ⟨fun h => hvol (by simpa [Measure.restrict_apply_univ] using congrArg (· Set.univ) h)⟩
  have hsv : s = ((volume (cellCube c u)).toReal)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (real_volume_cellCube c u))
  have hav (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      ⨍ y, f y ∂(volume.restrict (cellCube c u)) = s * ∫ y in cellCube c u, f y := by
    rw [average_eq, hsv, smul_eq_mul]
    simp [Measure.real]
  have hj := (convexOn_pow n).map_average_le (continuousOn_pow n) isClosed_Ici
    (μ := volume.restrict (cellCube c u)) (f := fun y => frobNorm (F y))
    (Filter.Eventually.of_forall fun y => frobNorm_nonneg _) (integrableOn_cellCube hcont c u)
    (integrableOn_cellCube (hcont.pow n) c u)
  simp only [hav] at hj
  exact (pow_le_pow_left₀ hA0 hAT n).trans hj

end MatrixChaos
