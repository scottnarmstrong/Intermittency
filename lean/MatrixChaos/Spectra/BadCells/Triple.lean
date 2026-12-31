module

public import MatrixChaos.Frozen.Defs.closedCube
public import MatrixChaos.Spectra.Defs
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Spectra.BadCells.Grid
import MatrixChaos.Spectra.Moments.Cube

/-! # Cubes with a triple of large tilted mass (`12-spectra.tex:143`)

The last condition in the definition of a bad cube: the `s`-moment of the mass of `3Q` bounds the
expected mass of `Q` on the event that the mass of `3Q` is large. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Chebyshev's inequality at order `s > 1` for the mass of an event. -/
private theorem indicator_le_rpow {x l : ℝ≥0∞} {s : ℝ} (hs : 1 < s) (h : l < x)
    (hx : x ≠ ∞) : x ≤ l ^ (1 - s) * x ^ s := by
  have hx0 : x ≠ 0 := (pos_of_gt h).ne'
  calc
    x = x ^ (1 - s) * x ^ s := by
      rw [← ENNReal.rpow_add _ _ hx0 hx, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ _ := by
      refine mul_le_mul_left ?_ _
      rw [show 1 - s = -(s - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow h.le (by linarith)

/-- **The last condition for a bad cube** (`12-spectra.tex:143`): if the `s`-moments of the masses
of cubes of side at most one are bounded as in Lemma 12.5(iii), then the expected mass of `Q` on the
event that `σ(3Q) > r^{d - I - δ}` is at most `C 3^{sd} |Q| r^{(s - 1)δ/2}`. -/
theorem lintegral_badTriple_le {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσ : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    {s I δ C : ℝ} (hs : 1 < s) (hI : 0 ≤ I) (hsI : (s - 1) * I ≤ δ / 2) (hC : 0 < C)
    (hmom : ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
      ∫⁻ ω, σ ω (closedCube a r hr) ^ s ∂P ≤
        ENNReal.ofReal (C * (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * I)))
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr3 : 3 * r ≤ 1) :
    ∫⁻ ω, {ω | ENNReal.ofReal (r ^ ((d : ℝ) - I - δ)) < σ ω (tripleCube a r hr)}.indicator
        (fun ω => σ ω (closedCube a r hr)) ω ∂P ≤
      volume (closedCube a r hr) * ENNReal.ofReal (C * (3 ^ d) ^ s * r ^ ((s - 1) * δ / 2)) := by
  let l := r ^ ((d : ℝ) - I - δ)
  have hl : 0 < l := Real.rpow_pos_of_pos hr _
  let a' := a - WithLp.toLp 2 fun _ : Fin d => r
  have h3 : 0 < 3 * r := by positivity
  let T := closedCube a' (3 * r) h3
  have hfin (ω : Ω) : σ ω T ≠ ∞ := by
    have := hσ ω
    have hK := (isCompact_closedBall (fun i : Fin d => a' i + 3 * r / 2) (3 * r / 2)).image
      (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ)
    have hT : T ⊆ WithLp.toLp 2 ''
        Metric.closedBall (fun i : Fin d => a' i + 3 * r / 2) (3 * r / 2) :=
      fun x hx => ⟨WithLp.ofLp x, hx, rfl⟩
    exact ((measure_mono hT).trans_lt hK.measure_lt_top).ne
  have hpt (ω : Ω) : {ω | ENNReal.ofReal l < σ ω (tripleCube a r hr)}.indicator
      (fun ω => σ ω (closedCube a r hr)) ω ≤ ENNReal.ofReal l ^ (1 - s) * σ ω T ^ s := by
    by_cases hω : ENNReal.ofReal l < σ ω (tripleCube a r hr)
    swap
    · rw [indicator_of_notMem (s := {ω | ENNReal.ofReal l < σ ω (tripleCube a r hr)}) hω]
      exact zero_le
    rw [indicator_of_mem (s := {ω | ENNReal.ofReal l < σ ω (tripleCube a r hr)}) hω]
    have hT : ENNReal.ofReal l < σ ω T :=
      lt_of_lt_of_le hω (measure_mono (badTriple_subset_closedCube a hr))
    exact (measure_mono ((badCell_subset_triple a hr).trans
      (badTriple_subset_closedCube a hr))).trans (indicator_le_rpow hs hT (hfin ω))
  refine (lintegral_mono hpt).trans ?_
  have hltop : ENNReal.ofReal l ^ (1 - s) ≠ ∞ := by
    rw [ENNReal.ofReal_rpow_of_pos hl]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hltop]
  refine (mul_le_mul_right (hmom a' _ h3 hr3) _).trans ?_
  rw [energyLimit_closedCube_volume, ENNReal.ofReal_rpow_of_pos hl,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs0 : 0 < s := one_pos.trans hs
  have hss : 0 ≤ (s ^ 2 - s) * I := mul_nonneg (by nlinarith) hI
  have h3I : (3 * r) ^ (-(s ^ 2 - s) * I) ≤ r ^ (-(s ^ 2 - s) * I) :=
    Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
  have hr1 : r ≤ 1 := by linarith
  have hpow : ((3 * r) ^ d) ^ s = (3 ^ d) ^ s * r ^ (d * s) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r d,
      ← Real.rpow_mul hr.le]
  have hexp : l ^ (1 - s) * (r ^ (d * s) * r ^ (-(s ^ 2 - s) * I)) ≤
      r ^ d * r ^ ((s - 1) * δ / 2) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_natCast r d,
      ← Real.rpow_add hr]
    refine Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_
    have := mul_le_mul_of_nonneg_left hsI (by linarith : 0 ≤ s - 1)
    linarith
  calc
    _ ≤ l ^ (1 - s) * (C * ((3 ^ d) ^ s * r ^ (d * s)) * r ^ (-(s ^ 2 - s) * I)) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3I (by positivity))
        (Real.rpow_nonneg hl.le _)
    _ = C * (3 ^ d) ^ s * (l ^ (1 - s) * (r ^ (d * s) * r ^ (-(s ^ 2 - s) * I))) := by ring
    _ ≤ C * (3 ^ d) ^ s * (r ^ d * r ^ ((s - 1) * δ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end MatrixChaos.Spectra
