module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MatrixChaos.Composition.Smooth.Limits.Taylor
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Time increments of spatial derivatives

Balance the Taylor remainders against the time increments of the finite
difference. This halves the time exponent and preserves the moment order.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos.Smooth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem time_diffQuot_bound [SFinite P]
    {F : Ω → Space d → ℝ} (hf : ∀ ω, ContDiff ℝ 1 (F ω))
    (hm : Measurable (Function.uncurry F))
    (hDm : StronglyMeasurable fun p : Ω × Space d => fderiv ℝ (F p.1) p.2)
    {q : ℕ} (hq : 0 < q) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ x y, eLpNorm (fun ω => fderiv ℝ (F ω) x - fderiv ℝ (F ω) y) q P ≤
      ENNReal.ofReal (B * ‖x - y‖))
    (x v : Space d) (hv : ‖v‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun ω => r⁻¹ * (F ω (x + r • v) - F ω x) - fderiv ℝ (F ω) x v) q P ≤
      ENNReal.ofReal (B * r) := by
  let R (ω : Ω) := F ω (x + r • v) - F ω x - fderiv ℝ (F ω) x (r • v)
  have he (ω : Ω) : r⁻¹ * (F ω (x + r • v) - F ω x) - fderiv ℝ (F ω) x v =
      (r⁻¹ • R) ω := by
    simp only [R, map_smul, Pi.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc r⁻¹ r,
      inv_mul_cancel₀ hr.ne', one_mul]
  have hF (y : Space d) : Measurable (fun ω => F ω y) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hDf (y : Space d) : StronglyMeasurable (fun ω => fderiv ℝ (F ω) y) :=
    hDm.comp_measurable (measurable_id.prodMk measurable_const)
  have hRm : AEStronglyMeasurable R P :=
    (((hF _).stronglyMeasurable.sub (hF _).stronglyMeasurable).sub
      ((ContinuousLinearMap.apply ℝ ℝ (r • v)).continuous.comp_stronglyMeasurable (hDf x))).aestronglyMeasurable
  have hb (y z : Space d) : ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (F ω) y - fderiv ℝ (F ω) z‖ ^ q) ∂P ≤
      ENNReal.ofReal (B ^ q * ‖y - z‖ ^ q) := by
    rw [← mul_pow]
    exact lintegral_pow_le_of_eLpNorm_le ((hDf y).sub (hDf z)).aestronglyMeasurable hq (hD y z)
  have hpow : (B ^ q) ^ (q : ℝ)⁻¹ = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_inv_cancel₀ (by exact_mod_cast hq.ne'),
      Real.rpow_one]
  rw [show (fun ω => _) = r⁻¹ • R from funext he, eLpNorm_const_smul, ← ofReal_norm,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  refine (mul_le_mul_right (eLpNorm_remainder_le hf hDm hq (pow_nonneg hB _) hb x (r • v) hRm) _).trans ?_
  rw [hpow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  apply ENNReal.ofReal_le_ofReal
  have hv' : ‖r • v‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv
  calc
    r⁻¹ * (B * ‖r • v‖ ^ 2) ≤ r⁻¹ * (B * r ^ 2) := by gcongr
    _ = B * r := by field_simp

/-- A time increment estimate in L^q passes to a spatial directional derivative
with half the exponent if the derivative is spatially Lipschitz in L^q. -/
theorem eLpNorm_spatial_partial_time_sub_le [SFinite P]
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ≥0}
    (hf : ∀ t ω, ContDiff ℝ 1 (F t ω)) (hm : ∀ t, Measurable (Function.uncurry (F t)))
    (hDm : ∀ t, StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (F t p.1) p.2)
    {q : ℕ} (hq : 0 < q) {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htime : ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      eLpNorm (fun ω => F t ω x - F s ω x) q P ≤ ENNReal.ofReal (A * dist t s ^ a))
    (hD : ∀ t ≤ T, ∀ x y,
      eLpNorm (fun ω => fderiv ℝ (F t ω) x - fderiv ℝ (F t ω) y) q P ≤
        ENNReal.ofReal (B * ‖x - y‖))
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1) (s : ℝ≥0) (hs : s ≤ T) (t : ℝ≥0)
    (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun ω => fderiv ℝ (F t ω) x v - fderiv ℝ (F s ω) x v) q P ≤
      ENNReal.ofReal ((2 * B + 2 * A) * dist t s ^ (a / 2)) := by
  by_cases he : t = s
  · subst t
    simp
  let r := dist t s ^ (a / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos (dist_pos.mpr he) _
  have hr₂ : dist t s ^ a = r * r := by
    rw [← Real.rpow_add (dist_pos.mpr he), add_halves]
  have hp : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  let Q (u : ℝ≥0) (ω : Ω) := r⁻¹ * (F u ω (x + r • v) - F u ω x)
  let D (u : ℝ≥0) (ω : Ω) := fderiv ℝ (F u ω) x v
  have hR (u : ℝ≥0) (hu : u ≤ T) : eLpNorm (Q u - D u) q P ≤ ENNReal.ofReal (B * r) :=
    time_diffQuot_bound (hf u) (hm u) (hDm u) hq hB (hD u hu) x v hv hr
  have hQ : eLpNorm (Q t - Q s) q P ≤ ENNReal.ofReal (2 * A * r) := by
    let Δ (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) := F t ω y - F s ω y
    have eq : Q t - Q s = r⁻¹ • (Δ (x + r • v) - Δ x) := by
      funext ω
      simp only [Q, Δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    refine (mul_le_mul_right ((eLpNorm_sub_le hp).trans
      (add_le_add (htime s hs t ht _) (htime s hs t ht _))) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hr₂]
    exact le_of_eq (by field_simp; ring)
  change eLpNorm (D t - D s) q P ≤ _
  rw [show D t - D s = ((Q t - Q s) + (Q s - D s)) - (Q t - D t) by abel]
  have hadd : eLpNorm ((Q t - Q s) + (Q s - D s)) q P ≤
      ENNReal.ofReal (2 * A * r) + ENNReal.ofReal (B * r) := by
    exact (eLpNorm_add_le hp).trans (add_le_add hQ (hR s hs))
  refine (eLpNorm_sub_le hp).trans ((add_le_add hadd (hR t ht)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by change _ ≤ (2 * B + 2 * A) * r; ring_nf; rfl)

end MatrixChaos.Smooth
