module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # The uniform probability measure on the unit sphere

`crvSphere d` is the law of `x / |x|` for `x` uniform on the unit ball of `ℝ^d`. It is a
probability measure, carried by the unit sphere and invariant under rotations; the integral of a
function of `w · p` is the same for all unit vectors `p`. -/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- The open unit ball of `ℝ^d` for the Euclidean norm. -/
@[expose] def crvBall (d : ℕ) : Set (Fin d → ℝ) := {x | x ⬝ᵥ x < 1}

/-- The uniform probability measure on the unit sphere of `ℝ^d`: the law of `x / |x|` for `x`
uniform on the unit ball. -/
@[expose] noncomputable def crvSphere (d : ℕ) : Measure (Fin d → ℝ) :=
  (cond volume (crvBall d)).map fun x => (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

/-- The first coordinate vector. -/
@[expose] def crvE (d : ℕ) : Fin d → ℝ := fun i => if (i : ℕ) = 0 then 1 else 0

theorem crvE_dot_self (hd : 0 < d) : crvE d ⬝ᵥ crvE d = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp [crvE, dotProduct]

theorem continuous_crvDot : Continuous fun x : Fin d → ℝ => x ⬝ᵥ x := by
  unfold dotProduct; fun_prop

private theorem measurable_normalize :
    Measurable fun x : Fin d → ℝ => (Real.sqrt (x ⬝ᵥ x))⁻¹ • x :=
  (continuous_crvDot.measurable.sqrt.inv).smul measurable_id

theorem isOpen_crvBall : IsOpen (crvBall d) := isOpen_lt continuous_crvDot continuous_const

theorem volume_crvBall_ne_zero : volume (crvBall d) ≠ 0 :=
  (isOpen_crvBall.measure_pos volume ⟨0, by simp [crvBall]⟩).ne'

theorem volume_crvBall_ne_top : volume (crvBall d) ≠ ∞ := by
  refine ((measure_mono ?_).trans_lt
    (measure_closedBall_lt_top (x := (0 : Fin d → ℝ)) (r := 1))).ne
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun i => x i * x i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.2 (h.trans (le_of_lt hx))

instance isProbabilityMeasure_crvSphere : IsProbabilityMeasure (crvSphere d) := by
  have := cond_isProbabilityMeasure_of_finite (μ := volume) (s := crvBall d)
    volume_crvBall_ne_zero volume_crvBall_ne_top
  exact (Measure.isProbabilityMeasure_map_iff measurable_normalize.aemeasurable).2 this

/-- The measure is carried by the unit sphere. -/
theorem ae_crvSphere (hd : 0 < d) : ∀ᵐ w ∂crvSphere d, w ⬝ᵥ w = 1 := by
  rw [crvSphere, ae_map_iff measurable_normalize.aemeasurable
    (measurableSet_eq_fun continuous_crvDot.measurable measurable_const)]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : ∀ᵐ x : Fin d → ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [(cond_absolutelyContinuous (μ := volume) (s := crvBall d)).ae_le h0] with x hx
  have hp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (fun h => hx (dotProduct_self_eq_zero.1 h)))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- Some rotation of `ℝ^d` maps a given unit vector to another one. -/
private theorem exists_rotation {p q : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) :
    ∃ R : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ), MeasurePreserving R volume volume ∧
      (∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y) ∧ (∀ (c : ℝ) x, R (c • x) = c • R x) ∧ R p = q := by
  have hinner (x y : EuclideanSpace ℝ (Fin d)) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hn {x : Fin d → ℝ} (hx : x ⬝ᵥ x = 1) : ‖WithLp.toLp 2 x‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hinner, hx, Real.sqrt_one]
  let r := (ℝ ∙ (WithLp.toLp 2 p - WithLp.toLp 2 q))ᗮ.reflection
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  refine ⟨(e.trans r.toMeasurableEquiv).trans e.symm, ?_, fun x y => ?_, fun c x => ?_, ?_⟩
  · exact ((PiLp.volume_preserving_toLp (Fin d)).trans r.measurePreserving).trans
      (PiLp.volume_preserving_ofLp (Fin d))
  · change (r (WithLp.toLp 2 x)).ofLp ⬝ᵥ (r (WithLp.toLp 2 y)).ofLp = _
    rw [← hinner, r.inner_map_map, hinner]
  · change (r (WithLp.toLp 2 (c • x))).ofLp = c • (r (WithLp.toLp 2 x)).ofLp
    rw [WithLp.toLp_smul, map_smul, WithLp.ofLp_smul]
  · change (r (WithLp.toLp 2 p)).ofLp = q
    rw [Submodule.reflection_sub ((hn hp).trans (hn hq).symm)]

/-- Rotation invariance: the integral of a function of `w · p` does not depend on the unit
vector `p`. -/
theorem integral_crvSphere_dot {p q : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (f : ℝ → ℝ) : ∫ w, f (w ⬝ᵥ p) ∂crvSphere d = ∫ w, f (w ⬝ᵥ q) ∂crvSphere d := by
  obtain ⟨R, hR, hdot, hsmul, hRp⟩ := exists_rotation hp hq
  have hB : R ⁻¹' crvBall d = crvBall d := by
    ext x; simp [crvBall, hdot]
  have hc : (cond volume (crvBall d)).map R = cond volume (crvBall d) := by
    rw [ProbabilityTheory.cond, Measure.map_smul _ R.measurable.aemeasurable]
    congr 1
    have := (hR.restrict_preimage isOpen_crvBall.measurableSet).map_eq
    rwa [hB] at this
  have hσ : (crvSphere d).map R = crvSphere d := by
    rw [crvSphere, Measure.map_map R.measurable measurable_normalize]
    nth_rw 2 [← hc]
    rw [Measure.map_map measurable_normalize R.measurable]
    congr 1
    funext x
    simp [hdot, hsmul]
  nth_rw 2 [← hσ]
  rw [R.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [← hRp, hdot])

/-- Cauchy–Schwarz against a unit vector. -/
theorem crvDot_sq_le {w p : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) (hp : p ⬝ᵥ p = 1) :
    (w ⬝ᵥ p) ^ 2 ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w p
  have e (x : Fin d → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
  rw [e, e, hw, hp] at h
  simpa [dotProduct] using h

/-- The second moment of a coordinate is `1/d`. -/
theorem integral_crvSphere_dot_sq (hd : 0 < d) {p : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) :
    ∫ w, (w ⬝ᵥ p) ^ 2 ∂crvSphere d = (d : ℝ)⁻¹ := by
  have hi (i : Fin d) : ∫ w, (w i) ^ 2 ∂crvSphere d = ∫ w, (w ⬝ᵥ p) ^ 2 ∂crvSphere d := by
    rw [← integral_crvSphere_dot (p := Pi.single i 1) (by simp) hp fun x => x ^ 2]
    simp
  have hI (i : Fin d) : Integrable (fun w => (w i) ^ 2) (crvSphere d) := by
    refine Integrable.of_bound
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_crvSphere hd] with w hw
    have := crvDot_sq_le hw (p := Pi.single i 1) (by simp)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa using this
  have hs : ∫ w, ∑ i, (w i) ^ 2 ∂crvSphere d = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)), integral_const, probReal_univ, one_smul]
    filter_upwards [ae_crvSphere hd] with w hw
    simpa only [dotProduct, sq] using hw
  rw [integral_finsetSum _ fun i _ => hI i] at hs
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact eq_inv_of_mul_eq_one_right hs

end MatrixChaos.Comparisons
