module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.ComplexMGF

/-! # Uniqueness for the Laplace transform of a signed density

`sections/11-pf-comparisons.tex:46`: if `∫ e^{⟨ξ, y⟩} h(y) dy = 0` for all `ξ ∈ ℝ^d` (all the
integrals absolutely convergent), then `h = 0` almost everywhere. The positive and negative parts of
`h` have the same moment-generating function in every direction, hence the same characteristic
function (analytic continuation, Mathlib's `eqOn_complexMGF_of_mgf'`), hence the same law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The moment-generating function of a nonnegative density, in the direction `ξ`. -/
private theorem mgf_withDensity {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mgf (fun y => inner ℝ ξ y) (volume.withDensity fun y => ENNReal.ofReal (q y)) t =
      ∫ y, Real.exp (inner ℝ (t • ξ) y) * q y := by
  rw [mgf, integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [ENNReal.toReal_ofReal (hq0 y), real_inner_smul_left, mul_comm]

private theorem integrable_exp_withDensity {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hI : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Integrable fun y => Real.exp (inner ℝ ξ y) * q y)
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Integrable (fun y => Real.exp (t * inner ℝ ξ y))
      (volume.withDensity fun y => ENNReal.ofReal (q y)) := by
  rw [integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hI (t • ξ)).congr (ae_of_all _ fun y => ?_)
  simp [ENNReal.toReal_ofReal (hq0 y), real_inner_smul_left, mul_comm]

/-- **Uniqueness of the Laplace transform.** -/
theorem ae_eq_zero_of_integral_exp_inner_mul_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable h)
    (hI : ∀ ξ : EuclideanSpace ℝ (Fin d), Integrable fun y => Real.exp (inner ℝ ξ y) * h y)
    (h0 : ∀ ξ : EuclideanSpace ℝ (Fin d), ∫ y, Real.exp (inner ℝ ξ y) * h y = 0) :
    h =ᵐ[volume] 0 := by
  set p : EuclideanSpace ℝ (Fin d) → ℝ := fun y => max (h y) 0 with hp
  set n : EuclideanSpace ℝ (Fin d) → ℝ := fun y => max (-h y) 0 with hn
  have hpm : Measurable p := hm.max measurable_const
  have hnm : Measurable n := hm.neg.max measurable_const
  have hp0 : ∀ y, 0 ≤ p y := fun y => le_max_right _ _
  have hn0 : ∀ y, 0 ≤ n y := fun y => le_max_right _ _
  have hpI : ∀ ξ : EuclideanSpace ℝ (Fin d), Integrable fun y => Real.exp (inner ℝ ξ y) * p y :=
    fun ξ => ((hI ξ).pos_part).congr (ae_of_all _ fun y => by
      simp [hp, mul_max_of_nonneg _ _ (Real.exp_pos _).le])
  have hnI : ∀ ξ : EuclideanSpace ℝ (Fin d), Integrable fun y => Real.exp (inner ℝ ξ y) * n y :=
    fun ξ => ((hI ξ).neg_part).congr (ae_of_all _ fun y => by
      simp [hn, mul_max_of_nonneg _ _ (Real.exp_pos _).le])
  have hpn : ∀ ξ : EuclideanSpace ℝ (Fin d), ∫ y, Real.exp (inner ℝ ξ y) * p y =
      ∫ y, Real.exp (inner ℝ ξ y) * n y := fun ξ => by
    have : ∀ y, Real.exp (inner ℝ ξ y) * h y =
        Real.exp (inner ℝ ξ y) * p y - Real.exp (inner ℝ ξ y) * n y := fun y => by
      simp only [hp, hn]
      rcases le_total 0 (h y) with h1 | h1
      · simp [h1]
      · simp [h1]
    have h2 := h0 ξ
    simp_rw [this] at h2
    rw [integral_sub (hpI ξ) (hnI ξ)] at h2
    linarith
  set νp := volume.withDensity fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (p y)
  set νn := volume.withDensity fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (n y)
  have hfin : ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable q → (∀ y, 0 ≤ q y) →
      (∀ ξ : EuclideanSpace ℝ (Fin d), Integrable fun y => Real.exp (inner ℝ ξ y) * q y) →
      IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (q y)) := by
    intro q hq hq0 hqI
    have := (hqI 0).lintegral_lt_top
    refine ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; simpa using this⟩
  have := hfin hpm hp0 hpI
  have := hfin hnm hn0 hnI
  have hchar : νp = νn := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    set X : EuclideanSpace ℝ (Fin d) → ℝ := fun y => inner ℝ ξ y
    have hmgf : mgf X νp = mgf X νn := funext fun t => by
      rw [mgf_withDensity hpm hp0, mgf_withDensity hnm hn0, hpn]
    have hmass : νp = 0 ↔ νn = 0 := by
      have := congrFun hmgf 0
      rw [mgf_zero', mgf_zero'] at this
      rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero (μ := νn)]
      simp only [Measure.real] at this
      rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this]
    have hset : integrableExpSet X νp = Set.univ := Set.eq_univ_of_forall fun t =>
      integrable_exp_withDensity hpm hp0 hpI ξ t
    have h1 := eqOn_complexMGF_of_mgf' hmgf hmass
      (show Complex.I ∈ {z : ℂ | z.re ∈ interior (integrableExpSet X νp)} by simp [hset])
    simpa [charFun_apply, complexMGF, X, real_inner_comm, mul_comm] using h1
  have hae := (withDensity_eq_iff_of_sigmaFinite hpm.ennreal_ofReal.aemeasurable
    hnm.ennreal_ofReal.aemeasurable).1 hchar
  filter_upwards [hae] with y hy
  have hy' : p y = n y := (ENNReal.ofReal_eq_ofReal_iff (hp0 y) (hn0 y)).1 hy
  simp only [hp, hn] at hy'
  simp only [Pi.zero_apply]
  rcases le_total 0 (h y) with h1 | h1
  · simp [h1] at hy'
    linarith
  · simp [h1] at hy'
    linarith

end MatrixChaos
