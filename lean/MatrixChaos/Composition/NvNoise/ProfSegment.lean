module

public import MatrixChaos.Composition.NvNoise.Profile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Composition.NvNoise.Smooth

/-!
# Segment identity for the profiles

# Inner products of the zero-order profiles

For a field with covariance `E[X_i(x) X_k(y)] = Q(x - y)_{ik}`, the profiles of order `0` have
`⟪prof_i(u, x), prof_k(u', y)⟫ = ∫_0^{u ∧ u'} e^{-2r} Q(e^r (x - y))_{ik} dr`.
-/

public section

namespace MatrixChaos.NvNoise

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {Ω : Type*} {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ}

theorem profWeight_succ (n : ℕ) (u : ℝ≥0) (r : ℝ) :
    profWeight (n + 1) u r = Real.exp r * profWeight n u r := by
  unfold profWeight
  by_cases h : r ∈ Ico (0 : ℝ) u
  · rw [indicator_of_mem h, indicator_of_mem h, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem prof_segment (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω) (a : Idx d) (u : ℝ≥0)
    (y w : EuclideanSpace ℝ (Fin d)) (z : ℝ × Ω) :
    prof X a u (y + w) z - prof X a u y z =
      ∫ t in (0 : ℝ)..1, ∑ j, w j * prof X (Idx.next j a) u (y + t • w) z := by
  obtain ⟨r, ω⟩ := z
  have hseg := jet_segment hs a ω (Real.exp r • y) (Real.exp r • w)
  have hn (j : Fin d) : (Idx.next j a).1 = a.1 + 1 := rfl
  simp only [prof, hn, profWeight_succ]
  rw [smul_add, ← mul_sub, hseg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_add, smul_comm t (Real.exp r) w, PiLp.smul_apply, smul_eq_mul]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem profL2_segment
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) (u : ℝ≥0)
    (x v : EuclideanSpace ℝ (Fin d)) :
    profL2 hg hm hs hJm a u (x + v) - profL2 hg hm hs hJm a u x =
      ∫ t in (0 : ℝ)..1, ∑ j, v j • profL2 hg hm hs hJm (Idx.next j a) u (x + t • v) := by
  refine lp_segment (μ := (expMeasure 1).prod P) (fun y z => prof X a u y z)
    (fun j y z => prof X (Idx.next j a) u y z) (fun j => measurable_prof_uncurry hs hJm _ u)
    (fun y => memLp_prof hg hm hs hJm a u y) (fun j y => memLp_prof hg hm hs hJm _ u y)
    (fun j => ?_) (fun y w z => prof_segment hs a u y w z) x v
  have hG := continuous_of_holder (G := fun u y => profL2 hg hm hs hJm (Idx.next j a) u y)
    (fun Λ => profL2_holder hg hm hs hJm _ Λ)
  exact hG.comp (Continuous.prodMk_right u)

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ}

/-- The index of the zero-order jet of the `i`-th component. -/
@[expose] def Idx.zero (i : Fin d) : Idx d := ⟨0, i, fun k => k.elim0⟩

theorem profWeight_zero_mul (u u' : ℝ≥0) (r : ℝ) :
    profWeight 0 u r * profWeight 0 u' r =
      (Ico (0 : ℝ) (min u u' : ℝ≥0)).indicator (fun r => Real.exp (-r)) r := by
  by_cases h : r ∈ Ico (0 : ℝ) (min u u' : ℝ≥0)
  · have h1 : r ∈ Ico (0 : ℝ) u := ⟨h.1, h.2.trans_le (by simp)⟩
    have h2 : r ∈ Ico (0 : ℝ) u' := ⟨h.1, h.2.trans_le (by simp)⟩
    simp only [profWeight, indicator_of_mem h, indicator_of_mem h1, indicator_of_mem h2,
      ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [indicator_of_notMem h]
    have : r ∉ Ico (0 : ℝ) u ∨ r ∉ Ico (0 : ℝ) u' := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact h ⟨hc.1.1, by simpa using And.intro hc.1.2 hc.2.2⟩
    rcases this with h1 | h1 <;> simp [profWeight, h1]

omit [MeasurableSpace Ω] in
theorem prof_zero_mul (i k : Fin d) (u u' : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (ω : Ω) : prof X (Idx.zero i) u x (r, ω) * prof X (Idx.zero k) u' y (r, ω) =
      (Ico (0 : ℝ) (min u u' : ℝ≥0)).indicator (fun r => Real.exp (-r) *
        (X i (Real.exp r • x) ω * X k (Real.exp r • y) ω)) r := by
  have hj (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) : jet X (Idx.zero j) ω z = X j z ω :=
    iteratedFDeriv_zero_apply _
  simp only [prof, hj]
  have := profWeight_zero_mul u u' r
  calc _ = (profWeight 0 u r * profWeight 0 u' r) *
        (X i (Real.exp r • x) ω * X k (Real.exp r • y) ω) := by
        change profWeight 0 u r * _ * (profWeight 0 u' r * _) = _
        ring
    _ = _ := by
        rw [this]
        by_cases h : r ∈ Ico (0 : ℝ) (min u u' : ℝ≥0) <;> simp [indicator]

theorem inner_profL2_zero
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ i k x y, ∫ ω, X i x ω * X k y ω ∂P = Q (x - y) i k)
    (i k : Fin d) (u u' : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪profL2 hg hm hs hJm (Idx.zero i) u x, profL2 hg hm hs hJm (Idx.zero k) u' y⟫_ℝ =
      ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k := by
  rw [profL2, profL2, inner_toLp_prod]
  have key (r : ℝ) : Real.exp (-r) * ∫ ω, prof X (Idx.zero i) u x (r, ω) *
      prof X (Idx.zero k) u' y (r, ω) ∂P =
      (Ico (0 : ℝ) (min u u' : ℝ≥0)).indicator
        (fun r => Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k) r := by
    simp only [prof_zero_mul]
    by_cases h : r ∈ Ico (0 : ℝ) (min u u' : ℝ≥0)
    · simp only [indicator_of_mem h]
      rw [integral_const_mul, hQ, ← smul_sub, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp only [indicator_of_notMem h, integral_zero, mul_zero]
  simp only [key]
  rw [setIntegral_indicator measurableSet_Ico, Ici_inter_Ico_of_le le_rfl,
    intervalIntegral.integral_of_le (by positivity)]
  exact integral_Ico_eq_integral_Ioc

end

end MatrixChaos.NvNoise
