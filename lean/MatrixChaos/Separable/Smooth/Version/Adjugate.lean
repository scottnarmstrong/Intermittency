module

public import MatrixChaos.Separable.Smooth.Version.MomentBounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Spatial moments of the adjugate

Each entry is a signed sum of products of entries of a matrix with one row
replaced by a coordinate vector. A bounded deterministic scalar prefactor
preserves the derivative moment estimates.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {T : Set I}

/-- Entrywise smoothness, joint measurability and derivative moments of a scaled adjugate. -/
theorem spatial_moments_scaled_adjugate
    {E : I → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hEm : ∀ t, Measurable (Function.uncurry (E t)))
    (hEs : ∀ t w i j, ContDiff ℝ ∞ fun y => E t w y i j)
    (hE : ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∀ i j, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => E t w y i j) x‖) (ENNReal.ofReal q) P ≤ C)
    (a : I → ℝ) {B : ℝ≥0∞} (hB : B < ⊤) (ha : ∀ t ∈ T, ‖a t‖ₑ ≤ B) (i j : Fin d) :
    (∀ t, Measurable (Function.uncurry fun w x => a t * (E t w x).adjugate i j)) ∧
    (∀ t w, ContDiff ℝ ∞ fun x => a t * (E t w x).adjugate i j) ∧
    ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => a t * (E t w y).adjugate i j) x‖)
        (ENNReal.ofReal q) P ≤ C := by
  classical
  let f (σ : Equiv.Perm (Fin d)) (k : Option (Fin d)) (t : I) (w : Ω) (x : Space d) : ℝ :=
    match k with
    | none => a t * ((Equiv.Perm.sign σ : ℤ) : ℝ)
    | some k => if σ k = j then (Pi.single i 1 : Fin d → ℝ) k else E t w x (σ k) k
  have he (t : I) (w : Ω) (x : Space d) :
      a t * (E t w x).adjugate i j = ∑ σ, ∏ k, f σ k t w x := by
    rw [Matrix.adjugate_apply, Matrix.det_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Fintype.prod_option, ← mul_assoc]
      simp only [f, Matrix.updateRow_apply]
  have hm (σ) (k) (t) : Measurable (Function.uncurry (f σ k t)) := by
    cases k with
    | none => exact measurable_const
    | some k =>
      by_cases hk : σ k = j
      · simp only [f, ite_eq_left hk]
        exact measurable_const
      · simp only [f, ite_eq_right hk]
        exact (measurable_pi_apply k).comp ((measurable_pi_apply (σ k)).comp (hEm t))
  have hs (σ) (k) (t) (w : Ω) : ContDiff ℝ ∞ (f σ k t w) := by
    cases k with
    | none => exact contDiff_const
    | some k =>
      by_cases hk : σ k = j
      · simp only [f, ite_eq_left hk]
        exact contDiff_const
      · simpa only [f, ite_eq_right hk] using hEs t w (σ k) k
  have hb (σ) (k : Option (Fin d)) (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
        eLpNorm (fun w => ‖iteratedFDeriv ℝ n (f σ k t w) x‖) (ENNReal.ofReal q) P ≤ C := by
    cases k with
    | none =>
      refine eLpNorm_iteratedFDeriv_spatial_const (P := P)
        (fun t => a t * ((Equiv.Perm.sign σ : ℤ) : ℝ)) hB (fun t ht => ?_) n q hq
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Equiv.Perm.sign_abs σ
      have hsignE : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ₑ = 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs, hsign, ENNReal.ofReal_one]
      rw [enorm_mul, hsignE, mul_one]
      exact ha t ht
    | some k =>
      by_cases hk : σ k = j
      · simp only [f, ite_eq_left hk]
        exact eLpNorm_iteratedFDeriv_spatial_const (P := P) (fun _ => (Pi.single i 1 : Fin d → ℝ) k)
          (B := ‖(Pi.single i 1 : Fin d → ℝ) k‖ₑ) ENNReal.coe_lt_top (fun _ _ => le_rfl) n q hq
      · simpa only [f, ite_eq_right hk] using hE n q hq (σ k) k
  have hpm (σ) (t) : Measurable (Function.uncurry fun w x => ∏ k, f σ k t w x) :=
    Finset.measurable_prod _ fun k _ => hm σ k t
  have hps (σ) (t) (w : Ω) : ContDiff ℝ ∞ fun x => ∏ k, f σ k t w x :=
    contDiff_prod fun k _ => hs σ k t w
  simp_rw [he]
  refine ⟨fun t => Finset.measurable_sum _ fun σ _ => hpm σ t,
    fun t w => ContDiff.sum fun σ _ => hps σ t w, fun n q hq => ?_⟩
  exact eLpNorm_iteratedFDeriv_spatial_sum (T := T) Finset.univ
    (fun σ _ => hpm σ) (fun σ _ => hps σ) n q hq (fun σ _ =>
      eLpNorm_iteratedFDeriv_spatial_prod Finset.univ
        (fun k _ => hm σ k) (fun k _ => hs σ k) (fun k _ => hb σ k) n q hq)

end MatrixChaos.Smooth
