module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Separable.Smooth.Version.Spatial
import MatrixChaos.Separable.Smooth.Version.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proof of `MatrixChaos.exists_smooth_version_sepChaos`.

The block Euler limits identify all spatial derivatives. The deterministic
determinant gives inverse moments through the adjugate, and the paths are
redefined to be the identity on the exceptional event at each time.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The smooth version and the forward and inverse moments in Proposition 4.3(i). -/
theorem exists_smooth_version_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsJointVersion hX β E' ∧
      (∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) fun x => E' t ω x i j) ∧
      (∀ t ω x, (E' t ω x).det ≠ 0) ∧
      ∀ (k : ℕ) (q : ℝ), 1 ≤ q → ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x i j,
        Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => E' t ω y i j) x‖ ^ q) P ∧
        Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => (E' t ω y)⁻¹ i j) x‖ ^ q) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ k (fun y => E' t ω y i j) x‖ ^ q ∂P +
          ∫ ω, ‖iteratedFDeriv ℝ k (fun y => (E' t ω y)⁻¹ i j) x‖ ^ q ∂P ≤ C := by
  classical
  obtain ⟨E, hE, hEs, hEd, hEb⟩ := Smooth.exists_sepChaos_spatialSmooth hd hS hΩ hne hk₀ hX β
  let c : ℝ := d * β ^ 2 * tensorH σS2 σΩ2 / 2
  let D (t : ℝ≥0) : ℝ := Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)
  let a (t : ℝ≥0) := (D t)⁻¹
  let bad (t : ℝ≥0) := toMeasurable P {w | ¬ ∀ x, (E t w x).det = D t}
  have hbad (t : ℝ≥0) : MeasurableSet (bad t) := measurableSet_toMeasurable _ _
  have hab (t : ℝ≥0) : ∀ᵐ w ∂P, w ∉ bad t := by
    have hzero : P (bad t) = 0 := (measure_toMeasurable _).trans (ae_iff.mp (hEd t))
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
  have hdet (t : ℝ≥0) (w : Ω) (hw : w ∉ bad t) (x : EuclideanSpace ℝ (Fin d)) :
      (E t w x).det = D t := by
    have he : ∀ y, (E t w y).det = D t :=
      not_not.mp fun hb => hw (subset_toMeasurable _ _ hb)
    exact he x
  let E' (t : ℝ≥0) (w : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    if w ∈ bad t then (1 : Matrix (Fin d) (Fin d) ℝ) else E t w x
  have hE'a (t : ℝ≥0) : (E' t) =ᵐ[P] E t :=
    (hab t).mono fun w hw => funext fun x => by simp only [E', ite_eq_right hw]
  refine ⟨E', ⟨fun t => Measurable.ite ((hbad t).preimage measurable_fst) measurable_const (hE.1 t),
    fun t x => by
      filter_upwards [hE'a t, hE.2 t x] with w hw he
      exact (congrFun hw x).trans he⟩, ?_, ?_, ?_⟩
  · intro t w i j
    by_cases hw : w ∈ bad t
    · simp only [E', ite_eq_left hw]
      exact contDiff_const
    · simpa only [E', ite_eq_right hw] using hEs t w i j
  · intro t w x
    by_cases hw : w ∈ bad t
    · simp [E', hw]
    · rw [show E' t w x = E t w x from ite_eq_right hw, hdet t w hw x]
      exact Real.exp_ne_zero _
  · intro n q hq T
    let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|c| * T))
    have ha (t : ℝ≥0) (ht : t ∈ Set.Iic T) : ‖a t‖ₑ ≤ B := by
      have he : a t = Real.exp (c * t) := by
        dsimp only [a, D, c]
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [he, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact (mul_le_mul_of_nonneg_right (le_abs_self c) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg c))
    have hInv (i j : Fin d) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ≤ T, ∀ x,
        eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => a t * (E t w y).adjugate i j) x‖)
          (ENNReal.ofReal q) P ≤ C :=
      (Smooth.spatial_moments_scaled_adjugate (T := Set.Iic T)
        hE.1 hEs (fun k r hr => hEb k r hr T) a ENNReal.ofReal_lt_top ha i j).2.2 n q hq
    choose C₁ hC₁ h₁ using fun p : Fin d × Fin d => hEb n q hq T p.1 p.2
    choose C₂ hC₂ h₂ using fun p : Fin d × Fin d => hInv p.1 p.2
    refine ⟨∑ p : Fin d × Fin d, ((C₁ p).toReal ^ q + (C₂ p).toReal ^ q), fun t ht x i j => ?_⟩
    have hf := Smooth.spatial_rpow_integrable_integral_le (by linarith : 0 < q)
      (hC₁ (i, j)) (h₁ (i, j) t ht x)
    have hi := Smooth.spatial_rpow_integrable_integral_le (by linarith : 0 < q)
      (hC₂ (i, j)) (h₂ (i, j) t ht x)
    have hfa : (fun w => ‖iteratedFDeriv ℝ n (fun y => E' t w y i j) x‖ ^ q) =ᵐ[P]
        fun w => ‖‖iteratedFDeriv ℝ n (fun y => E t w y i j) x‖‖ ^ q := by
      filter_upwards [hE'a t] with w hw
      rw [hw, Real.norm_of_nonneg (norm_nonneg _)]
    have hia : (fun w => ‖iteratedFDeriv ℝ n (fun y => (E' t w y)⁻¹ i j) x‖ ^ q) =ᵐ[P]
        fun w => ‖‖iteratedFDeriv ℝ n (fun y => a t * (E t w y).adjugate i j) x‖‖ ^ q := by
      filter_upwards [hab t, hE'a t] with w hw he
      have hinv (y : EuclideanSpace ℝ (Fin d)) : (E' t w y)⁻¹ i j = a t * (E t w y).adjugate i j := by
        rw [he, Matrix.inv_def, hdet t w hw y, Ring.inverse_eq_inv]
        rfl
      rw [funext hinv, Real.norm_of_nonneg (norm_nonneg _)]
    refine ⟨hf.1.congr hfa.symm, hi.1.congr hia.symm, ?_⟩
    rw [integral_congr_ae hfa, integral_congr_ae hia]
    exact (add_le_add hf.2 hi.2).trans (Finset.single_le_sum
      (f := fun p : Fin d × Fin d => (C₁ p).toReal ^ q + (C₂ p).toReal ^ q)
      (fun p _ => by positivity) (Finset.mem_univ (i, j)))

end MatrixChaos.Provider
