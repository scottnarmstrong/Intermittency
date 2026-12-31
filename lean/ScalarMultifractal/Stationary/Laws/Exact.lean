module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import ScalarMultifractal.One.Pair.Coding
public import ScalarMultifractal.Stationary.Laws.Path
public import ScalarMultifractal.Stationary.State.Information
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ScalarMultifractal.Stationary.Laws.Dimension
import ScalarMultifractal.Stationary.Laws.Ergodic
import ScalarMultifractal.Stationary.State.Average

/-! # The dimension of the states of a stationary law (Section 10b.1, Step 5)

Source: `sections/10b-heights.tex:38-40`. Under a stationary law `Q` the averages of `H₃(w(X_j))`
converge to a function `ψ` of the initial state, which is constant along the chain and has the mean
`∫ H₃(w) dQ`. By Step (M), `-n⁻¹ log₃ p([α|n]) → ψ(p, g)` for `Q`-almost every state `(p, g)` and
`p`-almost every `α`. So the normalized measure `p ∘ φ⁻¹` of `Q`-almost every state is exact dimensional
of dimension `ψ`. -/

public section

open MeasureTheory Set PiNat ProbabilityTheory Filter Topology MatrixChaos

namespace ScalarMultifractal.Stationary

/-- **Exactness for cylinders.** -/
theorem exists_rate {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State A G)} [IsProbabilityMeasure Q]
    (hQ : (chainKernel θ hθ).Invariant Q) :
    ∃ ψ : State A G → ℝ, Measurable ψ ∧ (∃ B, ∀ x, |ψ x| ≤ B) ∧
      (∀ᵐ x ∂Q, ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), ∀ n, ψ (states θ x α n) = ψ x) ∧
      (∀ᵐ x ∂Q, ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * -Real.logb 3 ((x.1 : Measure (ℕ → A)).real (cylinder α n))) atTop (𝓝 (ψ x))) ∧
      ∫ x, ψ x ∂Q = ∫ x, digitEntropy x.1 ∂Q := by
  have hT := measurePreserving_pathStep hθ hQ
  have : IsProbabilityMeasure (pathLaw Q) := by unfold pathLaw; infer_instance
  have hH : Measurable fun y : State A G × (ℕ → A) ↦ digitEntropy y.1.1 :=
    continuous_digitEntropy.measurable.comp (measurable_fst.comp measurable_fst)
  have hH0 (p : AddressLaw A) : 0 ≤ digitEntropy p := neg_nonneg.2 <| Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (digitProb_nonneg _ _)
      (Real.logb_nonpos (by norm_num) (digitProb_nonneg _ _) (digitProb_le_one _ _))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_digitEntropy (A := A)).continuousOn
  obtain ⟨U, hU, hUB, hlim, hinv, hint⟩ := exists_birkhoff_limit hT hH (fun y ↦ hH0 _)
    fun y ↦ (le_abs_self _).trans (hB _ (mem_univ _))
  let ψ (x : State A G) : ℝ := ∫ β, U (x, β) ∂(x.1 : Measure (ℕ → A))
  have hψB (x : State A G) : |ψ x| ≤ B := by
    have h : ∀ᵐ β ∂(x.1 : Measure (ℕ → A)), ‖U (x, β)‖ ≤ B := .of_forall fun β ↦ hUB (x, β)
    refine (norm_integral_le_of_norm_le_const h).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hUψ : ∀ᵐ y ∂pathLaw Q, U y = ψ y.1 := ae_eq_integral_of_invariant hθ hQ hU hUB hinv
  refine ⟨ψ, measurable_integral_address hU, ⟨B, hψB⟩, ?_, ?_, ?_⟩
  · have h (n : ℕ) : ∀ᵐ y ∂pathLaw Q, ψ ((pathStep θ)^[n] y).1 = ψ y.1 := by
      induction n with
      | zero => exact .of_forall fun y ↦ rfl
      | succ n ih =>
        have h1 := (hT.iterate n).quasiMeasurePreserving.ae
          (hinv.and (hUψ.and (hT.quasiMeasurePreserving.ae hUψ)))
        filter_upwards [ih, h1] with y h2 ⟨h3, h4, h5⟩
        rw [Function.iterate_succ_apply', ← h5, h3, h4, h2]
    filter_upwards [ae_ae_of_ae_pathLaw (ae_all_iff.2 h)] with x hx
    filter_upwards [hx] with α hα n
    simpa only [iterate_pathStep] using hα n
  · filter_upwards [ae_ae_of_ae_pathLaw (hlim.and hUψ)] with x hx
    filter_upwards [hx, ae_tendsto_information x.1] with α ⟨h1, h2⟩ h3
    have h4 := h3.add h1
    rw [h2, zero_add] at h4
    refine h4.congr fun n ↦ ?_
    have h5 : birkhoffSum (pathStep θ) (fun y : State A G × (ℕ → A) ↦ digitEntropy y.1.1) n (x, α) =
        ∑ j ∈ Finset.range n, digitEntropy (condLaw x.1 α j) := by
      simp only [birkhoffSum, iterate_pathStep, states_fst]
    rw [h5]
    ring
  · have hi {f : State A G × (ℕ → A) → ℝ} (hf : Measurable f) (hfB : ∀ y, |f y| ≤ B) :
        Integrable f (pathLaw Q) := .of_bound hf.aestronglyMeasurable B (.of_forall hfB)
    have h1 := Measure.integral_compProd (hi hU hUB)
    have h2 := Measure.integral_compProd (hi hH fun y ↦ hB _ (mem_univ _))
    simp only [addressKernel_apply] at h1 h2
    rw [← h1, show ∫ y, U y ∂(Q.compProd (addressKernel A G)) = _ from hint]
    refine h2.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    simp

variable {d : ℕ} {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {θ : One.Pair.Digit d → G → G}

/-- **Exactness.** For a stationary law `Q` there is a function `ψ` of the state, constant along the
chain, such that the normalized measure of `Q`-almost every state is exact dimensional of dimension `ψ`, and
the mean dimension is the mean entropy. -/
theorem exists_dimension (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State (One.Pair.Digit d) G)}
    [IsProbabilityMeasure Q] (hQ : (chainKernel θ hθ).Invariant Q) :
    ∃ ψ : State (One.Pair.Digit d) G → ℝ, Measurable ψ ∧ Integrable ψ Q ∧
      (∀ᵐ x ∂Q, ∀ᵐ α ∂(x.1 : Measure (ℕ → One.Pair.Digit d)), ∀ n, ψ (states θ x α n) = ψ x) ∧
      (∀ᵐ x ∂Q, IsExactDimensional ((x.1 : Measure (ℕ → One.Pair.Digit d)).map One.Pair.point) (ψ x)) ∧
      ∫ x, ψ x ∂Q = ∫ x, digitEntropy x.1 ∂Q := by
  obtain ⟨ψ, hψ, ⟨B, hB⟩, h1, h2, h3⟩ := exists_rate hθ hQ
  exact ⟨ψ, hψ, .of_bound hψ.aestronglyMeasurable B (.of_forall hB), h1,
    h2.mono fun x hx ↦ isExactDimensional_map_point _ hx, h3⟩

end ScalarMultifractal.Stationary
