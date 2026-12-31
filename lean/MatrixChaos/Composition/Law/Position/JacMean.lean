module

public import MatrixChaos.Composition.Law.Position.Jac
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.Driver.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The Jacobian of the Euler scheme has mean `Id`

If the Jacobian of an increment of the driver is centred at every point, then each factor
`1 + b DΔV_k (X_k)` of the Jacobian product has conditional mean `Id` given the past (freezing),
so the product has mean `Id`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {r Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}
  {τ : ℕ → ℝ≥0} {y : EuclideanSpace ℝ (Fin d)}

/-- Freezing the entries of the Jacobian of one increment at the adapted position. -/
private theorem integral_mul_jacEntry_eulerPos (h : IsFlowDriver P 𝓕 r Λ V)
    (hmean : ∀ u u' z, r ≤ u → u ≤ u' → u' ≤ Λ → ∀ i c,
      ∫ ω, jacEntry i c (fderiv ℝ (fun y => V u' ω y - V u ω y) z) ∂P = 0)
    (hτ : Monotone τ) (hr : r ≤ τ 0) (hΛ : ∀ k, τ k ≤ Λ) (k : ℕ) (i c : Fin d) {H : Ω → ℝ}
    (hH : Measurable[𝓕 (τ k)] H) (hHi : Integrable H P) :
    Integrable (fun ω => H ω * jacEntry i c (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
      (eulerPos V b τ y ω k))) P ∧
    ∫ ω, H ω * jacEntry i c (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
      (eulerPos V b τ y ω k)) ∂P = 0 := by
  have hk : r ≤ τ k := hr.trans (hτ (Nat.zero_le k))
  have hk' : τ k ≤ τ (k + 1) := hτ (Nat.le_succ k)
  set A : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun ω z => fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) z with hA
  have hsm (ω : Ω) : ContDiff ℝ 1 fun y => V (τ (k + 1)) ω y - V (τ k) ω y :=
    ((h.smooth _ ω).sub (h.smooth _ ω)).of_le (by norm_num)
  have hAc (ω : Ω) : Continuous (A ω) := (hsm ω).continuous_fderiv one_ne_zero
  have hΔm (z : EuclideanSpace ℝ (Fin d)) :
      Measurable fun ω => V (τ (k + 1)) ω z - V (τ k) ω z :=
    (h.measurable _ z).sub (h.measurable _ z)
  have hAm (z : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => A ω z :=
    (measurable_fderiv_comp (f := fun ω z => V (τ (k + 1)) ω z - V (τ k) ω z) hsm
      (fun z => (hΔm z).stronglyMeasurable) measurable_const).measurable
  have hind : Indep (⨆ z, MeasurableSpace.comap (fun ω => A ω z) inferInstance) (𝓕 (τ k)) P := by
    refine indep_of_indep_of_le_left (h.indep (τ k) (τ (k + 1)) hk hk' (hΛ _)) (iSup_le fun z => ?_)
    let mA : MeasurableSpace Ω := ⨆ x, MeasurableSpace.comap
      (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance
    have hmA : Measurable[mA] fun ω => A ω z :=
      (measurable_fderiv_comp (m := mA) (f := fun ω z => V (τ (k + 1)) ω z - V (τ k) ω z) hsm
        (fun y => ((comap_measurable _).mono (le_iSup (fun x => MeasurableSpace.comap
          (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance) y) le_rfl).stronglyMeasurable)
        measurable_const).measurable
    exact hmA.comap_le
  -- the first moment of the Jacobian of the increment is bounded uniformly in the point
  obtain ⟨C, hC⟩ := h.moment 1
  have hmom (z : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => ‖A ω z‖) P ∧
      ∫ ω, ‖A ω z‖ ∂P ≤ C * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ (((1 : ℕ) : ℝ) / 2) := by
    have e (ω : Ω) : ‖iteratedFDeriv ℝ 1 (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) z‖ ^ 1 =
        ‖A ω z‖ := by
      have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0)
        (f := fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (x := z)
      rw [norm_iteratedFDeriv_zero] at e1
      rw [pow_one]
      exact e1.symm
    simpa only [e] using hC 1 (by norm_num) _ _ z hk hk' (hΛ _)
  set K : ℝ := ‖jacEntry i c‖ * (C * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) with hK
  have hbound (z : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, ‖jacEntry i c (A ω z)‖ₑ ∂P ≤ ENNReal.ofReal K := by
    calc ∫⁻ ω, ‖jacEntry i c (A ω z)‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (‖jacEntry i c‖ * ‖A ω z‖) ∂P :=
          lintegral_mono fun ω => by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((jacEntry i c).le_opNorm _)
      _ = ENNReal.ofReal (∫ ω, ‖jacEntry i c‖ * ‖A ω z‖ ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal ((hmom z).1.const_mul _)
            (.of_forall fun ω => by positivity)).symm
      _ ≤ ENNReal.ofReal K := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmom z).2 (ContinuousLinearMap.opNorm_nonneg _))
  have hY := measurable_eulerPos (b := b) (y := y) h hτ hr hΛ k
  have hYa : Measurable fun ω => eulerPos V b τ y ω k := hY.mono (h.le _) le_rfl
  have hmeas : Measurable fun ω => jacEntry i c (A ω (eulerPos V b τ y ω k)) :=
    (jacEntry i c).continuous.measurable.comp
      (measurable_fderiv_comp (f := fun ω z => V (τ (k + 1)) ω z - V (τ k) ω z) hsm
        (fun z => (hΔm z).stronglyMeasurable) hYa).measurable
  have hHm : Measurable H := hH.mono (h.le _) le_rfl
  have hint : Integrable (fun ω => H ω * jacEntry i c (A ω (eulerPos V b τ y ω k))) P := by
    refine ⟨(hHm.mul hmeas).aestronglyMeasurable, ?_⟩
    have key := lintegral_mul_comp_randomPoint (P := P) (𝒢 := 𝓕 (τ k)) (h.le _) hAc hAm hind
      hY (H := fun ω => ‖H ω‖ₑ) (continuous_enorm.measurable.comp hH) (h := fun _ g => ‖jacEntry i c g‖ₑ)
      (continuous_enorm.comp ((jacEntry i c).continuous.comp continuous_snd))
    simp only [HasFiniteIntegral, enorm_mul]
    rw [key]
    calc ∫⁻ ω, ‖H ω‖ₑ * ∫⁻ ω', ‖jacEntry i c (A ω' (eulerPos V b τ y ω k))‖ₑ ∂P ∂P
        ≤ ∫⁻ ω, ‖H ω‖ₑ * ENNReal.ofReal K ∂P :=
          lintegral_mono fun ω => mul_le_mul_right (hbound _) _
      _ = (∫⁻ ω, ‖H ω‖ₑ ∂P) * ENNReal.ofReal K := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hHi.2 ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have key := integral_mul_comp_randomPoint (P := P) (𝒢 := 𝓕 (τ k)) (h.le _) hAc hAm hind hY hH
    (h := fun _ g => jacEntry i c g) ((jacEntry i c).continuous.comp continuous_snd) hint
  rw [key]
  have h0 (ω : Ω) : ∫ ω', jacEntry i c (A ω' (eulerPos V b τ y ω k)) ∂P = 0 :=
    hmean _ _ _ hk hk' (hΛ _) i c
  simp only [h0, mul_zero, integral_zero]

/-- The Jacobian of the Euler scheme at a fixed point has mean `Id`, entrywise. -/
theorem IsFlowDriver.integral_jacEntry_eulerJac (h : IsFlowDriver P 𝓕 r Λ V)
    (hmean : ∀ u u' z, r ≤ u → u ≤ u' → u' ≤ Λ → ∀ i c,
      ∫ ω, jacEntry i c (fderiv ℝ (fun y => V u' ω y - V u ω y) z) ∂P = 0)
    (hτ : Monotone τ) (hr : r ≤ τ 0) (hΛ : ∀ k, τ k ≤ Λ) (k : ℕ) (i j : Fin d) :
    Integrable (fun ω => jacEntry i j (eulerJac V b τ y ω k)) P ∧
      ∫ ω, jacEntry i j (eulerJac V b τ y ω k) ∂P = if i = j then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [eulerJac, jacEntry]
  | succ k ih =>
    have hD (c j : Fin d) : Measurable[𝓕 (τ k)] fun ω => jacEntry c j (eulerJac V b τ y ω k) :=
      ((jacEntry c j).continuous.comp_stronglyMeasurable
        (measurable_eulerJac (b := b) (y := y) h hτ hr hΛ k)).measurable
    have hf (c : Fin d) := integral_mul_jacEntry_eulerPos (b := b) (y := y) h hmean hτ hr hΛ k i c
      (hD c j) (ih c j).1
    have e (ω : Ω) : jacEntry i j (eulerJac V b τ y ω (k + 1)) = jacEntry i j (eulerJac V b τ y ω k)
        + b (τ k) (τ (k + 1)) * ∑ c, jacEntry c j (eulerJac V b τ y ω k) * jacEntry i c
          (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (eulerPos V b τ y ω k)) := by
      rw [eulerJac, jacEntry_mul]
      simp only [map_add, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp [jacEntry]
      · exact Finset.sum_congr rfl fun c _ => by ring
    simp only [e]
    have hI : Integrable (fun ω => ∑ c, jacEntry c j (eulerJac V b τ y ω k) * jacEntry i c
        (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (eulerPos V b τ y ω k))) P :=
      integrable_finsetSum _ fun c _ => (hf c).1
    refine ⟨(ih i j).1.add (hI.const_mul _), ?_⟩
    rw [integral_add (ih i j).1 (hI.const_mul _), integral_const_mul,
      integral_finsetSum _ fun c _ => (hf c).1]
    simp [(ih i j).2, fun c => (hf c).2]

end MatrixChaos
