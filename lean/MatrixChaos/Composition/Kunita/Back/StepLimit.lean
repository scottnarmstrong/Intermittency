module

public import MatrixChaos.Composition.Kunita.Back.Step
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
import MatrixChaos.Composition.Kunita.Strat.Fatou
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The step and the displacement of `Y` over a short interval

`Y_{u',u}(y)` is the `L²` limit of the backward Euler compositions of `[u', u]`
(`tendsto_compEulerBack`), so the bounds of `Back/Step.lean` pass to it by Fatou's lemma: for
`u' ≤ u ≤ t` and every `y`, `E ‖Y_{u',u}(y) - y - √g(u') (W_u(y) - W_{u'}(y))‖² ≤ C (δ + η²) δ` and
`E ‖Y_{u',u}(y) - y‖^{2m} ≤ K δ^m` (`sections/07-pf-composition.tex:3`; third clause of Proposition
3.3(ii)).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- The `q`-th moment of an `L^q` function as an extended integral. -/
theorem kunitaBack_lintegral_enorm_pow_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {q : ℕ}
    (hq : q ≠ 0) (hf : MemLp f q P) {c : ℝ} (h : ∫ ω, ‖f ω‖ ^ q ∂P ≤ c) :
    ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal c := by
  have e : ∀ ω, ‖f ω‖ₑ ^ q = ENNReal.ofReal (‖f ω‖ ^ q) := fun ω => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow hq)
    (ae_of_all _ fun ω => by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The one-step error of `Y`.** -/
theorem compFlow_exists_back_step_sq_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ {η : ℝ},
      (∀ a ∈ Set.Icc u' u, ∀ b ∈ Set.Icc u' u, |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖compInvFlow φ u' u ω y - y - Real.sqrt (g u') • (W u ω y - W u' ω y)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (C * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := compEulerBack_exists_step_sq_le hd hQ hW hg t
  refine ⟨C, hC0, fun {u' u} hu'u hut {η} hη y => ?_⟩
  refine lintegral_enorm_pow_le_of_tendsto_eLpNorm (q := 2)
    (F := fun n ω => compEulerBack W g u' u (2 ^ n) ω y - y -
      Real.sqrt (g u') • (W u ω y - W u' ω y))
    (G := fun ω => compInvFlow φ u' u ω y - y - Real.sqrt (g u') • (W u ω y - W u' ω y))
    (fun n => (hC hu'u hut hη (pow_pos two_pos n) y).1.aestronglyMeasurable) ?_
    (fun n => kunitaBack_lintegral_enorm_pow_le two_ne_zero (hC hu'u hut hη (pow_pos two_pos n) y).1
      (hC hu'u hut hη (pow_pos two_pos n) y).2)
  have hlim := (tendsto_compEulerBack hd hQ hW hg hφ hu'u y).1.2
  refine hlim.congr fun n => ?_
  congr 1
  funext ω
  simp only [Pi.sub_apply]
  abel

/-- **The displacement of `Y`.** -/
theorem compFlow_exists_back_lintegral_displacement_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖compInvFlow φ u' u ω y - y‖ₑ ^ (2 * m) ∂P ≤
        ENNReal.ofReal (K * ((u - u' : ℝ≥0) : ℝ) ^ m) := by
  obtain ⟨K, hK0, hK⟩ := compEulerBack_exists_disp_le hd hQ hW hg t hm
  refine ⟨K, hK0, fun {u' u} hu'u hut y => ?_⟩
  refine lintegral_enorm_pow_le_of_tendsto_eLpNorm (q := 2 * m)
    (F := fun n ω => compEulerBack W g u' u (2 ^ n) ω y - y)
    (G := fun ω => compInvFlow φ u' u ω y - y)
    (fun n => ?_) ?_
    (fun n => kunitaBack_lintegral_enorm_pow_le (by omega) (hK hu'u hut (pow_pos two_pos n) y).1
      (hK hu'u hut (pow_pos two_pos n) y).2)
  · exact ((hK hu'u hut (pow_pos two_pos n) y).1).aestronglyMeasurable
  · have hlim := (tendsto_compEulerBack hd hQ hW hg hφ hu'u y).1.2
    refine hlim.congr fun n => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply]
    abel

end MatrixChaos
