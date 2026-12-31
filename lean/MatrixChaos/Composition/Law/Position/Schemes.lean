module

public import MatrixChaos.Composition.Law.Position.Chain
public import MatrixChaos.Composition.Law.Position.Noise
public import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Instance.Covariance

/-! # Exact laws of the forward and backward Euler compositions

For `Q(0) = σ₀² Id` the dyadic compositions `compEulerFlow` and `compEulerBack` have, at a fixed
point `x`, the displacement `𝒩(0, ½ γ σ₀² (e^{-2s} - e^{-2t}) Id)`
(`sections/07-pf-composition.tex:3`, with freezing in place of the Itô isometry).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The forward scheme. -/
theorem IsCompNoise.hasLaw_compEulerFlow_sub (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => compEulerFlow W (fun _ => γ) s t N ω x - x)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z) P := by
  have hσ := h0.2.le
  have hmono {u u' : ℝ≥0} (huu' : u ≤ u') :
      Real.exp (-2 * u') ≤ Real.exp (-2 * u) :=
    Real.exp_le_exp.2 (by linarith [(NNReal.coe_le_coe.2 huu' : (u : ℝ) ≤ u')])
  have key := (hW.isFlowDriver_forward hd hQ s t).hasLaw_flowEuler_gridOn_sub
    (β := Real.sqrt γ) (F := fun u : ℝ≥0 => -(compSigma0Sq Q * Real.exp (-2 * u) / 2))
    (fun u _ u' _ huu' => by
      have := hmono huu'
      show -(compSigma0Sq Q * Real.exp (-2 * u) / 2) ≤ -(compSigma0Sq Q * Real.exp (-2 * u') / 2)
      nlinarith)
    (fun u u' z _ huu' _ => by
      have hlaw := hasLaw_neg_stdGaussian_map (hW.hasLaw_increment hQ h0 huu' z)
      have e1 : (fun ω => -W u' ω z - -W u ω z) = fun ω => -(W u' ω z - W u ω z) := by
        funext ω
        abel
      have e2 : -(compSigma0Sq Q * Real.exp (-2 * u') / 2) - -(compSigma0Sq Q * Real.exp (-2 * u) / 2)
          = compSigma0Sq Q * ((Real.exp (-2 * u) - Real.exp (-2 * u')) / 2) := by ring
      show HasLaw (fun ω => -W u' ω z - -W u ω z) ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        fun w => Real.sqrt (-(compSigma0Sq Q * Real.exp (-2 * u') / 2) -
          -(compSigma0Sq Q * Real.exp (-2 * u) / 2)) • w) P
      rw [e1, e2]
      exact hlaw)
    le_rfl hst le_rfl hN x
  rw [compEulerFlow_eq_flowEuler _ _ _ _ _ hN]
  have ev : 1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t)) =
      Real.sqrt γ ^ 2 * (-(compSigma0Sq Q * Real.exp (-2 * t) / 2) -
        -(compSigma0Sq Q * Real.exp (-2 * s) / 2)) := by
    rw [Real.sq_sqrt hγ]
    ring
  rw [ev]
  exact key

/-- The backward scheme. -/
theorem IsCompNoise.hasLaw_compEulerBack_sub (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => compEulerBack W (fun _ => γ) s t N ω x - x)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z) P := by
  have hmono {u u' : ℝ≥0} (huu' : u ≤ u') :
      Real.exp (-2 * u') ≤ Real.exp (-2 * u) :=
    Real.exp_le_exp.2 (by linarith [(NNReal.coe_le_coe.2 huu' : (u : ℝ) ≤ u')])
  have key := (hW.isFlowDriver_rev hd hQ t).hasLaw_flowEuler_gridOn_sub
    (β := Real.sqrt γ) (a := 0) (c := t - s)
    (F := fun v : ℝ≥0 => compSigma0Sq Q * Real.exp (-2 * ((t - v : ℝ≥0) : ℝ)) / 2)
    (fun v _ v' _ hvv' => by
      have := hmono (tsub_le_tsub_left hvv' t)
      show compSigma0Sq Q * Real.exp (-2 * ((t - v : ℝ≥0) : ℝ)) / 2 ≤
        compSigma0Sq Q * Real.exp (-2 * ((t - v' : ℝ≥0) : ℝ)) / 2
      nlinarith [h0.2])
    (fun v v' z _ hvv' _ => by
      have hlaw := hW.hasLaw_increment hQ h0 (tsub_le_tsub_left hvv' t) z
      have e1 : (fun ω => revNoise W t v' ω z - revNoise W t v ω z) =
          fun ω => W (t - v) ω z - W (t - v') ω z := by
        funext ω
        simp only [revNoise]
        abel
      have e2 : compSigma0Sq Q * Real.exp (-2 * ((t - v' : ℝ≥0) : ℝ)) / 2 -
          compSigma0Sq Q * Real.exp (-2 * ((t - v : ℝ≥0) : ℝ)) / 2 = compSigma0Sq Q *
            ((Real.exp (-2 * ((t - v' : ℝ≥0) : ℝ)) - Real.exp (-2 * ((t - v : ℝ≥0) : ℝ))) / 2) := by
        ring
      show HasLaw (fun ω => revNoise W t v' ω z - revNoise W t v ω z)
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun w => Real.sqrt
          (compSigma0Sq Q * Real.exp (-2 * ((t - v' : ℝ≥0) : ℝ)) / 2 -
            compSigma0Sq Q * Real.exp (-2 * ((t - v : ℝ≥0) : ℝ)) / 2) • w) P
      rw [e1, e2]
      exact hlaw)
    le_rfl bot_le tsub_le_self hN x
  rw [compEulerBack_eq_flowEuler _ _ hst _ hN]
  have ev : 1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t)) =
      Real.sqrt γ ^ 2 * (compSigma0Sq Q * Real.exp (-2 * ((t - (t - s) : ℝ≥0) : ℝ)) / 2 -
        compSigma0Sq Q * Real.exp (-2 * ((t - 0 : ℝ≥0) : ℝ)) / 2) := by
    rw [Real.sq_sqrt hγ, tsub_tsub_cancel_of_le hst, tsub_zero]
    ring
  rw [ev]
  exact key

end MatrixChaos
