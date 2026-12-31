module

public import SpontaneousStochasticity.Bilinear.BoundarySample
import SpontaneousStochasticity.Bilinear.BoundaryTail
import SpontaneousStochasticity.Bilinear.SampleGradientProduct
import SpontaneousStochasticity.Bilinear.WeightedPairing
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The expected boundary pairing -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open CutoffRegularity Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

/-- Combine the good-depth estimate with the energy bound on the
exceptional event, as in sections/06-rate.tex:361–372. -/
theorem bilinear_boundary_majorant (d : ℕ) (hd : 2 ≤ d + 1) (cstar Creg : ℝ)
    (hcs : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant (d + 1) cstar Creg)
    {κ₁ : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence (d + 1))), ShellLaw (d + 1) γ cstar P →
            ∀ (ν : Ioi (0 : ℝ)), (ν : ℝ) ≤ 1 →
            let n := (M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec (d + 1)) R
            let H := Q \ openCube 0 (R - 18 * (3 : ℝ) ^ n)
            let hg := And.intro hγ (hsmall.trans hcap)
            let Z := fun (j : ShellSequence (d + 1)) (f : ScalarL2 Q) =>
              killedResolventOnSamples hg j 0 R ν.property lam.property.le f
            6 ≤ (M : ℤ) - n →
            ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) →
              MemLp g ∞ (volume.restrict Q) →
              ∀ χ : Vec (d + 1) → ℝ, Measurable χ → (∀ x ∈ H, 0 ≤ χ x ∧ χ x ≤ 1) →
                ∃ Y : ShellSequence (d + 1) → ℝ≥0∞, Measurable Y ∧
                  (∀ᵐ j ∂P.toMeasure, ENNReal.ofReal
                    |∫ x in H, χ x * ((ν : ℝ) * inner ℝ
                      (ZeroTraceSobolev.gradient (Z j f) x)
                      (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x))| ≤ Y j) ∧
                  (∫⁻ j, Y j ∂P.toMeasure) ≤
                    ENNReal.ofReal (C * (ν : ℝ) ^ (κ₁ / 8) * lpNorm f ∞ (volume.restrict Q) *
                      lpNorm g ∞ (volume.restrict Q)) := by
  have hCreg : 1 ≤ Creg := by obtain ⟨_, _, _, _, _, hCreg, _⟩ := hreg; exact hCreg
  obtain ⟨kC, C1, g0, hg0, hgcap, hgood⟩ := bilinear_boundary_sample d hd cstar Creg hcs hreg hκ₁
  refine ⟨g0, hg0, hgcap, ?_⟩
  intro γ hγ hsmall M lam
  obtain ⟨A, hA, ht⟩ := hgood γ hγ hsmall M lam
  let R := (3 : ℝ) ^ M
  let Q := openCube (0 : Vec (d + 1)) R
  let B := (volume Q).toReal / (4 * lam : ℝ)
  let T := Creg * Real.exp (Creg * (3 + Creg)) * Real.sqrt 3
  let C := A + B * T
  have hlam : 0 < (lam : ℝ) := lam.property
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨C, add_pos_of_pos_of_nonneg hA (mul_nonneg hB hT), ?_⟩
  intro P hP ν hν₁ n _ _ H hg Z hn f g hf hg' χ hχ hχH
  obtain ⟨hXm, hXt, haeg⟩ := ht P hP ν hν₁ hn
  let X := literalCutoffDepth hP ν C1 (1 - Creg * Real.sqrt γ) kC (M : ℤ) 0
  let E := {j : ShellSequence (d + 1) | (M : ℤ) - n - 3 < (X j : ℤ)}
  let F := lpNorm f ∞ (volume.restrict Q)
  let G := lpNorm g ∞ (volume.restrict Q)
  let a := A * (ν : ℝ) ^ (κ₁ / 8) * F * G
  let b := B * F * G
  let Y (j : ShellSequence (d + 1)) := ENNReal.ofReal a + E.indicator (fun _ => ENNReal.ofReal b) j
  have hE : MeasurableSet E :=
    hXm (MeasurableSet.of_discrete (s := {k : ℕ | (M : ℤ) - n - 3 < (k : ℤ)}))
  have hF : 0 ≤ F := lpNorm_nonneg
  have hG : 0 ≤ G := lpNorm_nonneg
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hB hF) hG
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg
    (mul_nonneg hA.le (Real.rpow_nonneg ν.property.le _)) hF) hG
  refine ⟨Y, (measurable_const (a := ENNReal.ofReal a)).add
    ((measurable_const (a := ENNReal.ofReal b)).indicator hE), ?_, ?_⟩
  · filter_upwards [haeg] with j hj
    by_cases h : j ∈ E
    · have hH : MeasurableSet H := (MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo).diff
        (MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo)
      have hdom := (bilinear_weighted_pairing_le hH sdiff_subset ν.property.le
        (ZeroTraceSobolev.gradient (Z j f))
        (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g)) hχ hχH).2
      have hbdom : _ ≤ b := hdom.trans
        (bilinear_sample_gradient_product_le hg j 0 (pow_pos (by norm_num) _) ν lam f g hf hg')
      change _ ≤ ENNReal.ofReal a + E.indicator (fun _ => ENNReal.ofReal b) j
      rw [indicator_of_mem h]
      exact (ENNReal.ofReal_le_ofReal hbdom).trans (le_add_left le_rfl)
    · have hjX : (X j : ℤ) ≤ (M : ℤ) - n - 3 := le_of_not_gt h
      change _ ≤ ENNReal.ofReal a + E.indicator (fun _ => ENNReal.ofReal b) j
      rw [indicator_of_notMem h, add_zero]
      exact ENNReal.ofReal_le_ofReal (hj hjX f g hf hg' χ hχ hχH)
  · have hEbound : P.toMeasure E ≤ ENNReal.ofReal (T * (ν : ℝ) ^ (κ₁ / 8)) :=
      bilinear_boundary_tail_le hCreg hκ₁ ν.property hν₁ M hXt hn
    dsimp only [Y]
    rw [lintegral_add_left measurable_const, lintegral_indicator_const hE, lintegral_const,
      measure_univ, mul_one]
    refine (add_le_add le_rfl (mul_le_mul_right hEbound _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha
      (mul_nonneg hb (mul_nonneg hT (Real.rpow_nonneg ν.property.le _)))]
    congr 1
    dsimp only [a, b, C]
    ring

end SpontaneousStochasticity.Bilinear
