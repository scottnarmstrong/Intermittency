module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Depth.Measurable
import SpontaneousStochasticity.Depth.Covariance
import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable

/-! # The common local cutoff depth and its tail

Proposition 6.1, with one full-measure event for all finite cutoffs of the
fixed cube. Each depth is measured in its own lower-shell sigma algebra.
-/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization MeasureTheory Set CutoffRegularity Algsuperdiff.Frozen.Assumptions

/-- At fixed cube, viscosity and exponent, the common depth dominates every
local cutoff depth. Each local depth has the same tail and is translation
covariant at every sample. -/
theorem local_cutoff_regularity (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (j m : ℤ), j ≤ m → ∀ (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
          0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let Q := openCube y (3 ^ j)
          let N m := localCutoffDepth hP nu alpha Creg j m
          let X := literalCutoffDepth hP nu C1 alpha kC j y
          let E := {ω | ∀ l : ℤ, j ≤ l → N l y ω ≤ (X ω : ℕ∞)}
          @Measurable (ShellSequence d) ℕ∞ (Shell.lowerSigma m Q) _ (N m y) ∧
            MeasurableSet E ∧ P.toMeasure E = 1 ∧
            (∀ v ω, N m (y + v) ω = N m y (ShellField.translateSequence v ω)) ∧
            ∀ k : ℕ, P.toMeasure {ω | (k : ℕ∞) ≤ N m y ω} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma))) := by
  obtain ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, h⟩ :=
    localCutoffDepth_domination_tail d cstar hcs
  refine ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, ?_⟩
  intro gamma P hP hγ j m hjm y nu alpha hα hαβ Q N X E
  obtain ⟨hdom, htail⟩ := h hP hγ j y nu alpha hα hαβ
  have hC : 0 ≤ Creg := zero_le_one.trans hCreg
  have hα1 : alpha ≤ 1 := hαβ.trans (sub_le_self _ (mul_nonneg hC (Real.sqrt_nonneg _)))
  have hN (m : ℤ) : @Measurable (ShellSequence d) ℕ∞ (Shell.lowerSigma m Q) _ (N m y) :=
    measurable_localCutoffDepth hP nu hα hα1 hC j m y
  have hX : Measurable (fun ω => (X ω : ℕ∞)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℕ∞))).comp
      (measurable_literalCutoffDepth hP nu C1 alpha kC j y)
  have he : MeasurableSet E := by
    have hset : E = ⋂ m : Set.Ici j, {ω | N m.1 y ω ≤ (X ω : ℕ∞)} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Set.mem_Ici]
    rw [hset]
    have hle : MeasurableSet {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2} := (Set.to_countable _).measurableSet
    exact MeasurableSet.iInter fun l =>
      (((hN l.1).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl).prodMk hX) hle
  exact ⟨hN m, he, (mem_ae_iff_prob_eq_one he).mp hdom,
    localCutoffDepth_translate hP nu hα1 hC j m y, htail m hjm⟩

end SpontaneousStochasticity.Depth
