module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import SpontaneousStochasticity.Interfaces.Common
import all SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Depth.Measurable
import SpontaneousStochasticity.Depth.Covariance
import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable

/-! # Local cutoff regularity at a supplied constant

The witness for the regularity constant fixes the common cutoff depth
before the disorder, law, cube, viscosity and Hölder exponent are chosen.
-/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization MeasureTheory Set CutoffRegularity Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

/-- Global cutoff regularity supplies an admissible regularity constant. -/
theorem exists_admissible_cutoff_regularity_constant (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ Creg, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg := by
  obtain ⟨kC, C1, Creg, gamma0, h⟩ := cutoff_regularity d cstar hcs
  exact ⟨Creg, kC, C1, gamma0, h⟩

/-- At the supplied regularity constant, the single common cutoff depth dominates every local
depth on the fixed cube simultaneously. Its tail applies at each cutoff. -/
theorem localCutoffDepth_domination_tail_of_admissible (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hAdmissible : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (j : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
          0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          (∀ᵐ ω ∂P.toMeasure, ∀ m : ℤ, j ≤ m →
            localCutoffDepth hP nu alpha Creg j m y ω ≤
              (literalCutoffDepth hP nu C1 alpha kC j y ω : ℕ∞)) ∧
          ∀ m : ℤ, j ≤ m → ∀ k : ℕ,
            P.toMeasure {ω | (k : ℕ∞) ≤ localCutoffDepth hP nu alpha Creg j m y ω} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma))) := by
  obtain ⟨kC, C1, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, hreg⟩ :=
    hAdmissible
  refine ⟨kC, C1, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, ?_⟩
  intro gamma P hP hγ j y nu alpha hα hαβ
  obtain ⟨_, _, _, _, htail, hreg⟩ := hreg hP hγ j y nu alpha hα hαβ
  have hα1 : alpha ≤ 1 := hαβ.trans (sub_le_self _ (mul_nonneg
    (zero_le_one.trans hCreg) (Real.sqrt_nonneg _)))
  have hpos := (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
  let X := literalCutoffDepth hP nu C1 alpha kC j y
  have hdom : ∀ᵐ ω ∂P.toMeasure, ∀ m : ℤ, j ≤ m →
      localCutoffDepth hP nu alpha Creg j m y ω ≤ (X ω : ℕ∞) := by
    filter_upwards [hreg] with ω hω
    obtain ⟨_, hω, htest⟩ := hω
    intro m hjm
    have hX : 0 < X ω := by
      classical
      unfold X literalCutoffDepth
      dsimp only
      split <;> omega
    refine localCutoffDepth_le_of_global_tests hP nu hα1 (zero_le_one.trans hCreg)
      j m y hpos ⟨ω, hω⟩ (X ω) hX ?_
    intro Q V s sign g hg u hu
    exact htest sign (some m) (fun l hl => by
      have he : l = m := Option.some.inj (Option.mem_def.mp hl).symm
      exact he ▸ hjm) g hg u hu V (Or.inl rfl)
  exact ⟨hdom, fun m hjm => localCutoffDepth_tail_of_ae_le hP nu alpha Creg j m y X
    (hdom.mono fun _ h => h m hjm) htail⟩

/-- At fixed cube, viscosity and exponent, the common depth dominates every
local cutoff depth. Each local depth has the same tail and is translation
covariant at every sample. -/
theorem local_cutoff_regularity_of_admissible (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hAdmissible : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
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
  obtain ⟨kC, C1, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, h⟩ :=
    localCutoffDepth_domination_tail_of_admissible d cstar Creg hAdmissible
  refine ⟨kC, C1, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, ?_⟩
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
