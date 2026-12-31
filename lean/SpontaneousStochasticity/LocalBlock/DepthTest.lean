module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
import SpontaneousStochasticity.Depth.Measurable
import all SpontaneousStochasticity.Depth.Domination
import Mathlib.Data.ENat.SuccOrder

/-! # The finite depth threshold on a good child cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CutoffRegularity
open Interfaces.Common
open scoped ENNReal

/-- The largest finite depth passing the source's test
`3^(β N) ≤ 2` at `sections/05-contraction.tex:476`. -/
@[expose] noncomputable def localBlock_depthCutoff (β : ℝ) : ℕ :=
  ⌊(Real.log 2 / Real.log 3) / β⌋₊

/-- The integer threshold is exactly equivalent to the power test. -/
theorem localBlock_depthCutoff_iff {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    N ≤ localBlock_depthCutoff β ↔ (3 : ℝ) ^ (β * (N : ℝ)) ≤ 2 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [localBlock_depthCutoff, Nat.le_floor_iff (by positivity),
    le_div_iff₀ hβ, mul_comm (N : ℝ),
    Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀ hlog]

/-- Every single-center depth test is measurable on its own cutoff window.
A finite collection of these tests is therefore measurable in any parent
window containing all the cutoff windows. -/
theorem localBlock_depthTest_measurable {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1) (m : ℤ)
    (y : Vec d) (W : Set (Vec d)) (hW : openCube y ((3 : ℝ) ^ m) ⊆ W) :
    let β := Creg * Real.sqrt gamma
    @MeasurableSet _ (Shell.lowerSigma m W)
      {ω | localCutoffDepth hP ν (1 - β) Creg m m y ω ≤
        (localBlock_depthCutoff β : ℕ∞)} := by
  intro β
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  have hα : 0 < 1 - β := sub_pos.mpr hβ
  have hα₁ : 1 - β ≤ 1 := sub_le_self _ (mul_nonneg hC (Real.sqrt_nonneg _))
  have hmeas := (Depth.measurable_localCutoffDepth hP ν hα hα₁ hC m m y).mono
    (Shell.restrictionSigma_mono le_rfl hW) le_rfl
  have hI : MeasurableSet (Set.Iic (localBlock_depthCutoff β : ℕ∞)) :=
    MeasurableSet.of_discrete
  exact hmeas hI

private theorem localBlock_depthThreshold_exponent {Creg gamma : ℝ}
    (hC : 0 < Creg) (hγ : 0 < gamma) :
    let β := Creg * Real.sqrt gamma
    let N := localBlock_depthCutoff β + 1
    (-((1 - (1 - β)) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma) ≤
      Creg ^ 2 - (Real.log 2 / Real.log 3) / Real.sqrt gamma) := by
  intro β N
  have hβ : 0 < β := mul_pos hC (Real.sqrt_pos.mpr hγ)
  have hN : (Real.log 2 / Real.log 3) / β < (N : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one ((Real.log 2 / Real.log 3) / β)
  have hNN := mul_le_mul_of_nonneg_left hN.le hC.le
  have hcancel : Creg * ((Real.log 2 / Real.log 3) / β) =
      (Real.log 2 / Real.log 3) / Real.sqrt gamma := by
    dsimp [β]
    field_simp
  rw [hcancel] at hNN
  rw [show 1 - (1 - β) = β by ring]
  have hexp : -(β ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma) =
      -Creg * ((N : ℝ) - Creg) := by
    dsimp only [β]
    rw [mul_pow, Real.sq_sqrt hγ.le]
    field_simp
  rw [hexp]
  linarith only [hNN]

/-- The failure probability of the depth test, with the exponent computed
at the admissible Hölder exponent as in `sections/05-contraction.tex:482`. -/
theorem localBlock_depthTest_tail (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (y : Vec d),
        let β := Creg * Real.sqrt γ
        P.toMeasure {ω | (localBlock_depthCutoff β : ℕ∞) <
          localCutoffDepth hP ν (1 - β) Creg m m y ω} ≤
          ENNReal.ofReal (Creg * Real.exp (Creg ^ 2) *
            Real.exp (-(Real.log 2 / Real.log 3) / Real.sqrt γ)) := by
  obtain ⟨kC, C1, g, _, _, hCreg, hg, hg₃₂, hcap, hreg⟩ := hreg
  refine ⟨g, hg, hg₃₂, ?_⟩
  intro γ hγ hsmall P hP ν m y β
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  have hβ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hC.le).trans hcap
  have hα : 0 < 1 - β := by linarith only [hβ]
  have hα₁ : 1 - β ≤ 1 := sub_le_self _ (mul_nonneg hC.le (Real.sqrt_nonneg _))
  let X := literalCutoffDepth hP ν C1 (1 - β) kC m y
  have hX := hreg hP hsmall m y ν (1 - β) hα le_rfl
  have hdom : ∀ᵐ ω ∂P.toMeasure, localCutoffDepth hP ν (1 - β) Creg m m y ω ≤ (X ω : ℕ∞) := by
    filter_upwards [hX.2.2.2.2.2] with ω hω
    obtain ⟨_, hω, htest⟩ := hω
    have hpos : 0 < X ω := by
      classical
      unfold X literalCutoffDepth
      dsimp only
      split <;> omega
    refine Depth.localCutoffDepth_le_of_global_tests hP ν hα₁ hC.le
      m m y hγ ⟨ω, hω⟩ (X ω) hpos ?_
    intro Q V s sign f hf u hu
    exact htest sign (some m) (fun l hl => by
      have he : l = m := Option.some.inj (Option.mem_def.mp hl).symm
      exact he ▸ le_rfl) f hf u hu V (Or.inl rfl)
  let N := localBlock_depthCutoff β + 1
  have hE : {ω | (localBlock_depthCutoff β : ℕ∞) <
      localCutoffDepth hP ν (1 - β) Creg m m y ω} =
      {ω | (N : ℕ∞) ≤ localCutoffDepth hP ν (1 - β) Creg m m y ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, show (N : ℕ∞) = (localBlock_depthCutoff β : ℕ∞) + 1
      by rfl, ENat.natCast_add_one_le_iff]
  rw [hE]
  refine (Depth.localCutoffDepth_tail_of_ae_le hP ν (1 - β) Creg m m y X
    hdom hX.2.2.2.2.1 N).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  simpa only [neg_div, sub_eq_add_neg] using localBlock_depthThreshold_exponent hC hγ

end SpontaneousStochasticity.LocalBlock
