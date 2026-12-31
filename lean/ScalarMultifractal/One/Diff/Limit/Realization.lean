module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Diff.Limit.TruncatedMoment
public import ScalarMultifractal.One.Diff.Moments.Observable
public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.Common
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Genealogy.Split.Basic
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Levels.Parent.Viscous
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.One.Diff.Limit.BlockPassage
import ScalarMultifractal.One.Diff.Limit.Level
import ScalarMultifractal.One.Pair.TraceLimit

/-! # The bad cells of one realization (Section 14.2, Step 8)

Source: `sections/14b-one.tex:558-573`. The seven events, the passage of the masses of the cells to zero viscosity
and the failures of the blocks give, almost surely, the bound for the mass of the bad cells at every level. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.One.Blocks ScalarMultifractal.One.Pair ScalarMultifractal.One.Diff.Moments
open ScalarMultifractal.Levels.Parent
open ScalarMultifractal.One.Diff.Core
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The masses of the cells converge along the sequence. -/
private theorem tendsto_mass [NeZero d] (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0)))
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•A)))
    (hface : ∀ (n : ℤ) (z : Fin d → ℤ), traceMeasure A hA (frontier (cube (latticePt n z) n)) = 0)
    (L : ℤ) (p : Fin d → ℤ) :
    Tendsto (fun n ↦ viscousMeasure { M with nu := (ν n).1, nu_pos := (ν n).2 } ω none (cube (latticePt L p) L))
      atTop (𝓝 (traceMeasure A hA (cube (latticePt L p) L))) := by
  have h := ENNReal.tendsto_ofReal (tendsto_viscousMeasure_cube M hA hs hconv (measurableSet_cube (latticePt L p) L)
    (hface L p))
  rw [ofReal_measureReal] at h
  exact h.congr fun n ↦ ofReal_measureReal

/-- **The bad cells at zero viscosity.** The sets `A m p` contain the rare events for all large `m`. -/
theorem exists_ae_failed_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {β : ℝ} {J s₀ : ℕ} (g : ℕ) (hβ : 0 < β) (hJ : 0 < J) (hs₀ : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) :
    ∃ (η K v γ₀ : ℝ) (b : ℕ), 0 < η ∧ 1 ≤ K ∧ 0 < v ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun n ↦ (ν n).1) atTop (𝓝[>] 0) ∧ ∀ᵐ ω ∂M.P.toMeasure,
      ∀ (S : Set (EReal × EReal)), MeasurableSet S → ∀ (Z : Set (VectorMeasure (Vec d) (Mat d))) (G : BlockGrid),
      G.b = b → G.g = g → 1 ≤ G.s₁ → s₀ ≤ G.s₁ → 10 * G.s₁ ≤ G.M → ∀ (d₁ T k : ℕ), 1 ≤ T →
      8 ≤ 2 / (k + 1 : ℝ) * (G.M - 3 * G.s₁ : ℕ) →
      let Mν := fun m ↦ ({ M with nu := (ν m).1, nu_pos := (ν m).2 } : ABKModel d)
      ∀ A : ℕ → (Fin d → ℤ) → Set (ℤ → ShellField d),
      (∀ᶠ m in atTop, ∀ p, rareEvent (Mν m) γ v (2 / (k + 1)) G T (latticePt (G.top T - 2) p) ⊆ A m p) →
      traceMeasure (μ ω) (hμ ω) (cube 0 (-2) ∩ {x | (k + 1 : ℝ)⁻¹ < failedFraction
        (fun m z ↦ cellLaw (traceMeasure (μ ω) (hμ ω)) m z ∉ commonSet Z s₀ J K (J * β))
          G.H (G.b + G.g + 2) G.M G.r T x}) ≤
        ENNReal.ofReal (Real.exp (-(2 * T))) * traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) +
          liminf (fun m ↦ markedMass (Mν m) S μ hμ Z γ v (2 / (k + 1)) β η J s₀ G d₁ T (A m) ω) atTop := by
  classical
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_eventually_not_blockSuccess d hd cstar hcstar
  obtain ⟨η, ε, K, b, hη, hε, hK, H₁⟩ := H₁ β J g s₀ hβ hJ hs₀
  obtain ⟨v, γ₂, hv, hγ₂, H₂⟩ := exists_seven_events d hd hcstar.1 hη hε J s₀ hs₀
  refine ⟨η, K, v, min γ₁ γ₂, b, hη, hK, hv, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμE hμ ↦ ?_⟩
  obtain ⟨ν, hν0, hν⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμE hμ
  refine ⟨ν, hν0, ?_⟩
  filter_upwards [hν, H₂ v le_rfl γ M hM (hle.trans (min_le_right _ _)) ν] with ω ⟨hconv, hface, h1⟩ h2
  intro S hS Z G hGb hGg hs1 hsG hs d₁ T k hT hα Mν A hA
  have hL : G.top T - 2 ≤ -2 := by have := G.top_le T; lia
  refine measure_failed_le hface hT hα (fun p _ ↦ tendsto_mass M (hμ ω) (hμE.1 ω) hconv hface _ p)
    fun p hp h0 hcount hlight ↦ ?_
  have hc : cellOf (G.top T - 2) (latticePt (G.top T - 2) p : Vec d) = p := gnsplit_cellOf_latticePt _ p
  have hx : (latticePt (G.top T - 2) p : Vec d) ∈ cube 0 (-2) := by
    have h3 := (cube_cellPartition hL (0 : Vec d)).2.1 p hp
    rw [zero_add] at h3
    exact h3 (TwoLevel.twoRem_centre_mem_cube _ _)
  refine eventually_one_le_truncMark (hA.mono fun m h ↦ h p) ((h2 S μ hμ Z β G hs1 hsG hs d₁ T p (2 / (k + 1))
    (fun t ↦ Misses (traceMeasure (μ ω) (hμ ω)) (commonSet Z s₀ J K (J * β)) G t (latticePt (G.top T - 2) p))
    (fun _ j ↦ IsLight (2 ^ 32) (traceMeasure (μ ω) (hμ ω)) (G.outer j) (G.test j) (latticePt (G.top T - 2) p))
    (fun t ht hmiss j hj ↦ ?_) ?_).resolve_left ?_)
  · by_cases hD : IsLight (2 ^ 32) (traceMeasure (μ ω) (hμ ω)) (G.outer j) (G.test j)
      (latticePt (G.top T - 2) p : Vec d)
    · exact .inl hD
    by_cases hI : G.Inner j (latticePt (G.top T - 2) p : Vec d)
    · have hj' : j ∈ Finset.Ico (t * G.M) ((t + 1) * G.M) := by
        have := Finset.mem_Ico.1 hj
        exact Finset.mem_Ico.2 ⟨by lia, by lia⟩
      have hle : G.top T - 2 ≤ G.test j :=
        top_sub_le_test ((Finset.mem_Ico.1 hj').2.trans_le (Nat.mul_le_mul_right _ ht))
      refine .inr (.inr (h1 S hS Z G hGb hGg _ hx j hI (fun h4 ↦ h0 ?_) hD (hmiss j hj')))
      have h5 := cube_cellOf_subset hle (latticePt (G.top T - 2) p : Vec d)
      rw [hc] at h5
      exact measure_mono_null h5 h4
    · exact .inr (.inl hI)
  · convert hcount
  · refine fun h ↦ hlight ?_
    rw [manyLight, mem_ofPred_eq]
    convert h

end ScalarMultifractal.One.Diff.Limit
