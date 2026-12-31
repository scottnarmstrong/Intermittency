module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Blocks.Positive
import ScalarMultifractal.One.Pair.Deterministic
import ScalarMultifractal.One.Pair.Recurrence

/-! # The entries of the pair agree (Section 14.1, Step 4)

Source: `sections/14b-one.tex:155-157`. For `S = {(s₋, s₊)}` the cells with normalized measure in `F_S`
recur, so a stationary limit of the states gives a measure in `F_S` whose lower and upper
local dimensions agree almost everywhere. It gives positive mass to the points with local dimensions `(s₋, s₊)`. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

open Blocks

/-- **Steps 1–4.** For `γ ≤ γ₀`, with `γ₀` depending only on `d` and `c_*`, there is a real number `D₀` such
that almost surely both local dimensions of `τ` are equal to `D₀` at `τ`-almost every point of `A_*`. -/
theorem exists_ae_localDim_eq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      ∃ D₀ : ℝ, ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂(traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)),
        lowerLocalDim (traceMeasure (μ ω) (hμ ω)) x = D₀ ∧
          upperLocalDim (traceMeasure (μ ω) (hμ ω)) x = D₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_deterministic_pair d hd cstar hcstar
  obtain ⟨s₀, J, H, B, K, a, γ₂, hBH, hK, ha, hγ₂, H₂⟩ := exists_recurrence d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_traceMeasure_eq_zero_le d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄),
    fun γ hγ hle M hM hrot μ hμE hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨s₁, s₂, hs⟩ := H₁ γ hγ hle1 M hM hrot μ hμE hμ
  let S : Set (EReal × EReal) := {((s₁ : EReal), (s₂ : EReal))}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hfull : ∀ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) =
      traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) := by
    filter_upwards [hs] with ω h
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [(ae_restrict_iff' (measurableSet_cube 0 (-2))).1 h] with x hx
    exact ⟨fun h ↦ ⟨h, hx h⟩, fun h ↦ h.1⟩
  obtain ⟨Z, -, -, hcl, hmass, hrec⟩ := H₂ γ hγ hle2 M hM hrot μ hμE hμ S hS
    (ENNReal.half_le_self.trans_eq (lintegral_congr_ae hfull))
  -- a realization with `τ(A_*) > 0`
  have hpos := H₄ γ hγ hle4 M hM hrot μ hμE hμ
  have hex : ∃ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ≠ 0 := by
    intro h
    have h1 : M.P.toMeasure {ω | traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) = 0} = 1 :=
      (measure_congr (eventuallyEqSet_univ.2 (h.mono fun ω hω ↦ not_not.1 hω))).trans measure_univ
    rw [h1] at hpos
    norm_num at hpos
  obtain ⟨ω, h0, h1, _, h2⟩ := (hex.and_eventually (hrec.and (H₃ γ hγ hle3 M hM hrot μ hμE))).exists
  have h2' : ∀ (n : ℤ) (z : Fin d → ℤ),
      traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0 := (h2 none).2.1
  obtain ⟨p, hp, hprob, hexact⟩ := exists_exact_of_recurrent h2' h0 hcl hBH h1
  have hpS : p {x | localDims p x ∈ S} ≠ 0 := fun h ↦ by
    have h3 := (hmass p hp hprob).trans_eq h
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact h3.not_gt (by positivity)
  obtain ⟨y, hy, hy'⟩ := ((frequently_ae_iff.2 hpS).and_eventually hexact).exists
  have h3 : lowerLocalDim p y = s₁ := congrArg Prod.fst hy
  have h4 : upperLocalDim p y = s₂ := congrArg Prod.snd hy
  have h5 : s₁ = s₂ := EReal.coe_injective (h3.symm.trans (hy'.trans h4))
  subst h5
  exact ⟨s₁, hs.mono fun ω h ↦ h.mono fun x hx ↦ ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩⟩

end ScalarMultifractal.One.Pair
