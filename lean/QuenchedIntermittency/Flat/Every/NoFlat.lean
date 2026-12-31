module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
import IntermittentField.Frozen.exists_isEnergyMeasure

/-! # Theorem 3.7(a),(c) for the energy measure of scale `0` (`07-flat.tex:110`)

Theorem 3.7 is stated for a family `μ m` of energy measures of every outer scale `m`.  Corollary 3.8
only has the one at `m = 0`: this file extends it to a family (`exists_isEnergyMeasure`, existence at
every scale) and reads Theorem 3.7 at `m = 0`, for open `V ⊆ □_{-2} = A_*`. The hypothesis `hT37` is the
conclusion of `no_flat_zones`, copied as stated in `Frozen/no_flat_zones.lean`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

/-- **Theorem 3.7 at `m = 0`** (`07:110`): for `γ ≤ γ_A`, almost surely, for every unit `ξ` and every
nonempty open `V ⊆ A_* = □_{-2}`, `u⁰_0[ξ]` is not constant on `V` and `ξ·M_γ(V)ξ > 0`, for every
energy measure `μ` of scale `0`. `hT37` is the conclusion of `QuenchedIntermittency.no_flat_zones`. -/
theorem qievery_noflat_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hT37 : haveI : NeZero d := ⟨by omega⟩
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (-2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution 0 ξ ω x = a) ∧
          0 < vecDot ξ (matVecMul (μ ω V) ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := hT37
  obtain ⟨γ₂, hγ₂, h₂⟩ := exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot hAN μ hμ ↦ ?_⟩
  have hex := (h₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot).1
  let μ' : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d) := fun m ↦
    if h : m = 0 then μ else Classical.choose (hex m)
  have hμ' : ∀ m, IsEnergyMeasure M m (μ' m) := fun m ↦ by
    by_cases h : m = 0
    · subst h; simpa [μ'] using hμ
    · simpa [μ', h] using Classical.choose_spec (hex m)
  filter_upwards [h₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot hAN μ' hμ'] with ω hω ξ hξ V hV hVsub
  have := hω 0 ξ hξ V hV (by simpa using hVsub)
  exact ⟨this.1, by simpa [μ'] using this.2.2.1⟩

end

end QuenchedIntermittency
