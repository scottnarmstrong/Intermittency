module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Joint.Functions

/-!
# Families of viscous scalars: functions and classes, two forms of the limit `ν ↓ 0`

`sections/14-forced.tex:9-10, 38`. The lemmas on the dissipation measure are stated for classes
`G ν ω`, `ν` in the type of positive numbers, and the filter `comap Subtype.val (𝓝[>] 0)`. Here they
are compared with functions `u ν ω`, `g ν ω`, `ν : ℝ`, which solve the written-out equation for
`ν > 0`, and the filter `𝓝[>] 0` of `ℝ`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

/-- Convergence in measure as `ν → 0+` in `ℝ` and in the type of the positive numbers. -/
theorem tendstoInMeasure_nhdsGT_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → Ω → ℝ}
    {G : {v : ℝ // 0 < v} → Ω → ℝ} {h : Ω → ℝ} (he : ∀ ν : {v : ℝ // 0 < v}, F ν =ᵐ[P] G ν) :
    TendstoInMeasure P F (𝓝[>] 0) h ↔
      TendstoInMeasure P G (comap Subtype.val (𝓝[>] (0 : ℝ))) h := by
  have hmap : map Subtype.val (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)) =
    𝓝[>] (0 : ℝ) :=
    map_comap_of_mem (Subtype.range_coe.symm ▸ self_mem_nhdsWithin)
  have h1 : TendstoInMeasure P F (𝓝[>] 0) h ↔
      TendstoInMeasure P (fun ν : {v : ℝ // 0 < v} ↦ F ν) (comap Subtype.val (𝓝[>] (0 : ℝ))) h :=
    forall₂_congr fun ε _ ↦ by rw [← hmap, tendsto_map'_iff, hmap]; rfl
  exact h1.trans ⟨fun H ↦ H.congr_left he, fun H ↦ H.congr_left fun ν ↦ (he ν).symm⟩

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {P : Measure (ShellSequence d)} {lam : ℝ}
  {f : Vec d → ℝ}
  {u : ℝ → ShellSequence d → Vec d → ℝ} {g : ℝ → ShellSequence d → Vec d → Vec d}
  {G : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- The dissipations of functions `g ν ω` and of classes `G ν ω` which they represent have the same
limits in probability. -/
theorem tendstoInMeasure_dissipation_iff
    (hg : ∀ᵐ ω ∂P, ∀ ν : {v : ℝ // 0 < v}, (fun x ↦ WithLp.ofLp ((G ν ω).2 x)) =ᵐ[volume] g ν ω)
    (χ : Vec d → ℝ) (h : ShellSequence d → ℝ) :
    TendstoInMeasure P (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0) h ↔
      TendstoInMeasure P (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(G ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) h :=
  tendstoInMeasure_nhdsGT_zero_iff fun ν ↦ hg.mono fun _ hω ↦
    integral_dissipation_eq_of_ae ν.1 χ (hω ν)

/-- Functions `u ν ω`, `g ν ω` which solve the written-out equation for the reversed shells `-ω` and
all `ν > 0` represent classes `G ν ω` which are the viscous resolvents of the library. -/
theorem exists_viscousResolvent_classes (hf : MemLp f 2 volume)
    (h : ∀ᵐ ω ∂P, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν : ℝ, 0 < ν →
      MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
        lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
          (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) = ∫ x, f x * φ x) :
    ∃ G : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      (∀ᵐ ω ∂P, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (G ν ω)) ∧
      ∀ᵐ ω ∂P, ∀ ν : {v : ℝ // 0 < v},
        (G ν ω).1 =ᵐ[volume] u ν ω ∧ (fun x ↦ WithLp.ofLp ((G ν ω).2 x)) =ᵐ[volume] g ν ω := by
  have key : ∀ᵐ ω ∂P, ∀ ν : {v : ℝ // 0 < v}, ∃ U,
    (∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) U) ∧
      U.1 =ᵐ[volume] u ν ω ∧ (fun x ↦ WithLp.ofLp (U.2 x)) =ᵐ[volume] g ν ω := by
    filter_upwards [h] with ω ⟨hω, hν⟩ ν
    obtain ⟨U, h1, h2⟩ := (viscousResolvent_functions_iff hf).1 (hν ν ν.2)
    exact ⟨U, ⟨hω, h1⟩, h2⟩
  refine ⟨fun ν ω ↦ Classical.epsilon fun U ↦ (∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) U) ∧
      U.1 =ᵐ[volume] u ν ω ∧ (fun x ↦ WithLp.ofLp (U.2 x)) =ᵐ[volume] g ν ω, ?_, ?_⟩
  · filter_upwards [key, h] with ω hω ⟨hreg, _⟩
    exact ⟨hreg, fun ν ↦ (Classical.epsilon_spec (hω ν)).1.2⟩
  · filter_upwards [key] with ω hω ν
    exact (Classical.epsilon_spec (hω ν)).2

/-- Representatives of the viscous resolvents of the library solve the written-out equation. -/
theorem exists_viscousResolvent_functions (hf : MemLp f 2 volume)
    (hG : ∀ᵐ ω ∂P, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (G ν ω)) :
    ∃ (u : ℝ → ShellSequence d → Vec d → ℝ) (g : ℝ → ShellSequence d → Vec d → Vec d),
      (∀ (ν : {v : ℝ // 0 < v}) ω, (fun x ↦ WithLp.ofLp ((G ν ω).2 x)) =ᵐ[volume] g ν ω) ∧
      ∀ᵐ ω ∂P, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν : ℝ, 0 < ν →
        MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
        ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
          lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
            (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) = ∫ x, f x * φ x := by
  classical
  refine ⟨fun ν ω ↦ if h : 0 < ν then (G ⟨ν, h⟩ ω).1 else 0,
    fun ν ω ↦ if h : 0 < ν then fun x ↦ WithLp.ofLp ((G ⟨ν, h⟩ ω).2 x) else 0, fun ν ω ↦ ?_, ?_⟩
  · simp only [dite_eq_left ν.2]
    exact .rfl
  · filter_upwards [hG] with ω ⟨hω, h⟩
    refine ⟨hω, fun ν hν ↦ ?_⟩
    simp only [dite_eq_left hν]
    exact (viscousResolvent_functions_iff (ν := ⟨ν, hν⟩) hf).2 ⟨_, h ⟨ν, hν⟩, .rfl, .rfl⟩

end ScalarMultifractal.Forced
