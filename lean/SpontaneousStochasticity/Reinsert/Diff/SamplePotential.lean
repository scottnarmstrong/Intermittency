module

public import SpontaneousStochasticity.Interfaces.Energy
public import Algsuperdiff.Section4.Support.Dirichlet
public import SpontaneousStochasticity.Grad.StationaryGradients
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Local potentials for the stationary reinsertion flux identity -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Interfaces
open Algsuperdiff.Section4.Support

/-- An ambient-sample representative of the adjoint potential on one cube.
Its gradient and equation are both asserted on the stationary event. -/
theorem exists_reinsertion_flux_test_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F) (m : ℤ) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    ∃ v : ShellSequence d → H1Function U,
      ∀ᵐ ω ∂P.toMeasure,
        Energy.isBlockPotentialOn e F ω (v ω) ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ ω x) U (v ω) 0 := by
  classical
  intro U
  have H := SpontaneousStochasticity.Blocksetup.blocksetup_ae_harmonic_potential hP hκ ν e F hF
  let v (ω : ShellSequence d) : H1Function U :=
    if h : ∃ v : H1Function U, Energy.isBlockPotentialOn e F ω v then h.choose else 0
  refine ⟨v, ?_⟩
  filter_upwards [H] with ω hw
  obtain ⟨he, ht⟩ := hw 0 m
  have hv : Energy.isBlockPotentialOn e F ω (v ω) := by
    rw [show v ω = he.choose from dite_eq_left he]
    exact he.choose_spec
  exact ⟨hv, ht _ hv⟩

/-- Restrict the regular-sample correction to the testing cube and extend
the family across the null complement of the regular samples. -/
theorem exists_reinsertion_flux_correction_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (e : Vec d) (F F₀ : ShellGradientL2 P)
    {U V : Set (Vec d)} (hU : IsOpen U) (hUV : U ⊆ V)
    (u₁ u₀ : OmegaReg d γ → H1Function V)
    (hu : ∀ᵐ ω ∂Measure.comap Subtype.val P.toMeasure,
      Energy.isBlockPotentialOn e F ω.1 (u₁ ω) ∧ Energy.isBlockPotentialOn e F₀ ω.1 (u₀ ω)) :
    ∃ u : ShellSequence d → H1Function U,
      (∀ ω : OmegaReg d γ, (u ω.1).toFun = (u₁ ω - u₀ ω).toFun) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict U,
        (u ω).grad x = shellRealization (fun j => (F j - F₀ j).toVec) ω x := by
  classical
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let u (j : ShellSequence d) : H1Function U :=
    if hj : j ∈ OmegaReg d γ then (u₁ ⟨j, hj⟩ - u₀ ⟨j, hj⟩).restrict hU hUV else 0
  have he (ω : OmegaReg d γ) : u ω.1 = (u₁ ω - u₀ ω).restrict hU hUV := dite_eq_left ω.2
  refine ⟨u, fun ω => congrArg H1Function.toFun (he ω), ?_⟩
  have hmap : MeasurePreserving (Subtype.val : OmegaReg d γ → ShellSequence d) μ P.toMeasure :=
    reinsertion_regular_orientation_preserving P hP false
  have hEmb := MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet (d := d) γ)
  let R (ω : ShellSequence d) : Prop := ∀ᵐ x ∂volume.restrict U,
    (u ω).grad x = shellRealization (fun j => (F j - F₀ j).toVec) ω x
  change ∀ᵐ ω ∂P.toMeasure, R ω
  rw [← hmap.map_eq, hEmb.ae_map_iff]
  filter_upwards [hu] with ω hw
  have h₁ := hw.1.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV))
  have h₀ := hw.2.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV))
  filter_upwards [h₁, h₀] with x hx₁ hx₀
  rw [he ω]
  change (u₁ ω - u₀ ω).grad x = _
  simp only [H1Function.sub_grad, hx₁, hx₀]
  change (e + (F _).toVec) - (e + (F₀ _).toVec) = (F _ - F₀ _).toVec
  rw [add_sub_add_left_eq_sub]
  exact ((HilbertVec.continuousLinearEquivVec d).map_sub _ _).symm

end SpontaneousStochasticity.Reinsert
