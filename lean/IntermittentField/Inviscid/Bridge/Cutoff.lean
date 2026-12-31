module

public import IntermittentField.Inviscid.Bridge.Diffusivity
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
import AnomalousScaling.Frozen.cube_isDomain
import SpontaneousStochasticity.Frozen.OmegaRegProperties
import SpontaneousStochasticity.Modulus.StreamBounds
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
public import SpontaneousStochasticity.Gauge.Cutoff

/-! The common regularity event and the unanchored cutoff stream of §7.1. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {γ cstar : ℝ}

/-- The regularity event from SS Proposition 3.2 at the model exponent. -/
@[expose] noncomputable def ivbridge_regEvent (M : ABKModel d) : Set (ℤ → ShellField d) :=
  OmegaReg d M.gamma

/-- The event has full probability and is invariant under every triadic dilation. -/
theorem ivbridge_regEvent_properties (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) :
    MeasurableSet (ivbridge_regEvent M) ∧ M.P.toMeasure (ivbridge_regEvent M) = 1 ∧
      ∀ (k : ℤ) (ω : ℤ → ShellField d),
        Shell.dilate γ k ω ∈ ivbridge_regEvent M ↔ ω ∈ ivbridge_regEvent M := by
  have hP := ivbridge_shellLaw M hM hc
  obtain ⟨rfl, -, -⟩ := hM
  obtain ⟨hm, hfull, -, -, hdilate⟩ := omegaReg_properties M.P hP
  exact ⟨hm, hfull, hdilate⟩

/-- Changing viscosity adds only a constant scalar matrix, including off the convergence event. -/
theorem ivbridge_coeffField_split (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    coeffField ν m ω x = ν • (1 : Mat d) + coeffField 0 m ω x := by
  classical
  by_cases h : Cutoff.LowerTailGood ω
  · simp only [coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply, zero_smul, zero_add]
  · simp only [coeffField, dite_eq_right h, RegCoeffField.constRegCoeffField_apply, zero_smul, add_zero]

/-- On the regularity event the AZ stream is the literal SS finite upper cutoff. -/
theorem ivbridge_cutoff_eq (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (x : Vec d) :
    coeffField 0 m ω x = Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩) x := by
  classical
  have hg := Gauge.lowerTailGood_of_omegaReg hγ ⟨ω, hω⟩
  have he : Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩ = (⟨ω, hg⟩ : Cutoff.CutoffSample d) :=
    Subtype.ext (by unfold Gauge.cutoffSampleOfOmegaReg; rfl)
  rw [he]
  simp only [coeffField, dite_eq_left hg, Cutoff.coefficientCutoff_apply, zero_smul, zero_add]

/-- The cutoff stream is Hölder of exponent `γ/2` on each closed cube. -/
theorem ivbridge_cutoff_holder (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure (cube (0 : Vec d) m), ∀ y ∈ closure (cube (0 : Vec d) m),
      matrixOperatorNorm (coeffField 0 m ω x - coeffField 0 m ω y) ≤
        K * vecNorm (x - y) ^ (M.gamma / 2) := by
  let U := cube (0 : Vec d) m
  have hU := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hU
  have hcont : Continuous (vecNorm (d := d)) :=
    (PiLp.continuous_toLp 2 _).norm
  obtain ⟨B, hB⟩ := hU.exists_bound_of_continuousOn hcont.continuousOn
  let R := max 1 (B + 1)
  have hR : ∀ x ∈ closure U, vecNorm x < R := fun x hx ↦
    ((le_abs_self _).trans (hB x hx)).trans_lt
      ((lt_add_one B).trans_le (le_max_right _ _))
  obtain ⟨A, hA⟩ := Modulus.mem_omegaReg_iff_exists_witness.mp hω
  obtain ⟨C, hC, hholder⟩ :=
    Modulus.anchoredStream_and_cutoff_holder hγ R (le_max_left _ _)
  let j : OmegaReg d M.gamma := ⟨ω, hω⟩
  let η : Cutoff.CutoffSample d := Gauge.cutoffSampleOfOmegaReg hγ.1 j
  have hη : η.1 = ω := by unfold η Gauge.cutoffSampleOfOmegaReg j; rfl
  have hEq (x : closure U) : CoarseObservables.localCutoff U m ω x = coeffField 0 m ω x.1 := by
    rw [← hη] at ⊢
    calc
      _ = Cutoff.cutoff m η x.1 := CoarseObservables.localCutoff_eq_abk_cutoff U m η x
      _ = _ := by rw [hη]; exact (ivbridge_cutoff_eq M hγ.1 hω m x.1).symm
  refine ⟨C * A, mul_nonneg hC.le hA.1, ?_⟩
  intro x hx y hy
  have h := (hholder j A hA).2 U m ⟨x, hx⟩ ⟨y, hy⟩ (hR x hx) (hR y hy)
  change matrixOperatorNorm
    (CoarseObservables.localCutoff U m ω ⟨x, hx⟩ -
      CoarseObservables.localCutoff U m ω ⟨y, hy⟩) ≤ _ at h
  rwa [hEq ⟨x, hx⟩, hEq ⟨y, hy⟩] at h

end IntermittentField
