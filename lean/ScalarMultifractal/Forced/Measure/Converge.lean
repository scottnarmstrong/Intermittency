module

public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Defect.Cost
import ScalarMultifractal.Forced.Defect.Current
import ScalarMultifractal.Forced.Defect.Limit
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Limit.Measurable
import ScalarMultifractal.Forced.Tight.InMeasure
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Energyform.CubeLimits
import SpontaneousStochasticity.Frozen.OmegaRegProperties
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Shell.Actions

/-!
# The local dissipation converges in probability

`sections/14-forced.tex:38,55`, Lemma 13.1(b). For a load `f ∈ C₀ ∩ L²` and `λ > 0` let `g^ν` be the
viscous resolvents at the reversed shells `-ω`. For every `χ ∈ C_c^∞` the integrals `∫ χ ν|∇θ^ν|²`
are measurable for the completed law and converge in probability for the full limit `ν ↓ 0`: the
limit exists along all viscosities with a bounded cost factor, and the cost factors are tight.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
  SpontaneousStochasticity.Cellprob
open LagrangianIntermittency
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ}

/-- A compactly supported function has its support in a cube `□_M`. -/
theorem exists_tsupport_subset_triadicCube {χ : Vec d → ℝ} (hχ : HasCompactSupport χ) :
    ∃ M : ℕ+, tsupport χ ⊆ (triadicCube d M : Set (Vec d)) := by
  obtain ⟨n, hn⟩ := (Energyform.eventually_subset_energyform_triadicCube hχ).exists
  exact ⟨_, hn⟩

/-- **The cost factors of the reversed sample** on the cube `□_M` are at most random variables `R_ν`
of the sample which are tight in `ν > 0`. -/
theorem exists_tight_cost (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ M : ℕ+,
    ∃ R : {v : ℝ // 0 < v} → ShellSequence d → ℝ≥0∞, (∀ ν, Measurable (R ν)) ∧
      (∀ ν ω (hω : ShellField.negateSequence ω ∈ OmegaReg d γ),
        cellCostFactor hγ ⟨_, hω⟩ (originCube d (M : ℤ)) ν (γ / 4) ≤ R ν ω) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ ν, P.toMeasure {ω | A < R ν ω} ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, h0', H⟩ := cellCostFactor_tight d hd cstar hcstar
  refine ⟨γ0, h0, h0', fun γ hγ hle P hP M ↦ ?_⟩
  obtain ⟨hm, h1, hsign, -⟩ := omegaReg_properties P hP
  have hv : MeasurableEmbedding (Subtype.val : OmegaReg d γ → ShellSequence d) := .subtype_coe hm
  have hneg := cellprob_measurePreserving_negateOmegaReg P hP
  have hcm ν := measurable_cellCostFactor hγ (originCube d (M : ℤ)) ν (γ / 4)
  choose R hR hRe using fun ν ↦ hv.exists_measurable_extend ((hcm ν).comp hneg.measurable) fun _ ↦
    ⟨0⟩
  refine ⟨R, hR, fun ν ω hω ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (congrFun (hRe ν) ⟨ω, (hsign ω).1 hω⟩).ge
  · obtain ⟨A, hA, hAε⟩ := H γ hγ hle P hP (originCube d (M : ℤ)) (γ / 4)
      (by linarith only [hγ.1]) ε hε
    refine ⟨A, hA, fun ν ↦ le_trans ?_ (hAε ν)⟩
    rw [← hneg.measure_preimage (measurableSet_lt measurable_const (hcm ν)).nullMeasurableSet,
      comap_subtype_coe_apply hm]
    refine measure_mono_ae ?_
    filter_upwards [(mem_ae_iff_prob_eq_one hm).2 h1] with ω hω h
    exact ⟨⟨ω, hω⟩, h.trans_eq (congrFun (hRe ν) ⟨ω, hω⟩), rfl⟩

variable {P : ProbabilityMeasure (ShellSequence d)} {lam : ℝ}
  {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
  {g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- The local dissipation of the viscous resolvents at the reversed shells is measurable for the
completed law. -/
theorem aemeasurable_dissipation (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hlam : 0 < lam)
    (hg : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (ν : {v : ℝ // 0 < v}) :
    AEMeasurable (fun ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2)) P.toMeasure := by
  obtain ⟨D, hD, h⟩ := (measurable_viscousResolvent_dissipation hd hγ ν hlam f).2 χ hχ hχc
  obtain ⟨D', hD', he⟩ := (MeasurableEmbedding.subtype_coe
    (Model.omegaReg_measurableSet (d := d) γ)).exists_measurable_extend hD fun _ ↦ ⟨0⟩
  refine ⟨fun ω ↦ D' (ShellField.negateSequence ω), hD'.comp ShellField.measurable_negateSequence,
    ?_⟩
  filter_upwards [hg] with ω ⟨hω, hu⟩
  exact ((congrFun he ⟨_, hω⟩).trans (h _ _ (hu ν))).symm

/-- **Lemma 13.1(b), convergence in probability.** For every `χ ∈ C_c^∞` the integrals
`∫ χ ν|∇θ^ν|²` converge in probability for the full limit `ν ↓ 0`. -/
theorem exists_tendstoInMeasure_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∀ g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
    (∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
    ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∃ I : ShellSequence d → ℝ, TendstoInMeasure P.toMeasure
      (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2)) (comap Subtype.val (𝓝[>] (0 : ℝ))) I := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, h1', H1⟩ := exists_tight_cost d hd cstar hcstar
  obtain ⟨γ2, h2, -, H2⟩ := ae_tendsto_viscousResolvent_seq d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, (min_le_left _ _).trans h1', ?_⟩
  intro γ hγ hle P hP lam hlam f hfc hf0 hf g hg χ hχ hχc
  obtain ⟨M, hM⟩ := exists_tsupport_subset_triadicCube hχc
  obtain ⟨R, hR, hRc, hRt⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) P hP M
  let f2 := MemLp.toLp f (hf.restrict (univ : Set (Vec d)))
  choose I hI using fun j : OmegaReg d γ ↦
    exists_dissipation_limit hd hγ j hlam f2 (inviscidResolvent hd hγ j.1 ⊤ lam f2) M χ hχ hM
  let Y (ν : {v : ℝ // 0 < v}) (ω : ShellSequence d) : ℝ := ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2)
  let J (ω : ShellSequence d) : ℝ := if h : ShellField.negateSequence ω ∈ OmegaReg d γ then I
    ⟨_, h⟩ else 0
  have key : TendstoInMeasure P.toMeasure (fun (ν : ℝ) ω ↦ if h : 0 < ν then Y ⟨ν, h⟩ ω else 0)
    (𝓝[>] 0) J := by
    refine tendstoInMeasure_of_tight P.toMeasure _ (fun ν ω ↦ if h : 0 < ν then R ⟨ν, h⟩ ω else 0) J
      (fun ν hν ↦ ?_) (fun ν hν ↦ ?_) (fun ε hε ↦ ?_) ?_
    · simpa only [dite_eq_left hν] using aemeasurable_dissipation hd hγ hlam hg hχ hχc ⟨ν, hν⟩
    · simpa only [dite_eq_left hν] using (hR ⟨ν, hν⟩).aemeasurable
    · obtain ⟨A, hA, h⟩ := hRt ε hε
      refine ⟨A, hA, eventually_mem_nhdsWithin.mono fun ν hν ↦ ?_⟩
      simpa only [dite_eq_left (mem_Ioi.1 hν)] using h ⟨ν, hν⟩
    · filter_upwards [hg, (Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae
        (H2 γ hγ (hle.trans (min_le_right _ _)) P hP)] with ω ⟨hω, hu⟩ ⟨_, hlim⟩ ν hν hν0 A hA hRA
      simp only [dite_eq_left (hν _)] at hRA ⊢
      simp only [J, dite_eq_left hω]
      exact hI ⟨_, hω⟩ (fun n ↦ ⟨ν n, hν n⟩) (fun n ↦ g ⟨ν n, hν n⟩ ω) A hA hν0 (fun n ↦ hu _)
        (hlim lam hlam f hfc hf0 hf _ _ hν0 fun n ↦ hu _) fun n ↦ (hRc _ ω hω).trans (hRA n)
  refine ⟨J, fun ε hε ↦ ((key ε hε).comp tendsto_comap).congr fun ν ↦ ?_⟩
  simp only [Function.comp_apply, dite_eq_left ν.2, Subtype.coe_eta, Y]

end ScalarMultifractal.Forced
