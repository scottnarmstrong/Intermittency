module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Measure.Converge
import ScalarMultifractal.Forced.Measure.Escape
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import ScalarMultifractal.Forced.Tight.Random
import ScalarMultifractal.Forced.Translate.Dissipation
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Frozen.OmegaRegProperties
import SpontaneousStochasticity.Shell.Actions

/-!
# The dissipation measure

`sections/14-forced.tex:38`, Lemma 13.1(b). For a load `f ∈ C₀ ∩ L²` and `λ > 0` there is a finite
random measure `μ_θ`, the limit in probability of `ν|∇θ^ν|² dx`: `∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in
probability for the full limit `ν ↓ 0` and every `χ ∈ C_c^∞`. It is unique up to a null event. One
deterministic sequence `ν_j ↓ 0`, which depends only on the law, `λ` and `f`, gives the convergence
almost surely for all `χ ∈ C_c`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {lam : ℝ}
  {f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))}
  {g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- Almost surely the viscous resolvents at the reversed shells exist for all `ν > 0`. -/
theorem exists_viscousResolvent_family (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hP : ShellLaw d γ cstar P)
    (hlam : 0 < lam) (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    ∃ g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω) := by
  classical
  choose u hu using fun (ν : {v : ℝ // 0 < v}) (j : OmegaReg d γ) ↦
    (existsUnique_viscousResolvent hd hγ j ν hlam f).exists
  refine ⟨fun ν ω ↦ if h : ShellField.negateSequence ω ∈ OmegaReg d γ then u ν ⟨_, h⟩ else 0, ?_⟩
  obtain ⟨hm, h1, -⟩ := omegaReg_properties P hP
  filter_upwards [(Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae
    ((mem_ae_iff_prob_eq_one hm).2 h1)] with ω hω
  have hω' : ShellField.negateSequence ω ∈ OmegaReg d γ := hω
  refine ⟨hω', fun ν ↦ ?_⟩
  rw [dite_eq_left hω']
  exact hu ν _

/-- **Uniqueness of the dissipation measure.** Two finite random measures which are the limits in
probability of the local dissipations agree almost surely. -/
theorem ae_dissipationMeasure_unique (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hP : ShellLaw d γ cstar P)
    (hlam : 0 < lam)
    (hg : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω))
    {μ μ' : ShellSequence d → Measure (Vec d)} (hμ : ∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ ω))
    (hμ' : ∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ' ω))
    (hlim : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω)
    (hlim' : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ' ω) :
    ∀ᵐ ω ∂P.toMeasure, μ ω = μ' ω := by
  filter_upwards [ae_dissipationMeasure_translate hd hγ hP hlam 0 (.of_forall fun x ↦ by
    rw [add_zero]) hg hg hμ' hμ
    hlim' hlim] with ω h
  have h0 : ShellField.translateSequence 0 ω = ω := funext fun n ↦ ShellField.translate_zero (ω n)
  simpa only [h0, sub_zero, Measure.map_id'] using h

/-- The random measure with density `ν|F|²`. -/
private theorem withDensity_dissipation {ν : ℝ} (hν : 0 < ν)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (ν * ‖F x‖ ^ 2)) univ =
      ENNReal.ofReal (ν * ‖F‖ ^ 2) ∧
      ∀ χ : Vec d → ℝ, ∫ x, χ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ν * ‖F x‖ ^ 2)) =
        ∫ x, χ x * (ν * ‖F x‖ ^ 2) := by
  obtain ⟨hi, he⟩ := integral_dissipation ν F
  have h0 x : 0 ≤ ν * ‖F x‖ ^ 2 := by positivity
  refine ⟨?_, fun χ ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0), he]
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]

/-- A sequence of positive numbers which tends to `0` has a strictly decreasing subsequence. -/
private theorem exists_strictAnti_subseq {ν : ℕ → ℝ} (h0 : ∀ n, 0 < ν n)
    (hν : Tendsto ν atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (ν ∘ φ) := by
  obtain ⟨φ, hφ, h⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hν, .of_forall h0⟩))
  exact ⟨φ, hφ, fun m n hmn ↦ (inv_lt_inv₀ (h0 _) (h0 _)).1 (h hmn)⟩

/-- **The dissipation measure** (Lemma 13.1(b)). For `γ ≤ γ₀`, `λ > 0` and `f ∈ C₀ ∩ L²` there are a
finite random measure `μ_θ`, whose values on Borel sets are measurable for the completed law, and a
deterministic sequence `ν_j ↓ 0` such that for the viscous resolvents `θ^ν` at the reversed shells:
`∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in probability as `ν ↓ 0` for every `χ ∈ C_c^∞`, and almost surely
`∫ χ ν_j|∇θ^{ν_j}|² → ∫ χ dμ_θ` for all `χ ∈ C_c`. -/
theorem exists_dissipationMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∃ (μ : ShellSequence d → Measure (Vec d)) (νs : ℕ → {v : ℝ // 0 < v}),
      (∀ ω, IsFiniteMeasure (μ ω)) ∧
        (∀ B, MeasurableSet B → AEMeasurable (fun ω ↦ μ ω B) P.toMeasure) ∧
      StrictAnti νs ∧ Tendsto (fun j ↦ (νs j).1) atTop (𝓝 0) ∧
      ∀ g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      (∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
        Tendsto (fun j ↦ ∫ x, χ x * ((νs j).1 * ‖(g (νs j) ω).2 x‖ ^ 2)) atTop
          (𝓝 (∫ x, χ x ∂μ ω)) := by
  classical
  obtain ⟨γ0, h0, h0', H⟩ := exists_tendstoInMeasure_dissipation d hd cstar hcstar
  refine ⟨γ0, h0, h0', fun γ hγ hle P hP lam hlam f hfc hf0 hf ↦ ?_⟩
  let f2 := MemLp.toLp f (hf.restrict (univ : Set (Vec d)))
  obtain ⟨g, hg⟩ := exists_viscousResolvent_family hd hγ hP hlam f2
  let τ (ν : ℝ) (ω : ShellSequence d) : Measure (Vec d) := if h : 0 < ν then
    volume.withDensity fun x ↦ ENNReal.ofReal (ν * ‖(g ⟨ν, h⟩ ω).2 x‖ ^ 2) else 0
  have hτi (ν : {v : ℝ // 0 < v}) ω (χ : Vec d → ℝ) : ∫ x, χ x ∂τ ν ω = ∫ x, χ x *
    (ν.1 * ‖(g ν ω).2 x‖ ^ 2) := by
    simp only [τ, dite_eq_left ν.2]
    exact (withDensity_dissipation ν.2 _).2 χ
  have hmap : map Subtype.val (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)) =
    𝓝[>] (0 : ℝ) :=
    map_comap_of_mem (Subtype.range_coe.symm ▸ self_mem_nhdsWithin)
  obtain ⟨μ, hμC, hμm, hμ, ν, hν0, hν, hae⟩ := exists_randomLimit (P := P.toMeasure)
    (C := ENNReal.ofReal ((4 * lam)⁻¹ * ‖f2‖ ^ 2)) ENNReal.ofReal_lt_top τ (by
      filter_upwards [hg] with ω ⟨hω, hu⟩ ν hν
      simp only [τ, dite_eq_left hν]
      rw [(withDensity_dissipation hν _).1]
      exact ENNReal.ofReal_le_ofReal (viscousResolvent_bounds hd hγ _ ⟨ν, hν⟩ hlam f2 _ (hu _)).2.1)
    (fun χ hχ hχc ν hν ↦ by
      simp only [hτi ⟨ν, hν⟩]
      exact aemeasurable_dissipation hd hγ hlam hg hχ hχc ⟨ν, hν⟩)
    (fun χ hχ hχc ↦ by
      obtain ⟨I, hI⟩ := H γ hγ hle P hP lam hlam f hfc hf0 hf g hg χ hχ hχc
      refine ⟨I, fun ε hε ↦ ?_⟩
      rw [← hmap, tendsto_map'_iff]
      refine (hI ε hε).congr fun ν ↦ ?_
      simp only [Function.comp_apply, hτi])
  obtain ⟨φ, hφ, hanti⟩ := exists_strictAnti_subseq hν0 hν
  refine ⟨μ, fun j ↦ ⟨ν (φ j), hν0 _⟩, fun ω ↦ ⟨(hμC ω).trans_lt ENNReal.ofReal_lt_top⟩, hμm, hanti,
    hν.comp hφ.tendsto_atTop, fun g' hg' ↦ ?_⟩
  have he : ∀ᵐ ω ∂P.toMeasure, ∀ ν, g ν ω = g' ν ω := by
    filter_upwards [hg, hg'] with ω ⟨hω, hu⟩ ⟨_, hu'⟩ ν
    exact (existsUnique_viscousResolvent hd hγ ⟨_, hω⟩ ν hlam f2).unique (hu ν) (hu' ν)
  refine ⟨fun χ hχ hχc ↦ ?_, ?_⟩
  · refine TendstoInMeasure.congr_left (f := fun (ν : {v : ℝ // 0 < v}) ω ↦
      ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
      (fun ν ↦ he.mono fun ω hω ↦ by dsimp only; rw [hω ν]) fun ε hε ↦ ?_
    refine ((hμ χ hχ hχc ε hε).comp tendsto_comap).congr fun ν ↦ ?_
    simp only [Function.comp_apply, hτi]
  · filter_upwards [hae, he] with ω h1 h2 χ hχ hχc
    refine ((h1 χ hχ hχc).comp hφ.tendsto_atTop).congr fun j ↦ ?_
    rw [Function.comp_apply, ← h2]
    exact hτi ⟨ν (φ j), hν0 _⟩ ω χ

/-- **Lemma 13.1(b)**, for every random measure `μ_θ` which is the limit in probability of the local
dissipations: one deterministic sequence `ν_j ↓ 0`, which depends only on the law, `λ` and `f`,
gives almost surely `∫ χ ν_j|∇θ^{ν_j}|² → ∫ χ dμ_θ` for all `χ ∈ C_c`. -/
theorem exists_seq_ae_tendsto_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∃ νs : ℕ → {v : ℝ // 0 < v}, StrictAnti νs ∧ Tendsto (fun j ↦ (νs j).1) atTop (𝓝 0) ∧
      ∀ (g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (μ : ShellSequence d →
          Measure (Vec d)),
      (∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω) →
      ∀ᵐ ω ∂P.toMeasure, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
        Tendsto (fun j ↦ ∫ x, χ x * ((νs j).1 * ‖(g (νs j) ω).2 x‖ ^ 2)) atTop
          (𝓝 (∫ x, χ x ∂μ ω)) := by
  obtain ⟨γ0, h0, h0', H⟩ := exists_dissipationMeasure d hd cstar hcstar
  refine ⟨γ0, h0, h0', fun γ hγ hle P hP lam hlam f hfc hf0 hf ↦ ?_⟩
  obtain ⟨μ', νs, hfin', -, hanti, hν, H⟩ := H γ hγ hle P hP lam hlam f hfc hf0 hf
  refine ⟨νs, hanti, hν, fun g μ hg hfin hlim ↦ ?_⟩
  filter_upwards [(H g hg).2, ae_dissipationMeasure_unique hd hγ hP hlam hg hfin (.of_forall hfin')
    hlim (H g hg).1]
    with ω h1 h2
  rwa [h2]

/-- The dissipation measure of every Borel set is measurable for the completed law, Lemma
13.1(c). -/
theorem aemeasurable_dissipationMeasure (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hlam : 0 < lam)
    (hg : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω))
    {μ : ShellSequence d → Measure (Vec d)} (hμ : ∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ ω))
    (hlim : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω)
    {B : Set (Vec d)} (hB : MeasurableSet B) : AEMeasurable (fun ω ↦ μ ω B) P.toMeasure := by
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact aemeasurable_measure_of_smooth hμ (fun χ hχ hχc ↦
    (hlim χ hχ hχc).aemeasurable (aemeasurable_dissipation hd hγ hlam hg hχ hχc)) hB

end ScalarMultifractal.Forced
