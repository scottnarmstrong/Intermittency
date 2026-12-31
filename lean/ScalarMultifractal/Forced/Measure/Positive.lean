module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import ScalarMultifractal.Forced.Defect.Const
import ScalarMultifractal.Forced.Measure.Converge
import ScalarMultifractal.Forced.Measure.Exists
import SpontaneousStochasticity.Shell.Actions

/-!
# The dissipation measure charges every region where the load is not constant

`sections/14-forced.tex:40,59`, Lemma 13.1(d). Almost surely the deterministic sequence of Lemma
13.1(b) has on every cube a subsequence with a bounded cost factor. If `∫ χ dμ_θ = 0`, the local
dissipation tends to zero along it, so the load is constant on the connected components of
`{χ > 0}`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Topology

namespace ScalarMultifractal.Forced

/-- A tight sequence of random variables is almost surely bounded along a subsequence. -/
private theorem ae_exists_frequently_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℝ≥0∞}
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ n, P {ω | A < R n ω} ≤ ε) :
    ∀ᵐ ω ∂P, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ᶠ n in atTop, R n ω ≤ K := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  obtain ⟨A, hA, h⟩ := ht ε hε
  rw [zero_add]
  have hsub : {ω | ¬∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ᶠ n in atTop, R n ω ≤ K} ⊆ ⋃ N : ℕ, ⋂ n ≥ N,
    {ω | A < R n ω} := by
    intro ω hω
    have h1 : ∀ᶠ n in atTop, A < R n ω := by
      by_contra h2
      exact hω ⟨A, hA, (not_eventually.1 h2).mono fun n hn ↦ not_lt.1 hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun N : ℕ ↦ ⋂ n ≥ N, {ω | A < R n ω} :=
    fun N N' hN ↦ biInter_subset_biInter_left fun n hn ↦ hN.trans hn
  rw [hmono.measure_iUnion]
  exact iSup_le fun N ↦ (measure_mono (biInter_subset_of_mem (le_refl N))).trans (h N)

/-- **Lemma 13.1(d).** Let `μ_θ` be a finite random measure which is the limit in probability of the
local dissipations. Almost surely, for all `χ ≥ 0` in `C_c^∞` and every connected component `O` of
`{χ > 0}` on which the load `f` is not almost everywhere constant, `∫ χ dμ_θ > 0`. -/
theorem ae_integral_dissipationMeasure_pos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∀ (g : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (μ : ShellSequence d →
        Measure (Vec d)),
    (∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
    (∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μ ω)) →
    (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω) →
    ∀ᵐ ω ∂P.toMeasure, ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) →
      ∀ x₀, 0 < χ x₀ →
      (¬∃ c : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {y | 0 < χ y} x₀), f y = c) →
      0 < ∫ x, χ x ∂μ ω := by
  obtain ⟨γ1, h1, h1', H1⟩ := exists_seq_ae_tendsto_dissipation d hd cstar hcstar
  obtain ⟨γ2, h2, -, H2⟩ := exists_tight_cost d hd cstar hcstar
  obtain ⟨γ3, h3, -, H3⟩ := ae_load_const_of_dissipation_zero d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1', ?_⟩
  intro γ hγ hle P hP lam hlam f hfc hf0 hf g μ hg hfin hlim
  simp only [le_min_iff] at hle
  obtain ⟨νs, -, hν, H1⟩ := H1 γ hγ hle.1 P hP lam hlam f hfc hf0 hf
  choose R _ hRc hRt using fun M ↦ H2 γ hγ hle.2.1 P hP M
  have hcost : ∀ᵐ ω ∂P.toMeasure, ∀ M, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ᶠ n in atTop, R M (νs n) ω ≤ K :=
    ae_all_iff.2 fun M ↦ ae_exists_frequently_le fun ε hε ↦ by
      obtain ⟨A, hA, h⟩ := hRt M ε hε
      exact ⟨A, hA, fun n ↦ h (νs n)⟩
  filter_upwards [hg, H1 g μ hg hfin hlim, hcost,
    (Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae (H3 γ hγ hle.2.2 P hP)]
    with ω ⟨hω, hu⟩ hconv hK ⟨_, hrig⟩ χ hχ hχc h0 x₀ hx₀ hnc
  refine lt_of_le_of_ne (integral_nonneg h0) fun hz ↦ hnc ?_
  obtain ⟨M, hM⟩ := exists_tsupport_subset_triadicCube hχc
  obtain ⟨K, hKt, hfreq⟩ := hK M
  obtain ⟨φ, hφ, hφK⟩ := extraction_of_frequently_atTop hfreq
  have hc := hconv χ hχ.continuous hχc
  rw [← hz] at hc
  exact hrig lam hlam f hfc hf0 hf M χ hχ.continuous hM h0 (fun n ↦ νs (φ n))
    (fun n ↦ g (νs (φ n)) ω) K hKt
    (hν.comp hφ.tendsto_atTop) (fun n ↦ hu _) (fun n ↦ (hRc M _ ω hω).trans (hφK n))
    (hc.comp hφ.tendsto_atTop) x₀ hx₀

end ScalarMultifractal.Forced
