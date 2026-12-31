module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Tight.Vague
import ScalarMultifractal.Forced.Translate.Resolvent
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Shell.Actions

/-!
# The dissipation measure of a translated sample

`sections/14-forced.tex:120-130` (the cubes `x_U + □_{m'}` of Lemma 13.5 are moved to the origin):
almost surely the dissipation measure of the load `f(· + z)` at the sample `ω(· + z)` is the image
of `μ_θ` under `x ↦ x - z`. The measure is given only through its characterization, the limit in
probability of `∫ χ ν|∇θ^ν|²` for `χ ∈ C_c^∞` (Lemma 13.1(b)), and the resolvents are those of the
reversed shells `-ω`, as in the section.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Topology

namespace ScalarMultifractal.Forced

/-- Countably many tests in `C_c^∞` separate the finite measures on `ℝ^d`. -/
private theorem exists_separatingTests (d : ℕ) :
    ∃ X : ℕ → Vec d → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (X i) ∧ HasCompactSupport (X i)) ∧
      ∀ (μ μ' : Measure (Vec d)) [IsFiniteMeasure μ] [IsFiniteMeasure μ'],
        (∀ i, ∫ x, X i x ∂μ = ∫ x, X i x ∂μ') → μ = μ' := by
  obtain ⟨X, hX, h⟩ := exists_vagueTests d
  refine ⟨X, hX, fun μ μ' _ _ he ↦ ?_⟩
  obtain ⟨ρ, -, hρ⟩ := h (⊤ : Filter Bool) (C := max (μ Set.univ) (μ' Set.univ))
    (max_lt (measure_lt_top _ _) (measure_lt_top _ _)) (fun b ↦ cond b μ μ')
    (by rintro (_ | _) <;> simp) fun i ↦ ⟨∫ x, X i x ∂μ, tendsto_const_nhds.congr (by
      rintro (_ | _)
      · exact he i
      · rfl)⟩
  refine measure_ext_of_smooth fun χ hχ hχc ↦ ?_
  have hb (b : Bool) :=
    tendsto_nhds_unique (tendsto_const_nhds (x := ∫ x, χ x ∂(cond b μ μ')) (f := pure b))
    (((hρ χ hχ.continuous hχc).mono_left le_top).congr' (by simp [EventuallyEq]))
  exact (hb true).trans (hb false).symm

/-- **Moving the cube, for `μ_θ`.** Let `g`, `g'` be the viscous resolvents at the reversed shells
for the loads `f` and `f' = f(· + z)`, and let `μ_θ`, `μ'_θ` be the limits in probability of their
dissipations. Then almost surely `μ'_θ` at the sample `ω(· + z)` is the image of `μ_θ` at `ω` under
`x ↦ x - z`. -/
theorem ae_dissipationMeasure_translate {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P) {lam : ℝ}
    (hlam : 0 < lam) (z : Vec d)
    {f f' : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))} (hf : ∀ᵐ x, f' x = f (x + z))
    {g g' : {v : ℝ // 0 < v} → ShellSequence d → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hg : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω))
    (hg' : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f' (g' ν ω))
    {μθ μθ' : ShellSequence d → Measure (Vec d)} (hμ : ∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μθ ω))
    (hμ' : ∀ᵐ ω ∂P.toMeasure, IsFiniteMeasure (μθ' ω))
    (hlim : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μθ ω)
    (hlim' : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g' ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μθ' ω) :
    ∀ᵐ ω ∂P.toMeasure, μθ' (ShellField.translateSequence z ω) = (μθ ω).map (· - z) := by
  have hT := Shell.measurePreserving_translate hP z
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hgrad : ∀ᵐ ω ∂P.toMeasure, ∀ ν,
      ∀ᵐ x, (g' ν (ShellField.translateSequence z ω)).2 x = (g ν ω).2 (x + z) := by
    filter_upwards [hg, hT.quasiMeasurePreserving.ae hg'] with ω ⟨hω, h⟩ ⟨hω', h'⟩ ν
    have hz := (Gauge.translateOmegaReg z ⟨_, hω⟩).2
    have he : (⟨_, hω'⟩ : OmegaReg d γ) = ⟨_, hz⟩ := Subtype.ext (Shell.translate_negate z ω).symm
    exact (viscousResolvent_translate_ae hd hγ ⟨_, hω⟩ ν hlam z hf hz (h ν) (he ▸ h' ν)).2
  obtain ⟨X, hX, hsep⟩ := exists_separatingTests d
  have hint : ∀ᵐ ω ∂P.toMeasure, ∀ i,
      ∫ x, X i x ∂μθ' (ShellField.translateSequence z ω) = ∫ x, X i (x - z) ∂μθ ω := by
    refine ae_all_iff.2 fun i ↦ ?_
    have h1 : TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, X i x *
        (ν.1 * ‖(g' ν (ShellField.translateSequence z ω)).2 x‖ ^ 2)) (comap Subtype.val
          (𝓝[>] (0 : ℝ)))
        fun ω ↦ ∫ x, X i x ∂μθ' (ShellField.translateSequence z ω) := fun ε hε ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim' _ (hX i).1 (hX i).2 ε hε)
        (fun _ ↦ zero_le) fun ν ↦ (Measure.le_map_apply hT.measurable.aemeasurable
          {ω | ε ≤ edist (∫ x, X i x * (ν.1 * ‖(g' ν ω).2 x‖ ^ 2)) (∫ x, X i x ∂μθ' ω)}).trans_eq
            (by rw [hT.map_eq])
    have h2 := hlim (fun x ↦ X i (x - z)) ((hX i).1.comp (contDiff_id.sub contDiff_const))
      ((hX i).2.comp_homeomorph (Homeomorph.subRight z))
    refine tendstoInMeasure_ae_unique h1 (h2.congr_left fun ν ↦ ?_)
    filter_upwards [hgrad] with ω hω
    rw [← integral_add_right_eq_self _ z]
    refine integral_congr_ae ((hω ν).mono fun x hx ↦ ?_)
    simp only [hx, add_sub_cancel_right]
  filter_upwards [hint, hμ, hT.quasiMeasurePreserving.ae hμ'] with ω h h1 h2
  have hm : Measurable fun x : Vec d ↦ x - z := measurable_id.sub_const z
  have := Measure.isFiniteMeasure_map (μθ ω) fun x : Vec d ↦ x - z
  refine hsep _ _ fun i ↦ (h i).trans ?_
  rw [integral_map hm.aemeasurable (hX i).1.continuous.aestronglyMeasurable]

end ScalarMultifractal.Forced
