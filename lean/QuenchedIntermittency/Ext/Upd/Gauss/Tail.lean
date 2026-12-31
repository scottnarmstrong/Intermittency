module

public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
import QuenchedIntermittency.Ext.Flat.AllScales
import QuenchedIntermittency.Flat.Every.Osc
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Exponents.Oscillation.Sum.Linear
import Mathlib.MeasureTheory.Integral.Prod

/-! # Degeneracy tails for every slope

Corollary 3.8(c), `sections/01-statements.tex:210–216`. The all-scale theorem gives positivity and
nonconstancy on the same event. A jointly measurable representative gives completion measurability
for the oscillation event. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Flat

private theorem qiupd_nullMeasurableSet_exists_lt {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [SecondCountableTopology X] {P : Measure Ω}
    {S : Set X} {q : Ω → X → ℝ} (hm : ∀ x, AEMeasurable (fun ω ↦ q ω x) P)
    (hc : ∀ᵐ ω ∂P, Continuous (q ω)) (ε : ℝ) :
    NullMeasurableSet {ω | ∃ x ∈ S, q ω x < ε} P := by
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hn : NullMeasurableSet (⋃ x ∈ D, {ω | q ω x < ε}) P :=
    NullMeasurableSet.biUnion hDc fun x _ ↦
      (hm x).nullMeasurableSet_preimage measurableSet_Iio
  refine hn.congr ?_
  filter_upwards [hc] with ω hω
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  apply propext
  constructor
  · rintro ⟨x, hx, hlt⟩
    exact ⟨x, hDS hx, hlt⟩
  · rintro ⟨x, hx, hlt⟩
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 (hSD hx) _
      (hω.continuousAt.eventually (gt_mem_nhds hlt))
    exact ⟨y, hyD, hy⟩

private theorem qiupd_measurable_sqrt_average {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Q : Set (Vec d)) {u : Ω → Vec d → ℝ}
    (hu : Measurable (fun z : Ω × Vec d ↦ u z.1 z.2)) :
    Measurable (fun ω ↦ Real.sqrt (⨍ x in Q, (u ω x - ⨍ y in Q, u ω y) ^ 2)) := by
  have havg : Measurable (fun ω ↦ ⨍ y in Q, u ω y) :=
    hu.stronglyMeasurable.integral_prod_right'.measurable
  have hsq : Measurable (fun z : Ω × Vec d ↦ (u z.1 z.2 - ⨍ y in Q, u z.1 y) ^ 2) :=
    (hu.sub (havg.comp measurable_fst)).pow_const 2
  exact Real.continuous_sqrt.measurable.comp hsq.stronglyMeasurable.integral_prod_right'.measurable

/-- Both degeneracy events are null measurable and their probabilities vanish as the tolerance
decreases to zero, with a threshold independent of the order-window parameter. -/
theorem qiupd_every_slope_degenerate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
        let E₁ : ℝ → Set (ℤ → ShellField d) := fun ε ↦
          {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) < ε}
        let E₂ : ℝ → Set (ℤ → ShellField d) := fun ε ↦
          {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}
        (∀ ε : ℝ, NullMeasurableSet (E₁ ε) M.P.toMeasure ∧
          NullMeasurableSet (E₂ ε) M.P.toMeasure) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure (E₁ ε)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure (E₂ ε)) (𝓝[>] 0) (𝓝 0) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γN, hγN, HN⟩ := qinoflat_ae_all_scales_energy_support d hd cstar hcstar
  obtain ⟨γO, hγO, HO⟩ := qievery_tendsto_prob_oscillation d hd cstar hcstar
  obtain ⟨γU, hγU, HU⟩ := ivlim_ae_existsUnique d hd cstar hcstar.1
  obtain ⟨γL, hγL, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γN (min γO (min γU γL)), lt_min hγN (lt_min hγO (lt_min hγU hγL)), ?_⟩
  intro γ hγ hsmall M hM hrot hlaw
  simp only [le_min_iff] at hsmall
  obtain ⟨hex, hscales⟩ := HN γ hγ hsmall.1 M hM hrot hlaw
  refine ⟨hex 0, fun μ hμ c r hr hB ↦ ?_⟩
  let μs (m : ℤ) := if m = 0 then μ else Classical.choose (hex m)
  have hμs (m : ℤ) : IsEnergyMeasure M m (μs m) := by
    by_cases hm : m = 0
    · subst m
      simpa [μs] using hμ
    · simpa [μs, hm] using Classical.choose_spec (hex m)
  let Q := Metric.ball c r
  let V : TopologicalSpace.Opens (Vec d) := ⟨Q, Metric.isOpen_ball⟩
  let S : Set (Vec d) := {ξ | Book.Ch02.vecNorm ξ = 1}
  let q₁ (ω : ℤ → ShellField d) (ξ : Vec d) := vecDot ξ (matVecMul (μ ω Q) ξ)
  let q₂ (ω : ℤ → ShellField d) (ξ : Vec d) :=
    Real.sqrt (⨍ x in Q, (inviscidSolution 0 ξ ω x - ⨍ y in Q, inviscidSolution 0 ξ ω y) ^ 2)
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet
  have hb : Bornology.IsBounded Q := Metric.isBounded_ball
  have hvol : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c hr).ne' hb.measure_lt_top.ne
  have hflat : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ ∈ S,
      (¬ ∃ a : ℝ, ∀ x ∈ Q, inviscidSolution 0 ξ ω x = a) ∧ 0 < q₁ ω ξ := by
    filter_upwards [hscales μs hμs] with ω hω ξ hξ
    have hne : ξ ≠ 0 := by
      rintro rfl
      simp [S, Book.Ch02.vecNorm] at hξ
    have H := (hω 0 ξ hne).2 V ⟨c, Metric.mem_ball_self hr⟩ (by simpa [V, Q] using hB)
    exact ⟨H.1, by simpa [q₁, μs, V] using H.2.2.1⟩
  have hm₁ (ξ : Vec d) : Measurable (fun ω ↦ q₁ ω ξ) := by
    have hA : Continuous (fun A : Mat d ↦ vecDot ξ (matVecMul A ξ)) := by
      unfold vecDot matVecMul
      fun_prop
    exact hA.measurable.comp (hμ.2.1 Q hQ)
  have hc₁ (ω : ℤ → ShellField d) : Continuous (q₁ ω) := by
    unfold q₁ vecDot matVecMul
    fun_prop
  obtain ⟨_, _, hlin⟩ := HL γ hγ hsmall.2.2.2
  have hlin₀ := (hlin M hM hrot).2.mono fun _ h ↦ h 0
  obtain ⟨U, hUm, hUeq, _⟩ := inc_exists_measurable_solution
    ((HU γ hγ hsmall.2.2.1 M hM hrot).mono fun _ h ↦ h 0) hlin₀
  have hm₂ (ξ : Vec d) : AEMeasurable (fun ω ↦ q₂ ω ξ) M.P.toMeasure := by
    have hξ : Measurable (fun z : (ℤ → ShellField d) × Vec d ↦ U z.1 ξ z.2) :=
      hUm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    refine (qiupd_measurable_sqrt_average Q (u := fun ω x ↦ U ω ξ x) hξ).aemeasurable.congr ?_
    filter_upwards [hUeq] with ω hω
    simp only [q₂, hω ξ]
  have hc₂ : ∀ᵐ ω ∂M.P.toMeasure, Continuous (q₂ ω) := by
    filter_upwards [hlin₀] with ω hω
    have hsum (ξ : Vec d) : inviscidSolution 0 ξ ω =
        fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x :=
      exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) hω ξ
    have heq : q₂ ω = fun ξ ↦ cubeOscillation Q 0
        (fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x) := by
      funext ξ
      dsimp only [q₂]
      rw [qievery_sqrt_average_eq, hsum ξ]
    rw [heq]
    exact qievery_continuous_oscillation_sum hQ hb hvol
      (fun i ↦ continuous_inviscidSolution 0 (Pi.single i 1) ω)
  refine ⟨fun ε ↦ ⟨qiupd_nullMeasurableSet_exists_lt (fun ξ ↦ (hm₁ ξ).aemeasurable)
      (Eventually.of_forall hc₁) ε, qiupd_nullMeasurableSet_exists_lt hm₂ hc₂ ε⟩, ?_, ?_⟩
  · exact qievery_tendsto_measure_inf_lt (P := M.P.toMeasure) qievery_isCompact_sphere
      (G := {ω | ∀ ξ ∈ S, 0 < q₁ ω ξ}) (ae_iff.1 (hflat.mono fun _ h _ hx ↦ (h _ hx).2))
      (q := q₁) (qk := fun _ ↦ q₁) (fun _ ↦ hm₁) (fun _ _ _ ↦ tendsto_const_nhds)
      (fun ω _ ↦ hc₁ ω) (fun _ h ↦ h)
  · exact HO γ hγ hsmall.2.1 M hM hrot c r hr hB
      (hflat.mono fun _ h _ hx ↦ (h _ hx).1)

end QuenchedIntermittency.Flat
