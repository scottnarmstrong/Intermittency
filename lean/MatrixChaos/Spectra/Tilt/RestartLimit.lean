module

public import MatrixChaos.Spectra.Tilt.RestartFrame
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Spectra.Tilt.RestartMeasure
import MatrixChaos.Spectra.Tilt.Uniqueness
import MatrixChaos.Spectra.Tilt.VersionTransfer
import Mathlib.Topology.Instances.Matrix

/-! The tilt measure of the restarted noise in the coordinates of the scale `e^{-n}`
(`12-spectra.tex:86`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The sections of a jointly measurable function, for an explicit σ-algebra. -/
theorem measurable_section {A V M : Type*} (_ : MeasurableSpace A) [MeasurableSpace V]
    [MeasurableSpace M] {f : A × V → M} (hf : Measurable f) (a : A) :
    Measurable fun y => f (a, y) :=
  hf.comp measurable_prodMk_left

private theorem measurable_indicator_one' {A : Type*} (_ : MeasurableSpace A) {s : Set A}
    (hs : MeasurableSet s) : Measurable (s.indicator (1 : A → ℝ≥0∞)) :=
  measurable_one.indicator hs

/-- The input of the restart: for every frame field there is a tilt measure, with its Borel tests
along `E'` and its mean. -/
theorem exists_restart_tiltLimit (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (hv : energyExponent d σS2 β < 2 * d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (H : ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω)))
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ) :
    let V := EuclideanSpace ℝ (Fin d)
    let q := fun (j : ℕ) ω y =>
      tiltTest hd hv0 θ hθ j (bandField hE' n ω y j * restartFrame hE' hΞ n ω y)
    let ℱ := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))
    ∃ (τ : Ω → Measure V) (ρ : Ω × Ω → Measure V), Measurable τ ∧ Measurable ρ ∧
      (∀ ω, IsLocallyFiniteMeasure (τ ω)) ∧
      (∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (restartFrame hE' hΞ n ω) (fun u => ρ (ω, u))) ∧
      (∀ j, ∀ᵐ ω ∂P, LocallyIntegrable (q j ω) volume) ∧
      (∀ᵐ ω ∂P, ∀ f : C_c(V, ℝ),
        Tendsto (fun j => ∫ y, f y * q j ω y) atTop (𝓝 (∫ y, f y ∂τ ω))) ∧
      (∀ g : Ω × V → ℝ, @Measurable _ _ (@Prod.instMeasurableSpace _ _ (ℱ n) _) _ g →
        (∀ ω, ∃ b, ∀ y, |g (ω, y)| ≤ b) →
        (∃ m : ℕ, ∀ ω, ∀ y ∉ Metric.closedBall (0 : V) m, g (ω, y) = 0) →
        ∀ᵐ ω ∂P, Tendsto (fun j => ∫ y, g (ω, y) * q j ω y) atTop
          (𝓝 (∫ y, g (ω, y) ∂τ ω))) ∧
      ∀ F : Measure V → ℝ≥0∞, Measurable F → ∃ g : Ω → ℝ≥0∞, Measurable[ℱ n] g ∧
        (∀ ω, g ω = ∫⁻ u, F (ρ (ω, u)) ∂P) ∧
        ∀ A : Set Ω, MeasurableSet[ℱ n] A →
          ∫⁻ ω in A, F (τ ω) ∂P = ∫⁻ ω in A, g ω ∂P := by
  intro V q₀ ℱ
  let : PolishSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PolishSpace (Fin d → Fin d → ℝ))
  have hn : ((ℱ n : MeasurableSpace Ω)) ≤ mΩ := ℱ.le n
  let O := restartFrame hE' hΞ n
  have hO ω y : O ω y ∈ Matrix.orthogonalGroup (Fin d) ℝ := qrFrame_mem_orthogonalGroup _ _
  have hOm := measurable_restartFrame_past hk₀1 hE' hΞm hΞ n
  have hOω ω : Measurable (O ω) := measurable_section (ℱ n) hOm ω
  let q (j : ℕ) (p : Ω × V × (ℕ → Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
    tiltTest hd hv0 θ hθ j (p.2.2 j * O p.1 p.2.1)
  have hq (j : ℕ) : @Measurable _ _ (@Prod.instMeasurableSpace _ _ (ℱ n) _) _ (q j) :=
    let _ : MeasurableSpace Ω := ℱ n
    measurable_tiltTest_path_mul hv0 hOm j
  have hqf (j : ℕ) (ω u : Ω) (y : V) : q j (ω, y, flowField σS2 σΩ2 β E' u y) =
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (O ω) (hOω ω) (hO ω) j u y
        (detOneFlow_mul_frame_det_ne_zero hE' (hO ω) j u y) :=
    dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' (hO ω) j u y)
  -- The limits for frozen frames.
  choose T hT hTt using fun ω => H (O ω) (hOω ω) (hO ω)
  have hTlim (ω : Ω) : (∀ j : ℕ, ∀ᵐ u ∂P,
      LocallyIntegrable (fun y => q j (ω, y, flowField σS2 σΩ2 β E' u y)) volume) ∧
      ∀ᵐ u ∂P, ∀ f : V → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ y, f y * q j (ω, y, flowField σS2 σΩ2 β E' u y)) atTop
          (𝓝 (∫ y, f y ∂T ω u)) := by
    simp only [hqf]
    exact (hT ω).choose_spec.choose_spec.choose_spec.2.2.2.2.2 E' hE'
  have hind : @IndepFun Ω Ω (V → ℕ → Matrix (Fin d) (Fin d) ℝ) mΩ (ℱ n) _ id (bandField hE' n) P := by
    refine (@IndepFun_iff_Indep _ _ _ mΩ (ℱ n) _ _ _ _).2 ?_
    rw [MeasurableSpace.comap_id]
    exact (indep_bandField_past hk₀ hk₀1 hd hE' n).symm
  obtain ⟨τ, ρ, hτm, hρm, hτf, hρf, hτi, hτlim, hρlim, hborel, hlaw⟩ :=
    @exists_restart_randomMeasure Ω Ω V (ℕ → Matrix (Fin d) (Fin d) ℝ) mΩ P _ (ℱ n) _ _ _ _ _
      _ _ _ _ _ (0 : V) volume _ id (bandField hE' n) (flowField σS2 σΩ2 β E')
      (measurable_id'' hn) (measurable_bandField hE' n) (measurable_flowField hE')
      (continuous_bandField hE' n) (continuous_flowField hE')
      (identDistrib_bandField hd hk₀ hk₀1 hE' n) hind
      q hq (fun _ _ => tiltTest_nonneg _ _ _) (fun j => .of_forall fun ω => (hTlim ω).1 j)
      (fun f => .of_forall fun ω => (hTlim ω).2.mono fun u hu =>
        ⟨_, hu f f.continuous f.hasCompactSupport⟩)
  have hρT : ∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (O ω) (fun u => ρ (ω, u)) := by
    filter_upwards [hρlim] with ω hω
    refine isTiltLimit_of_version hE' hθ (hOω ω) (hO ω) hv hI
      (hρm.comp measurable_prodMk_left).aemeasurable (fun u => hρf _) (fun j => ?_) ?_
    · simpa only [← hqf] using (hTlim ω).1 j
    · simpa only [← hqf, id] using hω
  refine ⟨τ, ρ, hτm, hρm, hτf, hρT, hτi, hτlim, fun g hg hgb hgs => ?_, fun F hF => ?_⟩
  · refine hborel g hg hgb hgs ?_
    filter_upwards [hρT] with ω hω
    obtain ⟨m, hm⟩ := hgs
    have hgω : Measurable fun y => g (ω, y) := measurable_section (ℱ n) hg ω
    have hs : Bornology.IsBounded (Function.support fun y => g (ω, y)) :=
      Metric.isBounded_closedBall.subset fun y hy => by_contra fun hn => hy (hm ω y hn)
    filter_upwards [hTt ω _ hgω (hgb ω) hs, isTiltLimit_ae_unique (hT ω) _ hω] with u hu hu'
    simp only [id, hqf]
    rw [hu']
    exact hu
  · obtain ⟨g, hg, hge, hgG⟩ := hlaw F hF
    refine ⟨g, hg, hge, fun A hA => ?_⟩
    have h := hgG (A.indicator 1)
      (measurable_indicator_one' (ℱ n) hA)
    have hmul (f : Ω → ℝ≥0∞) : (fun ω => A.indicator 1 ω * f ω) = A.indicator f := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [← lintegral_indicator (hn _ hA), ← lintegral_indicator (hn _ hA), ← hmul g, ← hmul fun ω => F (τ ω)]
    exact h

end MatrixChaos.Spectra
