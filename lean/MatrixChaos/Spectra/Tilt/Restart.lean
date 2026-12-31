module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Tilt.RestartLimit
import MatrixChaos.Spectra.Tilt.RestartPath
import MatrixChaos.Spectra.Tilt.Uniqueness
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.VersionTransfer
import MatrixChaos.Spectra.Tilt.WeightBounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The rotated-frame restart in Lemma 12.5(ii) (`12-spectra.tex:86`): after the time `n` the tilt
measure is a rescaled tilt measure of the later noise, with the frames of the flow at time `n`. -/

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

private theorem measurable_comp_of {A B C : Type*} (_ : MeasurableSpace A) [MeasurableSpace B]
    [MeasurableSpace C] {g : B → C} {f : A → B} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun a => g (f a) :=
  hg.comp hf

private theorem measurable_test_mul_scale {A V : Type*} (_ : MeasurableSpace A)
    [MeasurableSpace V] {w : A × V → ℝ} {f : V → ℝ} {a : V → V} (hw : Measurable w)
    (hf : Measurable f) (ha : Measurable a) :
    Measurable fun p : A × V => f (a p.2) * w (p.1, a p.2) :=
  (hf.comp (ha.comp measurable_snd)).mul
    (hw.comp (measurable_fst.prodMk (ha.comp measurable_snd)))

/-- The tilt at a time `s` is jointly measurable for the past of `s`. -/
theorem measurable_tiltWeight_past (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (s : ℝ≥0) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) ℝ
      (@Prod.instMeasurableSpace _ _
        (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s) _) _
      (fun p => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ s p.1 p.2
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ s p.1 p.2)) := by
  have he : (fun p : Ω × EuclideanSpace ℝ (Fin d) => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
      s p.1 p.2 (detOneFlow_mul_frame_det_ne_zero hE' hΞ s p.1 p.2)) =
      fun p => tiltTest hd hv0 θ hθ s (detOneFlow σS2 σΩ2 β E' s p.1 p.2 * Ξ p.2) :=
    funext fun p => (dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' hΞ s p.1 p.2)).symm
  rw [he]
  exact measurable_comp_of (_) (measurable_tiltTest (hd := hd) (hθ := hθ) hv0 s)
    (measurable_detOneFlow_mul_frameField_past hk₀1 hE' hΞm s)

private theorem measurable_tiltWeight_scale_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) ℝ
      (@Prod.instMeasurableSpace _ _
        (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n) _) _
      (fun p => f (Real.exp (-(n : ℝ)) • p.2) *
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ n p.1 (Real.exp (-(n : ℝ)) • p.2)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n p.1 _)) := by
  have h := measurable_tiltWeight_past (hd := hd) (hv0 := hv0) (hθ := hθ) hk₀1 hE' hΞm hΞ n
  exact measurable_test_mul_scale (_) h f.continuous.measurable
    (continuous_const_smul (Real.exp (-(n : ℝ)))).measurable

private theorem measurable_tiltWeight_space (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Measurable (fun x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)) :=
  measurable_section mΩ (measurable_tiltWeight (hd := hd) (hv0 := hv0) (hθ := hθ) (hΞm := hΞm)
    (hΞ := hΞ) hE' t) ω

private theorem tendsto_shift (n : ℕ) {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun j => u (n + j)) atTop (𝓝 l) :=
  (h.comp (tendsto_add_atTop_nat n)).congr fun j => congrArg u (Nat.add_comm j n)

/-- A Borel test for the restart: a compactly supported function times the tilt at time `n`, in
the coordinates of the scale `e^{-n}`. -/
private theorem restart_test_bounds (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    let g := fun (p : Ω × EuclideanSpace ℝ (Fin d)) =>
      f (Real.exp (-(n : ℝ)) • p.2) * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ n p.1
        (Real.exp (-(n : ℝ)) • p.2) (detOneFlow_mul_frame_det_ne_zero hE' hΞ n p.1 _)
    (∀ ω, ∃ b, ∀ y, |g (ω, y)| ≤ b) ∧
      ∃ m : ℕ, ∀ ω, ∀ y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) m, g (ω, y) = 0 := by
  intro g
  constructor
  · intro ω
    obtain ⟨h, hh, hw⟩ := exists_continuous_tiltWeight_bounds (hd := hd) (hv0 := hv0) (hθ := hθ)
      (hΞm := hΞm) (hΞ := hΞ) hE' n ω
    obtain ⟨b, hb⟩ := (f.hasCompactSupport.mul_right (f' := fun x => Real.exp (h x))
      ).exists_bound_of_continuous (f.continuous.mul (Real.continuous_exp.comp hh))
    refine ⟨b, fun y => ?_⟩
    let x := Real.exp (-(n : ℝ)) • y
    have hx := hb x
    change |f x * Real.exp (h x)| ≤ b at hx
    rw [abs_mul, abs_of_pos (Real.exp_pos (h x))] at hx
    refine le_trans ?_ hx
    simp only [g]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_of_nonneg (Real.exp_nonneg _)).trans_le (hw x).2
  · obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp n * r)
    refine ⟨m, fun ω y hy => ?_⟩
    have h0 : f (Real.exp (-(n : ℝ)) • y) = 0 := by
      by_contra hne
      have h := hr (subset_tsupport _ hne)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
      exact hy (mem_closedBall_zero_iff.2 (h.trans hm))
    simp only [g, h0, zero_mul]

/-- The restart of a tilt measure, from the existence, the Borel tests and the mean of the tilt
measures for all frame fields. -/
theorem tilt_restart_of_tests (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (hv : energyExponent d σS2 β < 2 * d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (H : ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω))) ∧
        ∀ A, MeasurableSet A → ∫⁻ ω, τ ω A ∂P = volume A)
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) (n : ℕ) :
    let V := EuclideanSpace ℝ (Fin d)
    let w := fun (t : ℝ≥0) ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    let ℱ := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))
    let a : V → V := fun y => Real.exp (-(n : ℝ)) • y
    let Ξn := fun ω y => qrFrame (detOneFlow σS2 σΩ2 β E' n ω (a y) * Ξ (a y))
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω (a y))
    ∃ (σn : Ω → Measure V) (ρ : Ω × Ω → Measure V),
      AEMeasurable σn P ∧ AEMeasurable ρ (P.prod P) ∧
      (∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (Ξn ω) (fun u => ρ (ω, u))) ∧
      (∀ᵐ ω ∂P,
        IsLocallyFiniteMeasure (σn ω) ∧
        σ ω = (σn ω).withDensity (fun x => ENNReal.ofReal (w n ω x)) ∧
        (∀ j : ℕ, LocallyIntegrable (fun x => w (n + j : ℕ) ω x / w n ω x) volume) ∧
        ∀ f : V → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun j : ℕ => ∫ x, f x * (w (n + j : ℕ) ω x / w n ω x)) atTop
            (𝓝 (∫ x, f x ∂σn ω))) ∧
      (∀ F : Measure V → ℝ≥0∞, Measurable F →
        ∃ g : Ω → ℝ≥0∞, Measurable[ℱ n] g ∧
          (∀ᵐ ω ∂P, g ω = ∫⁻ u, F (Measure.map a
            (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • ρ (ω, u))) ∂P) ∧
          ∀ A : Set Ω, MeasurableSet[ℱ n] A →
            ∫⁻ ω in A, F (σn ω) ∂P = ∫⁻ ω in A, g ω ∂P) ∧
      ∀ (Q : Set V), MeasurableSet Q → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q := by
  intro V w ℱ a Ξn
  obtain ⟨τ, ρ, hτm, hρm, hτf, hρT, hτi, hτlim, hborel, hlaw⟩ :=
    exists_restart_tiltLimit (hθ := hθ) hk₀ hk₀1 hE' hv hI
      (fun Ξ hΞm hΞ => (H Ξ hΞm hΞ).imp fun _ h => ⟨h.1, h.2.1⟩) hΞm hΞ n
  have hn : ((ℱ n : MeasurableSpace Ω)) ≤ mΩ := ℱ.le n
  have hwpos (t : ℝ≥0) (ω : Ω) (x : V) : 0 < w t ω x := Real.exp_pos _
  have hqr (j : ℕ) (ω : Ω) (y : V) :
      tiltTest hd hv0 θ hθ j (bandField hE' n ω y j * restartFrame hE' hΞ n ω y) =
        w (n + j : ℕ) ω (a y) / w n ω (a y) := tiltWeight_restart hE' hΞm hΞ n j ω y
  simp only [hqr] at hτi hτlim hborel
  refine ⟨fun ω => scaleMeasure n (τ ω), ρ, ((measurable_scaleMeasure n).comp hτm).aemeasurable,
    hρm.aemeasurable, hρT, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, hσf, hσlim⟩ := hσ
    obtain ⟨g, hg⟩ := exists_measure_separating_tests (0 : V)
    have hgt (k : ℕ ⊕ ℕ × ℕ) := hborel _
      (measurable_tiltWeight_scale_past (hd := hd) (hv0 := hv0) (hθ := hθ) hk₀1 hE' hΞm hΞ n (g k))
      (restart_test_bounds hE' hΞm hΞ n (g k)).1 (restart_test_bounds hE' hΞm hΞ n (g k)).2
    filter_upwards [ae_all_iff.2 hτi, hτlim, ae_all_iff.2 hgt, (hσlim E' hE').2]
      with ω hi hlim hgω hσω
    have := hτf ω
    have := hσf ω
    obtain ⟨h, hh, hw⟩ := exists_continuous_tiltWeight_bounds (hd := hd) (hv0 := hv0) (hθ := hθ)
      (hΞm := hΞm) (hΞ := hΞ) hE' n ω
    exact scaleMeasure_restart hg (measurable_tiltWeight_space hE' hΞm hΞ n ω) (hwpos n ω)
      (Real.continuous_exp.comp hh) (fun x => (hw x).2) hi hlim hgω fun k =>
        tendsto_shift n (hσω (g k) (g k).continuous (g k).hasCompactSupport)
  · intro F hF
    obtain ⟨g, hg, hge, hgA⟩ := hlaw _ (hF.comp (measurable_scaleMeasure n))
    exact ⟨g, hg, .of_forall hge, hgA⟩
  · intro Q hQ A hA
    obtain ⟨g, hg, hge, hgA⟩ := hlaw _ ((Measure.measurable_coe hQ).comp (measurable_scaleMeasure n))
    have hgQ : ∀ᵐ ω ∂P, g ω = volume Q := by
      filter_upwards [hρT] with ω hω
      obtain ⟨hθ', hm, ho, _⟩ := id hω
      obtain ⟨T, hT, _, hTm⟩ := H _ hm ho
      have hs : MeasurableSet ((fun y : V => Real.exp (-(n : ℝ)) • y) ⁻¹' Q) :=
        (continuous_const_smul _).measurable hQ
      calc
        g ω = ∫⁻ u, scaleMeasure n (T u) Q ∂P := (hge ω).trans (lintegral_congr_ae
          ((isTiltLimit_ae_unique hT _ hω).mono fun u hu => congrArg (scaleMeasure n · Q) hu))
        _ = ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) * ∫⁻ u, T u _ ∂P := by
          simp_rw [scaleMeasure_apply n _ hQ]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = volume Q := by rw [hTm _ hs, ← scaleMeasure_apply n _ hQ, scaleMeasure_volume]
    refine (hgA A hA).trans ?_
    rw [lintegral_congr_ae (ae_restrict_of_ae hgQ), lintegral_const, Measure.restrict_apply_univ,
      mul_comm]

end MatrixChaos.Spectra
