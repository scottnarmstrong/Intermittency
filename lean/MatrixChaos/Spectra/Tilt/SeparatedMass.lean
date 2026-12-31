module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Spectra.Spatial.Band
import MatrixChaos.Spectra.Tilt.Centering
import MatrixChaos.Spectra.Tilt.Weight

/-! Independence of the tilt masses of two sets at distance at least one (`12-spectra.tex:90`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

private theorem exists_measurable_limit {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {L : Ω → ℝ} (hU : ∀ j, AEStronglyMeasurable[m] (U j) P)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) :
    ∃ L' : Ω → ℝ, Measurable[m] L' ∧ L =ᵐ[P] L' := by
  choose U' hU' he using hU
  refine ⟨fun ω => limUnder atTop fun j => U' j ω, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := m
    exact (StronglyMeasurable.limUnder hU').measurable
  · filter_upwards [hL, ae_all_iff.2 he] with ω hω hω'
    exact (hω.congr hω').limUnder_eq.symm

/-- The flows over two sets at distance at least one are measurable for independent σ-algebras. -/
private theorem exists_indep_sigma {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 2 ≤ d)
    (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : ∀ x ∈ A, ∀ y ∈ B, 1 ≤ ‖x - y‖) :
    ∃ m₁ m₂ : MeasurableSpace Ω, m₁ ≤ mΩ ∧ m₂ ≤ mΩ ∧ Indep m₁ m₂ P ∧
      (∀ (j : ℕ), ∀ x ∈ A, ∀ g : Matrix (Fin d) (Fin d) ℝ → ℝ, Measurable g →
        Measurable[m₁] fun ω => g (E' j ω x)) ∧
      ∀ (j : ℕ), ∀ x ∈ B, ∀ g : Matrix (Fin d) (Fin d) ℝ → ℝ, Measurable g →
        Measurable[m₂] fun ω => g (E' j ω x) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := SatisfiesK2.apply_zero hd hk
  let S (b : Bool) : Set (EuclideanSpace ℝ (Fin d)) := bif b then A else B
  let F (b : Bool) (ω : Ω) (v : Set.Ici (0 : ℝ≥0)) (i : S b) : Matrix (Fin d) (Fin d) ℝ :=
    sepChaos (Separable.isSepNoise_restart hX 0 hk₁.1) β ((v : ℝ≥0) - 0)
      (Real.exp ((0 : ℝ≥0) : ℝ) • (i : EuclideanSpace ℝ (Fin d))) ω
  let m (b : Bool) : MeasurableSpace Ω := MeasurableSpace.comap (F b) inferInstance ⊔
    MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet s ∧ P s = 0}
  have hFm b : Measurable (F b) := Measurable.of_eval fun v => Measurable.of_eval fun i =>
    (sepChaos (Separable.isSepNoise_restart hX 0 hk₁.1) β ((v : ℝ≥0) - 0)
      (Real.exp ((0 : ℝ≥0) : ℝ) • (i : EuclideanSpace ℝ (Fin d)))).measurable
  have hm b : m b ≤ mΩ :=
    sup_le (hFm b).comap_le (MeasurableSpace.generateFrom_le fun _ h => h.1)
  have hind := Separable.iIndep_sepChaos_spatial_processes_past hX hd hk hk0 β 0
    (I := fun b : Bool => S b) (fun _ i => (i : EuclideanSpace ℝ (Fin d))) (by
      intro a b hab i j
      rw [NNReal.coe_zero, neg_zero, Real.exp_zero]
      cases a <;> cases b
      · exact (hab rfl).elim
      · rw [norm_sub_rev]
        exact hAB _ j.2 _ i.2
      · exact hAB _ i.2 _ j.2
      · exact (hab rfl).elim)
  have hE b (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S b) :
      Measurable[m b] fun ω => E' j ω x := by
    have hF : Measurable[MeasurableSpace.comap (F b) inferInstance] (F b) :=
      Measurable.of_comap_le le_rfl
    refine measurable_sup_nullSets_of_ae_eq (hFm b).comap_le
      ((hE'.1.2.2.1 j).comp (measurable_id.prodMk measurable_const))
      ((measurable_pi_apply (⟨x, hx⟩ : S b)).comp
        ((measurable_pi_apply (⟨(j : ℝ≥0), mem_Ici.2 (zero_le (a := (j : ℝ≥0)))⟩ : Set.Ici (0 : ℝ≥0))).comp hF)) ?_
    have h0 := ae_forall_detOneFlow_zero hd hk₁ hk0 hE'
    filter_upwards [hE'.1.2.2.2 j x, hE'.1.2.2.2 0 x, h0,
      Separable.sepChaos_restart_ae hX hk₁ hk0 β 0 j x] with ω h₁ h₂ h₃ h₄
    have h₅ : E' 0 ω x = 1 := by simpa [detOneFlow] using h₃ x
    rw [zero_add] at h₄
    refine h₁.trans (h₄.trans ?_)
    rw [← h₂, h₅, mul_one]
    simp only [F, Function.comp_apply, tsub_zero]
  exact ⟨m true, m false, hm _, hm _, hind.indep (i := some true) (j := some false) (by simp),
    fun j x hx g hg => hg.comp (hE true j x hx), fun j x hx g hg => hg.comp (hE false j x hx)⟩

/-- The mass of a set for a density with sections measurable for a sub-σ-algebra. -/
private theorem aestronglyMeasurable_mass {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) {w : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Measurable (Function.uncurry w)) (hsec : ∀ x ∈ A, Measurable[m] fun ω => w ω x) :
    AEStronglyMeasurable[m] (fun ω => ∫ x, A.indicator 1 x * w ω x) P := by
  let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := A.indicator (w ω) x
  have hD : Measurable (Function.uncurry D) := hw.indicator (measurable_snd hA)
  have hsec' (x : EuclideanSpace ℝ (Fin d)) : Measurable[m] fun ω => D ω x := by
    by_cases hx : x ∈ A
    · rw [funext fun ω => (indicator_of_mem hx (w ω) : D ω x = w ω x)]
      exact hsec x hx
    · rw [funext fun ω => (indicator_of_notMem hx (w ω) : D ω x = 0)]
      exact measurable_const
  let _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hAb.measure_lt_top (μ := volume)⟩
  have h := Energy.aestronglyMeasurable_spatialIntegral (P := P) (μ := volume.restrict A) hm hD
    hsec'
  refine h.congr (.of_forall fun ω => ?_)
  change ∫ x in A, A.indicator (w ω) x = ∫ x, A.indicator 1 x * w ω x
  rw [setIntegral_indicator hA, inter_self, ← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- The masses of two bounded sets at distance at least one are independent, in the form used for
lower tails. -/
theorem measure_tiltMass_le_inter {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσf : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : ∀ x ∈ A, ∀ y ∈ B, 1 ≤ ‖x - y‖)
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hlim : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → Bornology.IsBounded Q →
      ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, Q.indicator 1 x *
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop
        (𝓝 (∫ x, Q.indicator 1 x ∂σ ω))) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | σ ω A ≤ ENNReal.ofReal t ∧ σ ω B ≤ ENNReal.ofReal t} =
      P {ω | σ ω A ≤ ENNReal.ofReal t} * P {ω | σ ω B ≤ ENNReal.ofReal t} := by
  let g (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
    tiltTest hd hv0 θ hθ j ((Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2) • G) * Ξ x)
  have hg j x : Measurable (g j x) :=
    (measurable_tiltTest hv0 _).comp ((continuous_const_smul _).matrix_mul
      continuous_const : Continuous fun G : Matrix (Fin d) (Fin d) ℝ =>
        (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2) • G) * Ξ x).measurable
  have hw (j : ℕ) : Measurable (Function.uncurry fun ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ
      Ξ hΞm hΞ j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) :=
    measurable_tiltWeight (hd := hd) (hv0 := hv0) (hθ := hθ) (hΞm := hΞm)
    (hΞ := hΞ) hE' j
  have hge (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : (fun ω => g j x (E' j ω x)) = fun ω =>
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x) :=
    funext fun ω => dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)
  have hlA := hlim A hA hAb
  have hlB := hlim B hB hBb
  obtain ⟨m₁, m₂, h₁, h₂, hind, hE₁, hE₂⟩ := exists_indep_sigma hd hk hE' hAB
  obtain ⟨L₁, hL₁, he₁⟩ := exists_measurable_limit (m := m₁) (mΩ := mΩ)
    (fun j => aestronglyMeasurable_mass h₁ hA hAb (hw j)
      fun x hx => hge j x ▸ hE₁ j x hx _ (hg j x)) hlA
  obtain ⟨L₂, hL₂, he₂⟩ := exists_measurable_limit (m := m₂) (mΩ := mΩ)
    (fun j => aestronglyMeasurable_mass h₂ hB hBb (hw j)
      fun x hx => hge j x ▸ hE₂ j x hx _ (hg j x)) hlB
  let _ : MeasurableSpace Ω := mΩ
  have hmass {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
      (hQb : Bornology.IsBounded Q) (ω : Ω) :
      σ ω Q ≤ ENNReal.ofReal t ↔ ∫ x, Q.indicator 1 x ∂σ ω ≤ t := by
    have := hσf ω
    rw [integral_indicator_one hQ, Measure.real,
      ENNReal.le_ofReal_iff_toReal_le hQb.measure_lt_top.ne ht]
  have hs₁ : {ω | σ ω A ≤ ENNReal.ofReal t} =ᵐ[P] L₁ ⁻¹' Iic t := by
    filter_upwards [he₁] with ω hω
    exact propext ((hmass hA hAb ω).trans (by rw [hω]; rfl))
  have hs₂ : {ω | σ ω B ≤ ENNReal.ofReal t} =ᵐ[P] L₂ ⁻¹' Iic t := by
    filter_upwards [he₂] with ω hω
    exact propext ((hmass hB hBb ω).trans (by rw [hω]; rfl))
  rw [ofPred_and, measure_congr (hs₁.inter hs₂), measure_congr hs₁, measure_congr hs₂]
  exact (Indep_iff _ _ _).1 hind _ _ (hL₁ measurableSet_Iic) (hL₂ measurableSet_Iic)

end MatrixChaos.Spectra
