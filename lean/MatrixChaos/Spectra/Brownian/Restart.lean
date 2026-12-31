module

public import MatrixChaos.Spectra.Brownian.BandLaw
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.Brownian.Frame
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Energy.Bands.Telescoping
import MatrixChaos.Lengths.Mart.IndependentObservable

/-! # The law and independence of the QR increment process -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

private abbrev NonsingularMatrix (d : ℕ) := {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0}

private theorem path_comap_matrix_val :
    MeasurableSpace.comap (fun a : ℝ≥0 → NonsingularMatrix d =>
      fun t => (a t).val) inferInstance =
        (inferInstance : MeasurableSpace (ℝ≥0 → NonsingularMatrix d)) := by
  rw [MeasurableSpace.comap_process_pi]
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun a : ℝ≥0 → NonsingularMatrix d =>
    (a t).val) inferInstance) = ⨆ t : ℝ≥0,
      MeasurableSpace.comap (fun a : ℝ≥0 → NonsingularMatrix d => a t) inferInstance
  congr 1
  funext t
  exact (MeasurableSpace.comap_comp
    (m := (inferInstance : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ)))
    (f := Subtype.val) (g := fun a : ℝ≥0 → NonsingularMatrix d => a t)).symm

omit [IsProbabilityMeasure P] in
private theorem identDistrib_nonsingularMatrix_path
    {A B : Ω → ℝ≥0 → NonsingularMatrix d} (hA : Measurable A) (hB : Measurable B)
    (h : IdentDistrib (fun ω t => (A ω t).val) (fun ω t => (B ω t).val) P P) :
    IdentDistrib A B P P := by
  refine ⟨hA.aemeasurable, hB.aemeasurable, Measure.ext fun s hs => ?_⟩
  have hs' : @MeasurableSet _ (MeasurableSpace.comap (fun a : ℝ≥0 → NonsingularMatrix d =>
      fun t => (a t).val) inferInstance) s := (path_comap_matrix_val (d := d)).symm ▸ hs
  obtain ⟨u, hu, rfl⟩ := hs'
  rw [Measure.map_apply hA hs, Measure.map_apply hB hs]
  exact h.measure_preimage_eq hu

private theorem qrLog_det_mul_frame {A O : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (hO : O ∈ orthogonalGroup (Fin d) ℝ) : (A * O).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero hA (UnitaryGroup.det_isUnit ⟨O, hO⟩).ne_zero

variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem measurable_detOneFlow_mul_frame_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
    (Ξ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0) :
    Measurable[augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s]
      (fun ω => detOneFlow σS2 σΩ2 β E' s ω x * Ξ) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm := (Separable.stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE'.1.2.2 s x).measurable
  exact ((continuous_id.matrix_mul continuous_const : Continuous (fun A : Matrix (Fin d)
    (Fin d) ℝ => A * Ξ)).measurable).comp
      (hm.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * s / 2)))

/-- The QR lengths at one point are adapted to the null-augmented filtration of the noise. -/
theorem measurable_qrLog_detOneFlow_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) (s : ℝ≥0) :
    Measurable[augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s]
      (fun ω => qrLog (detOneFlow σS2 σΩ2 β E' s ω x * Ξ)
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) s ω x)) := by
  have hm := measurable_detOneFlow_mul_frame_past hk₀1 hE' x Ξ s
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s
  exact measurable_qrLog hm _

private theorem restart_qrLog_sections (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) :
    let B := fun ω t => bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x)
    have hB : ∀ ω t, (B ω t).det ≠ 0 := by
      intro ω t
      dsimp [B, bandFlow]
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
        (inv_ne_zero (detOneFlow_det_ne_zero hE' s ω x))
    IdentDistrib (fun ω t => qrLog (B ω t * O) (qrLog_det_mul_frame (hB ω t) hO))
      (fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
        (detOneFlow_det_ne_zero hE' t ω x)) P P := by
  intro B hB
  have hOt : Oᵀ ∈ orthogonalGroup (Fin d) ℝ :=
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mpr (by
      rw [transpose_transpose]
      exact (mem_orthogonalGroup_iff (Fin d) ℝ).mp hO)
  let A (ω : Ω) (t : ℝ≥0) : NonsingularMatrix d :=
    ⟨Oᵀ * (B ω t * O), by
      rw [det_mul]
      exact mul_ne_zero (UnitaryGroup.det_isUnit ⟨Oᵀ, hOt⟩).ne_zero
        (qrLog_det_mul_frame (hB ω t) hO)⟩
  let C (ω : Ω) (t : ℝ≥0) : NonsingularMatrix d :=
    ⟨detOneFlow σS2 σΩ2 β E' t ω x, detOneFlow_det_ne_zero hE' t ω x⟩
  have hA : Measurable A := Measurable.of_eval fun t =>
    (((continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const) :
      Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => Oᵀ * (M * O))).measurable).comp
        (measurable_bandFlow hE' s t x)).subtype_mk
  have hC : Measurable C := Measurable.of_eval fun t => by
    have hm : Measurable (fun ω => E' t ω x) :=
      (hE'.1.2.2.1 t).comp (measurable_id.prodMk measurable_const)
    exact (hm.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2))).subtype_mk
  have hraw := identDistrib_conj_bandFlow hd hS hΩ hk₀ hk₀1 hE' s x hOt
  have hAC := identDistrib_nonsingularMatrix_path hA hC (by
    simpa only [A, C, Matrix.mul_assoc, transpose_transpose] using hraw)
  let f (a : ℝ≥0 → NonsingularMatrix d) (t : ℝ≥0) := qrLog (a t).val (a t).property
  have hf : Measurable f := Measurable.of_eval fun t =>
    measurable_qrLog ((measurable_pi_apply t).subtype_coe) _
  have he : f ∘ A = fun ω t => qrLog (B ω t * O) (qrLog_det_mul_frame (hB ω t) hO) := by
    funext ω t
    exact qrLog_orthogonal_mul hOt (qrLog_det_mul_frame (hB ω t) hO) (A ω t).property
  rw [← he]
  exact hAC.comp hf

/-- All future QR increments at a point have the original QR process law with frame one, and
are independent of the augmented past, even though their restarting frame is random. -/
theorem identDistrib_indep_qrLog_detOneFlow_increment
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :
    let L := fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ)
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x)
    let Z := fun ω (t : ℝ≥0) => L (s + t) ω - L s ω
    IdentDistrib Z (fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x)) P P ∧
    Indep (MeasurableSpace.comap Z inferInstance)
      (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) s) P := by
  intro L Z
  let 𝓕 := augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u))
  let G (ω : Ω) := detOneFlow σS2 σΩ2 β E' s ω x * Ξ
  let hG (ω : Ω) := detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) s ω x
  let O (ω : Ω) := qrFrame (G ω) (hG ω)
  have hO (ω : Ω) : O ω ∈ orthogonalGroup (Fin d) ℝ :=
    qrFrame_mem_orthogonalGroup (G ω) (hG ω)
  have hOm : Measurable[𝓕 s] O := by
    have hm := measurable_detOneFlow_mul_frame_past hk₀1 hE' x Ξ s
    let _ : MeasurableSpace Ω := 𝓕 s
    exact measurable_qrFrame hm hG
  let B (ω : Ω) (t : ℝ≥0) :=
    bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add (detOneFlow_det_ne_zero hE' s ω x)
  have hB (ω : Ω) (t : ℝ≥0) : (B ω t).det ≠ 0 := by
    dsimp [B, bandFlow]
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
      (inv_ne_zero (detOneFlow_det_ne_zero hE' s ω x))
  let A (ω : Ω) (t : ℝ≥0) : NonsingularMatrix d := ⟨B ω t, hB ω t⟩
  have hA : Measurable A :=
    Measurable.of_eval fun t => (measurable_bandFlow hE' s t x).subtype_mk
  have hInd : Indep (MeasurableSpace.comap A inferInstance) (𝓕 s) P := by
    rw [← path_comap_matrix_val (d := d), MeasurableSpace.comap_comp]
    exact indep_bandFlow_past hd hk₀ hk₀1 hE' s x
  let V := fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
    (detOneFlow_det_ne_zero hE' t ω x)
  let f (p : Ω × (ℝ≥0 → NonsingularMatrix d)) (t : ℝ≥0) :=
    qrLog ((p.2 t).val * O p.1) (qrLog_det_mul_frame (p.2 t).property (hO p.1))
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hf : @Measurable _ _ (@Prod.instMeasurableSpace _ _ (𝓕 s) _) _ f := by
    let _ : MeasurableSpace Ω := 𝓕 s
    refine Measurable.of_eval fun t => measurable_qrLog ?_ _
    have hmul : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
    exact hmul.measurable.comp
      ((((measurable_pi_apply t).comp measurable_snd).subtype_coe).prodMk (hOm.comp measurable_fst))
  have hLaw (ω : Ω) : HasLaw (fun a => f (ω, a)) (P.map V) (P.map A) := by
    have hm : Measurable (fun a => f (ω, a)) := hf.comp (measurable_const.prodMk measurable_id)
    exact ⟨hm.aemeasurable, (Measure.map_map hm hA).trans
      (restart_qrLog_sections hd hS hΩ hk₀ hk₀1 hE' s x (hO ω)).map_eq⟩
  have h := Lengths.hasLaw_indep_of_sections (𝓕.le s) hA hInd hf (ae_of_all _ hLaw)
  have heq : Z = fun ω => f (ω, A ω) := by
    funext ω t
    exact qrLog_detOneFlow_sub_eq_bandFlow hE' x hΞ (show s ≤ s + t from le_self_add) ω
  rw [heq]
  have hV : Measurable V := Measurable.of_eval fun t => by
    have hm : Measurable (fun ω => E' t ω x) :=
      (hE'.1.2.2.1 t).comp (measurable_id.prodMk measurable_const)
    exact measurable_qrLog (hm.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2))) _
  exact ⟨⟨h.1.aemeasurable, hV.aemeasurable, h.1.map_eq⟩, h.2⟩

/-- At time zero the determinant-one flow is the identity matrix, almost surely at each fixed point `x`. -/
theorem detOneFlow_initial_ae (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, detOneFlow σS2 σΩ2 β E' 0 ω x = 1 := by
  filter_upwards [bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' 0 0 x,
    Energy.bands_zero_start_ae hd hX hk₀ hk₀1 hE'.1.2.2 0 x] with ω hb he
  change Energy.bandsChaos hX hk₀ β 0 0 x ω = E' 0 ω x at he
  simp only [Energy.bandsChaos, tsub_self, NNReal.coe_zero, Real.exp_zero, one_smul] at he
  change bandFlow _ _ _ _ _ _ _ _ _ _ =
    Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (↑(0 : ℝ≥0) : ℝ) / 2) •
      sepChaos (Separable.isSepNoise_restart hX 0 hk₀.1) β 0
        (Real.exp (↑(0 : ℝ≥0) : ℝ) • x) ω at hb
  have hu := isUnit_iff_ne_zero.mpr (detOneFlow_det_ne_zero hE' 0 ω x)
  simp only [bandFlow, add_zero, NNReal.coe_zero, mul_zero, zero_div, Real.exp_zero, one_smul,
    Matrix.mul_nonsing_inv _ hu, he] at hb
  simpa only [detOneFlow, NNReal.coe_zero, mul_zero, zero_div, Real.exp_zero, one_smul]
    using hb.symm

/-- The QR lengths of the original flow have the same process law in every deterministic frame. -/
theorem identDistrib_qrLog_detOneFlow_frame
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ)
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x))
      (fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
        (detOneFlow_det_ne_zero hE' t ω x)) P P := by
  let C (ω : Ω) (t : ℝ≥0) : NonsingularMatrix d :=
    ⟨detOneFlow σS2 σΩ2 β E' t ω x * Ξ,
      detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x⟩
  let B (ω : Ω) (t : ℝ≥0) :=
    bandFlow σS2 σΩ2 β E' 0 (0 + t) ω x le_self_add (detOneFlow_det_ne_zero hE' 0 ω x)
  have hB (ω : Ω) (t : ℝ≥0) : (B ω t).det ≠ 0 := by
    change (detOneFlow σS2 σΩ2 β E' (0 + t) ω x *
      (detOneFlow σS2 σΩ2 β E' 0 ω x)⁻¹).det ≠ 0
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
      (inv_ne_zero (detOneFlow_det_ne_zero hE' 0 ω x))
  let A (ω : Ω) (t : ℝ≥0) : NonsingularMatrix d :=
    ⟨B ω t * Ξ, qrLog_det_mul_frame (hB ω t) hΞ⟩
  have heq : A =ᵐ[P] C := by
    filter_upwards [detOneFlow_initial_ae hd hk₀ hk₀1 hE' x] with ω hw
    funext t
    apply Subtype.ext
    simp only [A, C, B, bandFlow, zero_add, hw, inv_one, Matrix.mul_one]
  let f (z : ℝ≥0 → NonsingularMatrix d) (t : ℝ≥0) := qrLog (z t).val (z t).property
  have h : IdentDistrib (f ∘ A) (fun ω t => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x)) P P :=
    restart_qrLog_sections hd hS hΩ hk₀ hk₀1 hE' 0 x hΞ
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst (heq.fun_comp f)).symm.trans h

end MatrixChaos
