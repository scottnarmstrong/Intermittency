module

public import MatrixChaos.Spectra.Brownian.Marginals
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Brownian.Restart
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! # Lemma 12.4 from the fixed-time joint Gaussian law of the identity-frame QR logs -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem qrLog_mul_one (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (hA' : (A * 1).det ≠ 0) : qrLog (A * 1) hA' = qrLog A hA := by
  let B : {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0} := ⟨A * 1, hA'⟩
  let C : {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0} := ⟨A, hA⟩
  have he : B = C := by
    apply Subtype.ext
    change A * 1 = A
    exact Matrix.mul_one A
  change qrLog B.val B.property = qrLog C.val C.property
  exact congrArg (fun M : {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0} =>
    qrLog M.val M.property) he

private theorem qrLog_identity_frame_from_marginals (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
    {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} :
    let Y := fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x)
    (∀ t, HasGaussianLaw (Y t) P ∧
      (∀ i, ∫ ω, Y t ω i ∂P = t * m i) ∧
      (∀ i j, cov[fun ω => Y t ω i, fun ω => Y t ω j; P] = t * S i j)) →
    (∀ ω, Continuous fun t => Y t ω) → IsDriftedBrownian Y m S P := by
  intro Y hLaw hYc
  let 𝓕 := augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u))
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ orthogonalGroup (Fin d) ℝ :=
    (orthogonalGroup (Fin d) ℝ).one_mem
  have hrestart (s : ℝ≥0) :=
    identDistrib_indep_qrLog_detOneFlow_increment hd hS hΩ hk hk1 hE' s x h1
  let Y₁ (t : ℝ≥0) (ω : Ω) := qrLog (detOneFlow σS2 σΩ2 β E' t ω x * 1)
    (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => h1) t ω x)
  have he (t : ℝ≥0) : Y₁ t = Y t :=
    funext fun ω => qrLog_mul_one (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x)
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => h1) t ω x)
  apply isDriftedBrownian_of_gaussianMarginals (𝓕 := 𝓕) ?_ ?_ ?_ (ae_of_all _ hYc)
    (fun t => (hLaw t).1) (fun t => (hLaw t).2.1) (fun t => (hLaw t).2.2)
  · intro t
    rw [← he t]
    exact measurable_qrLog_detOneFlow_past hk1 hE' x h1 t
  · intro s t hst
    have h : Indep (MeasurableSpace.comap (fun ω => Y₁ (s + (t - s)) ω - Y₁ s ω) inferInstance)
        (𝓕 s) P := indep_of_indep_of_le_left (hrestart s).2
          (MeasurableSpace.comap_le_comap_pi
          (g := fun u ω => Y₁ (s + u) ω - Y₁ s ω) (t - s))
    rwa [he, he, add_tsub_cancel_of_le hst] at h
  · intro s t hst
    have h : IdentDistrib (fun ω => Y₁ (s + (t - s)) ω - Y₁ s ω) (Y (t - s)) P P :=
      (hrestart s).1.comp (measurable_pi_apply (t - s))
    rwa [he, he, add_tsub_cancel_of_le hst] at h

/-- The fixed-time joint Gaussian law in the identity frame suffices for all of Lemma 12.4. -/
theorem qrLog_brownian_of_gaussianMarginals (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    let v := energyExponent d σS2 β
    let S : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
    let Y := fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x)
      (detOneFlow_det_ne_zero hE' t ω x)
    (∀ t, HasGaussianLaw (Y t) P ∧
      (∀ i, ∫ ω, Y t ω i ∂P = t * qrDrift d hd v i) ∧
      (∀ i j, cov[fun ω => Y t ω i, fun ω => Y t ω j; P] = t * S i j)) →
    let G := fun t ω => detOneFlow σS2 σΩ2 β E' t ω x * Ξ
    have hG : ∀ t ω, (G t ω).det ≠ 0 := fun t ω =>
      detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
    let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => qrLog (G t ω) (hG t ω)
    IsDriftedBrownian L (qrDrift d hd v) S P ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω ∈ sumZero d) ∧
    (∀ n : ℕ,
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        let B := bandFlow σS2 σΩ2 β E' n (n + t) ω x (le_add_of_nonneg_right t.2)
          (detOneFlow_det_ne_zero hE' n ω x)
        let O := qrFrame (G n ω) (hG n ω)
        have hBO : (B * O).det ≠ 0 := by
          have hB : B.det ≠ 0 := by
            dsimp [B, bandFlow]
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
            exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
              (inv_ne_zero (detOneFlow_det_ne_zero hE' n ω x))
          rw [Matrix.det_mul]
          exact mul_ne_zero hB ((Matrix.UnitaryGroup.det_isUnit
            ⟨O, qrFrame_mem_orthogonalGroup (G n ω) (hG n ω)⟩).ne_zero)
        L (n + t) ω - L n ω = qrLog (B * O) hBO) ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => L (n + t) ω - L n ω) inferInstance)
        (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) P ∧
      IsDriftedBrownian (fun t ω => L (n + t) ω - L n ω) (qrDrift d hd v) S P) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)⁻¹)⁻¹ ≤ Real.exp (L t ω i) ∧
      Real.exp (L t ω i) ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x) ∧
      |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)) := by
  have _ := hβ
  have _ := hv
  intro v S Y hLaw G hG L
  have hk := SatisfiesK2.satisfiesK1 hd hk₀
  have hk1 : k₀ 0 = 1 := by
    rw [hk₀.2.2.2.2.2.2 0]
    simpa only [sub_zero, one_mul, pow_two] using hk₀.2.2.2.2.2.1
  have hrestart {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ)
      (s : ℝ≥0) := identDistrib_indep_qrLog_detOneFlow_increment hd hS hΩ hk hk1 hE' s x hR
  have hΓ (ω : Ω) : Continuous (fun t => detOneFlow σS2 σΩ2 β E' t ω x) :=
    (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).div_const _)).smul
      (hE'.1.2.1 ω x)
  have hYc (ω : Ω) : Continuous fun t => Y t ω :=
    continuous_qrLog_of_det_ne_zero (hΓ ω) _
  have hLc (ω : Ω) : Continuous fun t => L t ω :=
    continuous_qrLog_of_det_ne_zero ((hΓ ω).matrix_mul continuous_const) _
  have hYB : IsDriftedBrownian Y (qrDrift d hd v) S P :=
    qrLog_identity_frame_from_marginals hd hS hΩ hk hk1 hX hE' x hLaw hYc
  have hLB : IsDriftedBrownian L (qrDrift d hd v) S P :=
    isDriftedBrownian_of_identDistrib_process
      (identDistrib_qrLog_detOneFlow_frame hd hS hΩ hk hk1 hE' x hΞ).symm hYB (ae_of_all _ hLc)
  refine ⟨hLB, ae_qrLog_detOneFlow_mem_sumZero hd hS hΩ hk hk1 hE' x hΞ, fun n => ?_,
    ae_qrLog_detOneFlow_bounds hd hS hΩ hk hk1 hE' x hΞ⟩
  have h := hrestart hΞ (n : ℝ≥0)
  refine ⟨ae_of_all _ (fun ω t => ?_), h.2, ?_⟩
  · exact qrLog_detOneFlow_sub_eq_bandFlow hE' x hΞ (show (n : ℝ≥0) ≤ n + t from le_self_add) ω
  · exact isDriftedBrownian_of_identDistrib_process h.1.symm hYB
      (ae_of_all _ fun ω => ((hLc ω).comp (continuous_const.add continuous_id)).sub continuous_const)

end MatrixChaos
